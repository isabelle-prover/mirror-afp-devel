(*  Title:      ML_Utils/term_util.ML
    Author:     Kevin Kappelmann

Term utilities.
*)
signature TERM_UTIL =
sig
  val is_Abs : term -> bool
  val abstract_over : (term * term -> bool) -> term -> term Same.operation
  val lambda : (term * term -> bool) -> string * (term * typ) -> term -> term

  val fresh_vars : string -> typ list -> int -> term list * int
  val fresh_var : string -> typ -> int -> term * int

  val strip_ccomb : cterm -> cterm * cterm list

  (*returns outer parameters in reversed order*)
  val strip_all : term -> (string * typ) list * term

  (*returns premises and conclusion*)
  val strip_imp : term -> term list * term
  val strip_cimp : cterm -> cterm list * cterm

  (*returns outer parameters in reversed order, premises, and conclusion*)
  type subgoal = (string * typ) list * (term list * term)
  val strip_subgoal : term -> subgoal
  val nth_subgoal : int -> thm -> term
  val strip_nth_subgoal : int -> thm -> subgoal

  (*bound variables replaced by fresh free variables*)
  val pretty_fixed_params : Proof.context -> (string * typ) list -> term -> Pretty.T
  val pretty_subgoal : Proof.context -> term -> Pretty.T
  val pretty_subgoal_concl : Proof.context -> term -> Pretty.T
  val pretty_subgoals : Proof.context -> term list -> Pretty.T

  (*replace outer parameters by fresh meta variables*)
  val forall_elim_vars : term -> int -> term * int
  (*fix free variables for meta variables - only use for temporary, non-user facing operations*)
  val fix_vars_inst : term list -> typ TVars.table * term Vars.table

  val mk_equals : typ list -> term * term -> term

  val protect : cterm -> cterm
  val unprotect : cterm -> cterm

  val no_dummy_pattern : term -> bool
  val has_dummy_pattern : term -> bool

  val are_variants : term * term -> bool
  (*uses one renaming for all pairs*)
  val are_variants_list : term list * term list -> bool
end

structure Term_Util : TERM_UTIL =
struct

fun is_Abs (Abs _) = true
  | is_Abs _ = false

fun abstract_over eq s =
  let
    val lift = if Term.is_open s then incr_boundvars 1 else I
    fun term s lev t = if eq (s, t) then Bound lev
      else case t of
          Abs (a, T, t) => Abs (a, T, term (lift s) (lev + 1) t)
        | t $ u => (term s lev t $ Same.commit (term s lev) u handle Same.SAME => t $ term s lev u)
        | Bound i => if i < lev then raise Same.SAME else Bound (i + 1)
        | _ => raise Same.SAME
  in term s 0 end

fun lambda eq (x, (t, T)) s = Abs (if x = "" then Term.term_name t else x, T,
  Same.commit (abstract_over eq t) s)

fun fresh_vars name Ts idx =
  let fun mk_var_inc T i = (Var ((name, i + 1), T), (i + 1))
  in fold_map mk_var_inc Ts idx end

fun fresh_var name = yield_singleton (fresh_vars name)

val strip_ccomb = Drule.strip_comb

val strip_all =
  let fun strip params (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (a, T, t)) = strip ((a, T) :: params) t
        | strip params t = (params, t)
  in strip [] end

val strip_imp = Logic.strip_horn
fun strip_cimp ct = (Drule.strip_imp_prems ct, Drule.strip_imp_concl ct)

type subgoal = (string * typ) list * (term list * term)
val strip_subgoal = strip_all ##> strip_imp
fun nth_subgoal i = Thm.prop_of #> pair i #> Logic.nth_prem
fun strip_nth_subgoal i = nth_subgoal i #> strip_subgoal

fun pretty_fixed_params ctxt params t =
  let val (frees, ctxt) = Variable.set_body true ctxt
    |> Variable.variant_fixes (map fst params)
    ||> Variable.restore_body ctxt
    |>> map2 (fn (_, T) => fn x => Free (x, T)) params
  in Syntax.pretty_term ctxt (Term.subst_bounds (frees, t)) end

fun gen_pretty_subgoal f ctxt = strip_all
  #> (fn (params, t) => f t |> pretty_fixed_params ctxt params)
val pretty_subgoal = gen_pretty_subgoal I
val pretty_subgoal_concl = gen_pretty_subgoal (strip_imp #> snd)
fun pretty_subgoals ctxt = map (Syntax.pretty_term ctxt #> single #> Pretty.block)
  #> Pretty.fbreaks #> Pretty.block0

fun forall_elim_vars t i =
  let val (params, tbody) = strip_all t
  in
    if null params then (t, i)
    else
      fold_map (uncurry fresh_var) params i
      |>> Term.subst_bounds o rpair tbody
  end

fun fix_vars_inst ts =
  let
    val instT = build (fold Term.add_tvars ts)
      |> map (fn v as (x, S) => (v, TFree (Term.string_of_vname x, S)))
      |> TVars.make
    val fixT = Term_Subst.instantiateT instT
    val inst = build (fold Term.add_vars ts)
      |> map (fn (x, T) => let val T' = fixT T in ((x, T'), Free (Term.string_of_vname x, T')) end)
      |> Vars.make
  in (instT, inst) end

fun mk_equals Ts (lhs, rhs) = \<^Const>\<open>Pure.eq \<open>fastype_of1 (Ts, lhs)\<close> for lhs rhs\<close>

val protect = Drule.protect
val unprotect = Thm.dest_arg

val no_dummy_pattern = can Term.no_dummy_patterns
val has_dummy_pattern = not o no_dummy_pattern

local
  exception NOT_VARIANT

  fun rename lookup update (x, y) (forward, backward) =
    (case lookup forward x of
      SOME y' => if y = y' then (forward, backward) else raise NOT_VARIANT
    | NONE => if is_some (lookup backward y) then raise NOT_VARIANT
        else (update (x, y) forward, update (y, x) backward))

  fun typ (TVar (x as (_, S)), TVar (y as (_, S'))) r =
        if S = S' then rename TVars.lookup TVars.update (x, y) r else raise NOT_VARIANT
    | typ (TFree x, TFree y) r = if x = y then r else raise NOT_VARIANT
    | typ (Type (a, Ts), Type (b, Us)) r =
        if a = b then fold2 (curry typ) Ts Us r handle ListPair.UnequalLengths => raise NOT_VARIANT
        else raise NOT_VARIANT
    | typ _ _ = raise NOT_VARIANT

  fun rigid ((a, T), (b, U)) (rT, r) =
    if a = b then (typ (T, U) rT, r) else raise NOT_VARIANT

  fun term (Var (x as (_, T)), Var (y as (_, U))) (rT, r) =
        (typ (T, U) rT, rename Vars.lookup Vars.update (x, y) r)
    | term (Const c, Const d) rs = rigid (c, d) rs
    | term (Free x, Free y) rs = rigid (x, y) rs
    | term (Bound i, Bound j) rs = if i = j then rs else raise NOT_VARIANT
    | term (Abs (_, T, s), Abs (_, U, t)) (rT, r) = term (s, t) (typ (T, U) rT, r)
    | term (s $ u, t $ v) rs = term (u, v) (term (s, t) rs)
    | term _ _ = raise NOT_VARIANT

  val empty = ((TVars.empty, TVars.empty), (Vars.empty, Vars.empty))
in
fun are_variants tp = pointer_eq tp orelse
  ((term tp empty; true) handle NOT_VARIANT => false)
fun are_variants_list tsp = eq_list pointer_eq tsp orelse
  ((fold2 (curry term) (fst tsp) (snd tsp) empty; true)
  handle NOT_VARIANT => false | ListPair.UnequalLengths => false)
end

end
