(*  Title:      ML_Unification/unification_util.ML
    Author:     Kevin Kappelmann

Utilities used for E-unifications.
*)
signature UNIFICATION_UTIL =
sig
  include HAS_LOGGER

  (* pretty-printing *)
  val pretty_types : Proof.context -> typ list -> Pretty.T
  val pretty_terms : Proof.context -> term list -> Pretty.T

  val pretty_tyenv : Proof.context -> Type.tyenv -> Pretty.T
  val pretty_tenv : Proof.context -> Envir.tenv -> Pretty.T
  val pretty_env : Proof.context -> Envir.env -> Pretty.T

  val show_unif_problem_skolem : bool Config.T
  val pretty_unif_problem : term Binders.binders -> Proof.context -> (term * term) -> Pretty.T
  val pretty_unif_result : Proof.context -> (Envir.env * thm) -> Pretty.T

  val pretty_call_theory_match : term Binders.binders -> Proof.context -> (term * term) -> Pretty.T
  val pretty_call_theory_unif : term Binders.binders -> Proof.context -> (term * term) -> Pretty.T

  (* terms and environments *)
  val maxidx_of_terms : term list -> int
  (*returns empty environment with maxidx set to maximum of given terms*)
  val empty_envir : term * term -> Envir.env
  val update_maxidx_envir : int -> Envir.env -> Envir.env
  val fastype_match_rhs : typ list -> term -> typ
  val fastype_unif : Envir.env -> typ list -> term -> typ

  (* type unification *)
  val match_types : Unification_Base.type_matcher
  val unify_types : Unification_Base.type_unifier
  val match_term_types : Unification_Base.term_type_matcher
  val unify_term_types : Unification_Base.term_type_unifier

  (* norms *)
  val inst_norm_terms : Unification_Base.norms ->
    Envir_Normalisation.term_norm * Envir_Normalisation.term_norm
  val inst_norm_thm : Envir_Normalisation.thm_norm -> conv -> Envir_Normalisation.thm_norm
  val inst_norm_subgoal : Envir_Normalisation.thm_norm -> conv -> int ->
    Envir_Normalisation.thm_norm
  (*precondition: results (\<sigma>, thm) of lhs \<equiv>\<^sup>? rhs satisfy
    prop(inst_norm_unif_thm(\<sigma>, thm)) \<equiv>\<^sub>\<alpha> inst_norm_term_lhs(\<sigma>, lhs) \<equiv> inst_norm_term_lhs(\<sigma>, rhs)*)
  val joint_norms_of_norms : Unification_Base.norms -> Unification_Base.joint_norms
  val flip_norms : Unification_Base.norms -> Unification_Base.norms

  (*precondition: the matcher produces an instantiated theorem*)
  val beta_norms_match : Unification_Base.norms
  val eta_short_norms_match : Unification_Base.norms
  val beta_eta_short_norms_match : Unification_Base.norms
  (*precondition: the matcher produces a theorem with instantiated terms*)
  val beta_norms_match_type_unify : Unification_Base.norms
  val eta_short_norms_match_type_unify : Unification_Base.norms
  val beta_eta_short_norms_match_type_unify : Unification_Base.norms
  val beta_norms_unif : Unification_Base.norms
  val eta_short_norms_unif : Unification_Base.norms
  val beta_eta_short_norms_unif : Unification_Base.norms

  (* shared standard cases for unifiers *)
  (*is t a higher-order pattern variable,
  i.e. a term of the form ?H b1 ... bn where b1,...,bn are distinct, bound variables*)
  val is_hop_var : term -> bool * (term * term list)
  exception OCCURS
  exception OPEN
  (*instantiates and optionally \<beta>-normalises t while checking that ?x does not occur in it
  (unless t=x) and that its loose bound variables are among bounds*)
  val norm_check : {beta : bool, occurs : indexname option, bounds : int list option} ->
    Envir.env -> term Same.operation (*exception OCCURS, OPEN*)
  val occurs : indexname -> Envir.env -> term -> bool
  val smash_tpairs_if_occurs : Proof.context -> term -> Envir.env * thm -> (Envir.env * thm) Seq.seq
  val gen_abstract : Envir_Normalisation.term_type_norm -> Unification_Base.unifier ->
    term Binders.binders -> Proof.context -> string -> typ ->
    (term * term) -> Envir.env -> (Envir.env * thm) Seq.seq
  val abstract_abstract : Envir_Normalisation.term_type_norm -> Unification_Base.unifier ->
    term Binders.binders -> Proof.context -> string * typ * term -> string * typ * term ->
    Envir.env -> (Envir.env * thm) Seq.seq
  val abstract_left : Envir_Normalisation.term_type_norm -> Unification_Base.unifier ->
    term Binders.binders -> Proof.context -> string * typ * term -> term ->
    Envir.env -> (Envir.env * thm) Seq.seq
  val abstract_right : Envir_Normalisation.term_type_norm -> Unification_Base.unifier ->
    term Binders.binders -> Proof.context -> term -> string * typ * term ->
    Envir.env -> (Envir.env * thm) Seq.seq
  val reflexive : Envir_Normalisation.term_type_norm -> Proof.context ->
    Envir.env -> term -> thm
  val rigid_rigid : Envir_Normalisation.term_type_norm ->
    Unification_Base.type_unifier -> Proof.context -> (string * typ) -> term ->
    Envir.env -> (Envir.env * thm) Seq.seq
  val bound_bound : Envir_Normalisation.term_type_norm -> term Binders.binders ->
    Proof.context -> (int * int) -> Envir.env -> thm Seq.seq
  val pointer_eq_match : Envir_Normalisation.term_type_norm -> term Binders.binders ->
    Proof.context -> term * term -> Envir.env -> (Envir.env * thm) Seq.seq option
  val pointer_eq_unif : Envir_Normalisation.term_type_norm -> term Binders.binders ->
    Proof.context -> term * term -> Envir.env -> (Envir.env * thm) Seq.seq option
  val comb_comb : Envir_Normalisation.thm_type_norm -> Unification_Base.closed_unifier ->
    Proof.context -> (term * term) -> (term * term) -> Envir.env -> (Envir.env * thm) Seq.seq
  val args_args : Envir_Normalisation.thm_type_norm -> Unification_Base.closed_unifier ->
    Proof.context -> (term list * term list) -> Envir.env * thm -> (Envir.env * thm) Seq.seq
  val strip_comb_strip_comb : Envir_Normalisation.thm_type_norm ->
    Unification_Base.unifier -> term Binders.binders -> Proof.context -> (term * term) ->
    (term list * term list) -> Envir.env -> (Envir.env * thm) Seq.seq
  (*more effective strip_comb_strip_comb; precondition: the types of the heads are unified*)
  val strip_comb_strip_comb_eq_head : Envir_Normalisation.term_type_norm ->
    Envir_Normalisation.thm_type_norm -> Unification_Base.unifier -> term Binders.binders ->
    Proof.context -> (term * term) -> (term list * term list) -> Envir.env ->
    (Envir.env * thm) Seq.seq

  (*matches application "?f s1 ... sn" with t by abstracting s1,...,sn in t, resulting
  in \<lambda>x1 ... xn. t', and assigning ?f to it provided that it contains no loose bound variables
  precondition: types are matched and types paired with si normalised*)
  val match_var_args : (term * term -> bool) -> (indexname * typ) * (term * typ) list -> term ->
    Envir.env -> Envir.env option
  (*given target terms [t1,...,tn], lowers applications "?fi s1 ... s{mi}" to "?fi' t1 ... tn"
  using match_var_args*)
  (*precondition: types paired with si are normalised*)
  val lower_var_args : (term * term -> bool) -> (term * typ) list ->
    ((indexname * typ) * (term * typ) list) list -> Envir.env -> Envir.env option

  (* logging *)
  val log_unif_result : Proof.context -> Envir.env * thm -> unit
  val log_unif_results : Proof.context -> term * term -> Unification_Base.closed_unifier -> unit
  val log_unif_results' : int -> Proof.context -> term * term -> Unification_Base.closed_unifier ->
    unit
end

structure Unification_Util : UNIFICATION_UTIL =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Util"

structure Norm = Envir_Normalisation
structure UBase = Unification_Base
structure Show = SpecCheck_Show_Term

(* pretty-printing *)
val pretty_term = Show.term
val pretty_type = Show.typ

fun pretty_commas show = Pretty.block o Pretty.commas o map show
val pretty_types = pretty_commas o pretty_type
val pretty_terms = pretty_commas o pretty_term

val pretty_tyenv = Show.tyenv
val pretty_tenv = Show.tenv
val pretty_env = Show.env

val show_unif_problem_skolem =
  Attrib.setup_config_bool @{binding "show_unif_problem_skolem"} (K true)

fun pretty_unif_problem binders ctxt (t1, t2) =
  let val pretty = if Config.get ctxt show_unif_problem_skolem
    then Term_Util.pretty_fixed_params ctxt (map fst binders) else pretty_term ctxt
  in Pretty.breaks [pretty t1, Pretty.str "\<equiv>\<^sup>?", pretty t2] |> Pretty.block end

fun pretty_unif_result ctxt (env, thm) = Pretty.fbreaks [
    Pretty.block [Pretty.str "Environment: ", pretty_env ctxt env],
    Pretty.block [Pretty.str "Theorem: ", Thm.pretty_thm ctxt thm]
  ] |> Pretty.block

fun pretty_call_theory_match binders ctxt pt = Pretty.block [
    Pretty.str "Calling theory matcher for ",
    pretty_unif_problem binders ctxt pt
  ]

fun pretty_call_theory_unif binders ctxt tp = Pretty.block [
    Pretty.str "Calling theory unifier for ",
    pretty_unif_problem binders ctxt tp
  ]

(* terms and environments *)
fun maxidx_of_terms ts = fold Term.maxidx_term ts ~1

fun empty_envir (t1, t2) = Envir.empty (maxidx_of_terms [t1, t2])
fun update_maxidx_envir maxidx' (Envir.Envir {maxidx, tenv = tenv, tyenv = tyenv}) =
  Envir.Envir {maxidx = Integer.max maxidx maxidx', tenv = tenv, tyenv = tyenv}

val fastype_match_rhs = curry fastype_of1
val fastype_unif = Envir.fastype

(* type unification *)
fun match_types ctxt (T, U) (env as Envir.Envir {maxidx, tenv, tyenv}) =
  (if T = U andalso not (Term.exists_subtype is_TVar T) then env
  else
    let val tyenv' = Sign.typ_match (Proof_Context.theory_of ctxt) (T, U) tyenv
    in Envir.Envir {maxidx = maxidx, tenv = tenv, tyenv = tyenv'} end)
  handle Type.TYPE_MATCH =>
    (@{log Logger.DEBUG} ctxt
      (fn _ => Pretty.block [
          Pretty.str "Failed to match types ",
          pretty_types ctxt [Same.commit (Envir_Normalisation.norm_type_match tyenv) T, U]
        ] |> Pretty.string_of);
    raise UBase.UNIF)

fun unify_types ctxt (T, U) (env as Envir.Envir {maxidx, tenv, tyenv}) =
  (if T = U then env
  else
    let val (tyenv', maxidx') =
      Sign.typ_unify (Proof_Context.theory_of ctxt) (T, U) (tyenv, maxidx)
    in Envir.Envir {maxidx = maxidx', tenv = tenv, tyenv = tyenv'} end)
  handle Type.TUNIFY =>
    (@{log Logger.DEBUG} ctxt
      (fn _ => Pretty.block [
          Pretty.str "Failed to unify types ",
          pretty_types ctxt (map (Same.commit (Envir_Normalisation.norm_type_unif tyenv)) [T, U])
        ] |> Pretty.string_of);
    raise UBase.UNIF)

local
  (*Pattern: type still to be matched
    Target: type already matched
    Fun (T, U): function type with domain T still to be matched*)
  datatype pattern_type = Pattern of typ | Target of typ | Fun of typ * pattern_type

  fun typ_of_pattern_type (Pattern T) = T
    | typ_of_pattern_type (Target T) = T
    | typ_of_pattern_type (Fun (T, U)) = T --> typ_of_pattern_type U

  (*adapted from envir.ML*)
  fun fastype_match_lhs (Envir.Envir {tyenv, ...}) =
    let
      fun err_app t = raise TERM ("fastype_match_lhs: expected function type", [t])
      fun range _ (Fun (_, U)) = U
        | range t (Target T) = (case try range_type T of
            SOME U => Target U
          | NONE => err_app t)
        | range t (Pattern T) = (case try range_type T of
            SOME U => Pattern U
          | NONE => (case try (Norm.norm_type_match tyenv #> range_type) T of
              SOME U => Target U
            | NONE => err_app t))
      (*n is the number of binders introduced inside the term, whose types are not yet matched*)
      fun fast _ _ (Var (_, T)) = Pattern T
        | fast _ _ (Const (_, T)) = Pattern T
        | fast _ _ (Free (_, T)) = Pattern T
        | fast n Ts (Bound i) = ((if i < n then Pattern else Target) (nth Ts i)
            handle General.Subscript => raise TERM ("fastype_match_lhs: Bound", [Bound i]))
        | fast n Ts (t as _ $ _) = strip_comb t |> (fn (h, us) => fast_app n Ts t h us)
        | fast n Ts (Abs (_, T, u)) = Fun (T, fast (n + 1) (T :: Ts) u)
      and fast_app n Ts t (Abs (_, T, b)) (_ :: us) = fast_app (n + 1) (T :: Ts) t b us
        | fast_app n Ts t h us = fold (K (range t)) us (fast n Ts h)
    in fast 0 end
in
fun match_term_types Ts ctxt (p, t) env =
  let
    fun match (Fun (T, U)) (Type ("fun", [T', U'])) env = match U U' (match_types ctxt (T, T') env)
      | match (Target T) T' env = if pointer_eq (T, T') orelse T = T' then env
          else raise UBase.UNIF
      | match P T' env = match_types ctxt (typ_of_pattern_type P, T') env
  in match (fastype_match_lhs env Ts p) (fastype_match_rhs Ts t) env end
end
fun unify_term_types Ts ctxt st env = unify_types ctxt (apply2 (fastype_unif env Ts) st) env

(* norms *)
fun inst_norm_terms norms = (#inst_norm_term_lhs norms, #inst_norm_term_rhs norms)
fun inst_norm_thm inst_thm conv = Conversion_Util.apply_thm_conv conv ooo inst_thm
fun inst_norm_subgoal inst_thm conv i = Conversion_Util.apply_subgoal_conv conv i ooo inst_thm
fun joint_norms_of_norms norms = {
  inst_norm_params = Norm.term_type_norm_of_term_norm (#inst_norm_term_lhs norms),
  inst_norm_unif_thm = #inst_norm_unif_thm norms,
  inst_thm = #inst_thm_lhs norms,
  conv = #conv norms
}
fun flip_norms ({inst_norm_term_lhs, inst_norm_term_rhs, inst_norm_unif_thm, inst_thm_lhs,
  inst_thm_rhs, conv, inst_norm_thm_lhs, inst_norm_thm_rhs} : UBase.norms) = {
    inst_norm_term_lhs = inst_norm_term_rhs,
    inst_norm_term_rhs = inst_norm_term_lhs,
    inst_norm_unif_thm = inst_norm_unif_thm,
    inst_thm_lhs = inst_thm_rhs,
    inst_thm_rhs = inst_thm_lhs,
    conv = conv,
    inst_norm_thm_lhs = inst_norm_thm_rhs,
    inst_norm_thm_rhs = inst_norm_thm_lhs
  }

local
  val no_inst_thm = K o K I
  fun norms_match (reduction, beta, conv) = {
    inst_norm_term_lhs = Norm.gen_norm_term_match Norm.norm_type_match NONE reduction,
    inst_norm_term_rhs =
      Norm.term_norm_of_term_type_norm (Norm.gen_norm_term_types (K Same.same) reduction),
    inst_norm_unif_thm = inst_norm_thm no_inst_thm conv,
    inst_thm_lhs = Norm.norm_thm_match,
    inst_thm_rhs = no_inst_thm,
    conv = conv,
    inst_norm_thm_lhs =
      inst_norm_thm (if beta then Norm.beta_norm_thm_match else Norm.norm_thm_match) conv,
    inst_norm_thm_rhs = inst_norm_thm no_inst_thm conv
  }
  fun norms_match_type_unify (reduction, beta, conv) =
    let
      val inst_norm_term = Norm.gen_norm_term_match Norm.norm_type_unif (SOME Norm.norm_type_unif)
      val inst_thm_rhs = Norm.thm_norm_of_thm_type_norm Norm.norm_thm_types_unif
      val inst_norm_thm_rhs = inst_norm_thm inst_thm_rhs conv
    in {
      inst_norm_term_lhs = inst_norm_term reduction,
      inst_norm_term_rhs = Norm.term_norm_of_term_type_norm
        (Norm.gen_norm_term_types Norm.norm_type_unif reduction),
      inst_norm_unif_thm = inst_norm_thm_rhs,
      inst_thm_lhs = Norm.norm_thm Norm.norm_type_unif (inst_norm_term Norm.No_Reduction),
      inst_thm_rhs = inst_thm_rhs,
      conv = conv,
      inst_norm_thm_lhs = inst_norm_thm ((if beta then Norm.beta_norm_thm else Norm.norm_thm)
        Norm.norm_type_unif (inst_norm_term (if beta then Norm.Beta else Norm.No_Reduction))) conv,
      inst_norm_thm_rhs = inst_norm_thm_rhs
    } end
  fun norms_unif (reduction, beta, conv) =
    let
      val inst_norm_term = Norm.gen_norm_term_unif reduction
      val norm_thm = inst_norm_thm
        (if beta then Norm.beta_norm_thm_unif else Norm.norm_thm_unif) conv
    in {
      inst_norm_term_lhs = inst_norm_term,
      inst_norm_term_rhs = inst_norm_term,
      inst_norm_unif_thm = norm_thm,
      inst_thm_lhs = Norm.norm_thm_unif,
      inst_thm_rhs = Norm.norm_thm_unif,
      conv = conv,
      inst_norm_thm_lhs = norm_thm,
      inst_norm_thm_rhs = norm_thm
    } end
  val beta = (Norm.Beta, true, Conversion_Util.beta_conv)
  val eta_short = (Norm.Eta_Short, false, Conversion_Util.eta_short_conv)
  val beta_eta_short = (Norm.Beta_Eta_Short, true, Conversion_Util.beta_eta_short_conv)
in
val beta_norms_match = norms_match beta
val eta_short_norms_match = norms_match eta_short
val beta_eta_short_norms_match = norms_match beta_eta_short
val beta_norms_match_type_unify = norms_match_type_unify beta
val eta_short_norms_match_type_unify = norms_match_type_unify eta_short
val beta_eta_short_norms_match_type_unify = norms_match_type_unify beta_eta_short
val beta_norms_unif = norms_unif beta
val eta_short_norms_unif = norms_unif eta_short
val beta_eta_short_norms_unif = norms_unif beta_eta_short
end

(* shared standard cases for unifiers *)
fun is_hop_var t = let val t' as (head, args) = strip_comb t
  in (is_Var head andalso forall is_Bound args andalso not (has_duplicates (op aconv) args), t') end

exception OCCURS
exception OPEN

fun norm_check {beta, occurs, bounds} env t =
  let
    val whnf = (if beta then Norm.beta_weak_head_unif
      else Norm.gen_norm_term (K Same.same) Norm.Unif_Inst Norm.Deref_Head) env
    fun check_atom _ (Var (y, _)) = if occurs = SOME y then raise OCCURS else ()
      | check_atom d (Bound i) = (case bounds of
          SOME bs => if i >= d andalso not (member (op =) bs (i - d)) then raise OPEN else ()
        | NONE => ())
      | check_atom _ _ = ()
    (*t is in weak head normal form*)
    fun norm_whnf d (Abs (x, T, t)) = Abs (x, T, norm (d + 1) t)
      | norm_whnf d (f $ t) = (case Same.catch (norm_whnf d) f of
          SOME f => f $ Same.commit (norm d) t
        | NONE => f $ norm d t)
      | norm_whnf d t = (check_atom d t; raise Same.SAME)
    and norm d t = (case Same.catch whnf t of
        SOME t => Same.commit (norm_whnf d) t
      | NONE => norm_whnf d t)
    fun is_x (Var (y, _)) = occurs = SOME y
      | is_x _ = false
  in case Same.catch whnf t of
      SOME t => if is_x t then t else Same.commit (norm_whnf 0) t
    | NONE => if is_x t then raise Same.SAME else norm_whnf 0 t
  end

fun occurs x env =
  let
    fun occ (Var (y, T)) = (case Envir.lookup env (y, T) of
          SOME t => occ t
        | NONE => x = y)
      | occ (t $ u) = occ t orelse occ u
      | occ (Abs (_, _, t)) = occ t
      | occ _ = false
  in occ end

fun smash_tpairs_if_occurs ctxt t (env, thm) = Seq.make (fn _ =>
  let
    val tpairs = Thm.tpairs_of thm
    fun occs_t s = Logic.occs (t, s)
  in
    (if exists (fn (t1, t2) => occs_t t1 orelse occs_t t2) tpairs
    then
      let
        (*in a perfect world, we would make the relevant tpairs of the theorem
          equality premises that can be solved by an arbitrary solver;
          however, Isabelle's kernel only allows one to solve tpairs
          with the built-in higher-order (pattern) unifier.*)
        (*only the kernel HO-unifier may add flex-flex pairs -> safe to normalise wrt. unification*)
        val normed_thm = Norm.norm_thm_unif ctxt env thm
          |> Thm.adjust_maxidx_thm (Envir.maxidx_of env)
        val normed_tpairs = Thm.tpairs_of normed_thm
      in
        (*note: we use the same unifier and environment as Thm.flexflex_rule here so that the
          environments and theorems of both sequences correspond elementwise*)
        General_Util.seq_zip
          (Unify.smash_unifiers (Context.Proof ctxt) normed_tpairs
            (Envir.empty (Thm.maxidx_of normed_thm)))
          (Thm.flexflex_rule (SOME ctxt) normed_thm)
        |> Seq.map_filter (fn (smash_env, smashed_thm) =>
          SOME (Envir.merge (smash_env, env), smashed_thm)
          handle Vartab.DUP _ => (@{log Logger.INFO} ctxt
            (fn _ => Pretty.block [
                Pretty.str ("Failed to merge environment for smashed tpairs and environment " ^
                  "created by flexflex_rule: "),
                pretty_unif_result ctxt (env, thm)
              ] |> Pretty.string_of);
            NONE))
      end
    else Seq.single (env, thm))
    |> Seq.pull
  end)

fun gen_abstract norm_term_types unify binders ctxt name T tbp env = Seq.make (fn _ =>
  let
    val (binder as (_, bvar), env) = Binders.fix_binder (name, T) env
    fun norm_abstract (env, thm) =
      let fun norm_bvar env = Same.commit (norm_term_types (Envir.type_env env)) bvar
      in
        smash_tpairs_if_occurs ctxt (norm_bvar env) (env, thm)
        |> Seq.map_filter (fn (env, thm) =>
          UBase.abstract_rule ctxt name (Thm.cterm_of ctxt (norm_bvar env)) thm
          |> Option.map (pair env))
      end
  in unify (binder :: binders) ctxt tbp env |> Seq.maps norm_abstract |> Seq.pull end)

(*Note: in the following abs cases, we prefer to take the type of the right argument if available
so that it also works for matching*)
fun abstract_abstract norm_term_types unify binders ctxt (np, _, tp) (nt, Tt, tt) =
  let val name = if nt = "" then np else nt
  in gen_abstract norm_term_types unify binders ctxt name Tt (tp, tt) end

local fun eta_expand t = incr_boundvars 1 t $ Bound 0
in
fun abstract_left norm_term_types unify binders ctxt (np, Tp, tp) t env = env |>
  let val T = try (fastype_match_rhs (Binders.binder_types binders) #> domain_type) t
    (*returns NONE if type unification is used and a type in t got assigned to a function type*)
    |> the_default Tp
  in gen_abstract norm_term_types unify binders ctxt np T (tp, eta_expand t) end

fun abstract_right norm_term_types unify binders ctxt p (nt, Tt, tt) =
  gen_abstract norm_term_types unify binders ctxt nt Tt (eta_expand p, tt)
end

fun reflexive norm_term_types ctxt (Envir.Envir {tyenv, ...}) =
  (if Vartab.is_empty tyenv then I else Same.commit (norm_term_types tyenv))
  #> UBase.reflexive_term ctxt

fun rigid_rigid norm_term_types unify_types ctxt (ns, Ts) t env = Seq.make (fn _ =>
  let val (nt, Tt) = (if is_Const t then dest_Const else dest_Free) t
  in
    if ns = nt then
      let val env' = unify_types ctxt (Ts, Tt) env
      in reflexive norm_term_types ctxt env' t |> pair env' |> Seq.single |> Seq.pull end
    else NONE
  end)

fun bound_bound norm_term_types binders ctxt (i, j) env = Seq.make (fn _ => if i = j
  then Binders.nth_binder_data binders i |> reflexive norm_term_types ctxt env
    |> Seq.single |> Seq.pull
  else NONE)

fun gen_pointer_eq cond norm_term_types binders ctxt (s, t) env =
  if pointer_eq (s, t) andalso cond s then SOME (Seq.single (env, Binders.replace_binders binders s
    |> reflexive norm_term_types ctxt env))
  else NONE
val pointer_eq_match = gen_pointer_eq (not o Term.is_schematic)
val pointer_eq_unif = gen_pointer_eq (K true)

fun comb_comb norm_thm_types unify ctxt (f, x) (g, y) env = Seq.make (fn _ =>
  let
    val unif = unify ctxt
    val env_thmq = unif (f, g) env
      |> Seq.maps (fn (env, thm_fg) => unif (x, y) env |> Seq.map (apsnd (pair thm_fg)))
    fun combine (env, thmp) =
      (*normalise types for the combination theorem to succeed*)
      apfst (norm_thm_types ctxt (Envir.type_env env)) thmp
      |> uncurry UBase.combination
      |> pair env
  in Seq.map combine env_thmq |> Seq.pull end)

fun unify_list finish unify args env =
  let fun unif [] env thms = Seq.single (finish (env, thms))
        | unif (tp :: tps) env thms = unify tp env
            |> Seq.maps (fn (env, thm) => unif tps env (thm :: thms))
  in Seq.make (fn _ => unif args env [] |> Seq.pull) end

fun args_args norm_thm_types unify ctxt (ss, ts) =
  case SOME (ss ~~ ts) handle ListPair.UnequalLengths => NONE of
    NONE => K Seq.empty
  | SOME args => fn (env, thmh) =>
    let
      val norm = norm_thm_types ctxt o Envir.type_env
      fun combine (env_res, []) = (env_res, norm env_res thmh)
        | combine (env_res, thm :: thms) = (env_res, let val norm = norm env_res
            in
              fold_rev (fn arg_thm => fn thm => UBase.combination thm (norm arg_thm)) thms (norm thmh)
              |> General_Util.flip UBase.combination thm (*thm is already normalised*)
            end)
    in unify_list combine (unify ctxt) args env end

fun strip_comb_strip_comb norm_thm_types unify binders ctxt (sh, th) (ss, ts) env =
  let val unif_args = args_args norm_thm_types (unify binders) ctxt (ss, ts)
  in Seq.make (fn _ => unify binders ctxt (sh, th) env |> Seq.maps unif_args |> Seq.pull) end

local
fun eq_atom (Const (a, _), Const (b, _)) = a = b
  | eq_atom (Free (a, _), Free (b, _)) = a = b
  | eq_atom (Bound i, Bound j) = i = j
  | eq_atom _ = false
fun closed_atom binders (Bound i) = Binders.nth_binder_data binders i
  | closed_atom _ t = t
in
fun strip_comb_strip_comb_eq_head norm_term_types norm_thm_types unify binders ctxt (sh, th)
  (ss, ts) env =
  if eq_atom (sh, th) then args_args norm_thm_types (unify binders) ctxt (ss, ts)
    (env, reflexive norm_term_types ctxt env (closed_atom binders th))
  else strip_comb_strip_comb norm_thm_types unify binders ctxt (sh, th) (ss, ts) env
end

fun match_var_args eq (f, tTs) t env =
  let val abst = fold_rev (curry (Term_Util.lambda eq) "") tTs t
  in if Term.is_open abst then NONE else SOME (Envir.update (f, abst) env) end

fun lower_var_args eq target_tTs =
  let
    val (target_ts, target_Ts) = split_list target_tTs
    fun run [] env = SOME env
      | run ((ftTs as (((n, _), T), tTs)) :: ftTss) env =
          let val (env, t) = (env, target_Ts ---> funpow (length tTs) range_type T)
            |> Envir.genvar n ||> (fn v => list_comb (v, target_ts))
          in match_var_args eq ftTs t env |> Option.mapPartial (run ftTss) end
  in run end

(* logging *)

fun log_unif_result ctxt res =
  @{log Logger.INFO} ctxt (fn _ => pretty_unif_result ctxt res |> Pretty.string_of)

fun log_unif_results ctxt tp unify =
  unify ctxt tp (empty_envir tp) |> Seq.list_of |> List.app (log_unif_result ctxt)

fun log_unif_results' limit ctxt tp unify =
  unify ctxt tp (empty_envir tp) |> Seq.take limit |> Seq.list_of |> List.app (log_unif_result ctxt)

end

