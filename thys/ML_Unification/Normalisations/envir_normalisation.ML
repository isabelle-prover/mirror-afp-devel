(*  Title:      ML_Unification/envir_normalisation.ML
    Author:     Kevin Kappelmann

Normalisations with respect to an environment. Adapted and generalised from envir.ML
*)
signature ENVIR_NORMALISATION =
sig
  (* types *)
  type type_normaliser = Type.tyenv -> typ Same.operation
  val norm_type_match : type_normaliser
  val norm_type_unif : type_normaliser

  (* terms *)
  type term_type_normaliser = Type.tyenv -> Term_Normalisation.term_normaliser
  val norm_term_types : type_normaliser -> term_type_normaliser
  type term_normaliser = Envir.env -> Term_Normalisation.term_normaliser

  (** matching **)
  val norm_term_types_match : term_type_normaliser
  (*without beta-normalisation*)
  val gen_norm_term_match : type_normaliser -> term_type_normaliser -> term_normaliser
  val norm_term_match : term_normaliser
  (*with beta-normalisation*)
  val gen_beta_norm_term_match : type_normaliser -> term_type_normaliser -> term_normaliser
  val beta_norm_term_match : term_normaliser

  (** unification **)
  val norm_term_types_unif : term_type_normaliser
  (*without beta-normalisation*)
  val norm_term_unif : term_normaliser
  (*with beta-normalisation*)
  val beta_norm_term_unif : term_normaliser
  val beta_head_unif : term_normaliser
  val beta_weak_head_unif : term_normaliser

  (* theorems *)
  type thm_normaliser = Proof.context -> Envir.env -> thm -> thm
  type thm_type_normaliser = thm_normaliser

  val norm_thm_types : type_normaliser -> thm_type_normaliser
  val norm_thm_types_match : thm_type_normaliser
  val norm_thm_types_unif : thm_type_normaliser
  val norm_thm : type_normaliser -> term_normaliser -> thm_normaliser
  val norm_thm_match : thm_normaliser
  val norm_thm_unif : thm_normaliser

end

structure Envir_Normalisation : ENVIR_NORMALISATION =
struct

(* types *)
type type_normaliser = Type.tyenv -> typ Same.operation

val norm_type_match = Envir.subst_type_same
val norm_type_unif = Envir.norm_type_same

(* terms *)
type term_type_normaliser = Type.tyenv -> Term_Normalisation.term_normaliser
fun norm_term_types norm_type tyenv =
  if Vartab.is_empty tyenv then Same.same else Term.map_types_same (norm_type tyenv)

type term_normaliser = Envir.env -> Term_Normalisation.term_normaliser

(** matching **)
val norm_term_types_match = norm_term_types norm_type_match

fun norm_abs_same2 normT norm (a, T, body) =
  Abs (a, normT T, Same.commit norm body)
  handle Same.SAME => Abs (a, T, norm body)

(*f is the abstraction with the given body; passed to keep sharing*)
fun norm_abs_comb_same beta_norm norm (f, body) arg = if beta_norm
  then Same.commit norm (subst_bound (arg, body))
  else (norm f $ Same.commit norm arg handle Same.SAME => f $ norm arg)

fun norm_comb_same beta_norm norm f t = (case norm f of
    (nf as Abs (_, _, body)) => if beta_norm
      then Same.commit Term_Normalisation.beta (subst_bound (Same.commit norm t, body))
      else nf $ Same.commit norm t
  | nf => nf $ Same.commit norm t)
  handle Same.SAME => f $ norm t

fun norm_term_match1 beta_norm norm_inst tenv : term Same.operation =
  let
    fun norm (Var v) = (case Envir.lookup1 tenv v of
            SOME u => norm_inst u
          | NONE => raise Same.SAME)
      | norm (Abs (a, T, body)) = Abs (a, T, norm body)
      | norm ((f as Abs (_, _, body)) $ t) = norm_abs_comb_same beta_norm norm (f, body) t
      | norm (f $ t) = norm_comb_same beta_norm norm f t
      | norm _ = raise Same.SAME
  in norm end

fun norm_term_match2 norm_type norm_inst beta_norm (Envir.Envir {tenv, tyenv, ...})
  : term Same.operation =
  let
    val normT = norm_type tyenv
    fun norm (Const (a, T)) = Const (a, normT T)
      | norm (Free (a, T)) = Free (a, normT T)
      | norm (Var (xi, T)) = (case Envir.lookup1 tenv (xi, T) of
            SOME u => norm_inst u
          | NONE => Var (xi, normT T))
      | norm (Abs args) = norm_abs_same2 normT norm args
      | norm ((f as Abs (_, _, body)) $ t) = norm_abs_comb_same beta_norm norm (f, body) t
      | norm (f $ t) = norm_comb_same beta_norm norm f t
      | norm _ = raise Same.SAME
  in norm end

fun norm_term_match_same beta_norm norm_type norm_inst_types
  (envir as Envir.Envir {tenv, tyenv, ...}) =
  let val beta = beta_norm ? Same.commit Term_Normalisation.beta
  in
    if Vartab.is_empty tyenv then norm_term_match1 beta_norm beta tenv
    else norm_term_match2 norm_type (Same.commit (norm_inst_types tyenv) #> beta) beta_norm envir
  end

fun gen_norm_term_match norm_type norm_inst_types env =
  norm_term_match_same false norm_type norm_inst_types env
val norm_term_match = gen_norm_term_match norm_type_match (K Same.same)
fun gen_beta_norm_term_match norm_type norm_inst_types env =
  norm_term_match_same true norm_type norm_inst_types env
val beta_norm_term_match = gen_beta_norm_term_match norm_type_match (K Same.same)

(** unification **)
val norm_term_types_unif = norm_term_types norm_type_unif

fun norm_term_unif1 tenv : term Same.operation =
  let
    fun norm (Var v) = (case Envir.lookup1 tenv v of
          SOME u => Same.commit norm u
        | NONE => raise Same.SAME)
      | norm (Abs (a, T, body)) = Abs (a, T, norm body)
      | norm (f $ t) = (norm f $ Same.commit norm t handle Same.SAME => f $ norm t)
      | norm _ = raise Same.SAME
  in norm end

fun norm_term_unif2 (envir as Envir.Envir {tyenv, ...}) : term Same.operation =
  let
    val normT = norm_type_unif tyenv
    fun norm (Const (a, T)) = Const (a, normT T)
      | norm (Free (a, T)) = Free (a, normT T)
      | norm (Var (xi, T)) = (case Envir.lookup envir (xi, T) of
          SOME u => Same.commit norm u
        | NONE => Var (xi, normT T))
      | norm (Abs args) = norm_abs_same2 normT norm args
      | norm (f $ t) = (norm f $ Same.commit norm t handle Same.SAME => f $ norm t)
      | norm _ = raise Same.SAME
  in norm end

fun norm_term_unif (envir as Envir.Envir {tenv, tyenv, ...}) =
  if Vartab.is_empty tyenv then norm_term_unif1 tenv
  else norm_term_unif2 envir

val beta_norm_term_unif = Envir.norm_term_same

(*Same version of Envir.head_norm*)
fun beta_head_unif env =
  let fun norm (Var v) = (case Envir.lookup env v of
        SOME u => Same.commit norm u
      | NONE => raise Same.SAME)
    | norm (Abs (a, T, body)) = Abs (a, T, norm body)
    | norm (Abs (_, _, body) $ t) = Same.commit norm (subst_bound (t, body))
    | norm (f $ t) = (case norm f of
        Abs (_, _, body) => Same.commit norm (subst_bound (t, body))
      | nf => nf $ t)
    | norm _ = raise Same.SAME
  in norm end
fun beta_weak_head_unif env =
  let fun norm (Var v) = (case Envir.lookup env v of
        SOME u => Same.commit norm u
      | NONE => raise Same.SAME)
    | norm (Abs (_, _, body) $ t) = Same.commit norm (subst_bound (t, body))
    | norm (f $ t) = (case norm f of
        Abs (_, _, body) => Same.commit norm (subst_bound (t, body))
      | nf => nf $ t)
    | norm _ = raise Same.SAME
  in norm end

type thm_normaliser = Proof.context -> Envir.env -> thm -> thm
type thm_type_normaliser = thm_normaliser

(** theorems **)

(*collect and normalise TVars of a term; omits unchanged TVars*)
fun collect_norm_types norm_type ctxt tyenv t =
  let
    val norm_type = norm_type tyenv
    fun prep_type_entry x = SOME (x, Thm.ctyp_of ctxt (norm_type (TVar x)))
      handle Same.SAME => NONE
  in Term.add_tvars t [] |> map_filter prep_type_entry |> TVars.make end

(*collect and normalise Vars of a term; omits Vars that are unchanged up to their type*)
fun collect_norm_terms norm_type norm_term ctxt (env as Envir.Envir {tyenv,...}) t =
  let
    val norm_type = Same.commit (norm_type tyenv)
    val norm_term = norm_term env
    fun prep_term_entry (x as (n, T)) =
      let
        val x' = (n, norm_type T)
        val t' = norm_term (Var x)
      in if t' = Var x' then NONE else SOME (x', Thm.cterm_of ctxt t') end
      handle Same.SAME => NONE
  in Term.add_vars t [] |> map_filter prep_term_entry |> Vars.make end

(*normalise types of a theorem*)
fun norm_thm_types norm_type ctxt (Envir.Envir {tyenv, ...}) thm =
  if Vartab.is_empty tyenv then thm
  else let
    val prop = Thm.full_prop_of thm
    val type_inst = collect_norm_types norm_type ctxt tyenv prop
    val inst = (type_inst, Vars.empty)
  in Thm.instantiate inst thm end

val norm_thm_types_match = norm_thm_types norm_type_match
val norm_thm_types_unif = norm_thm_types norm_type_unif

(*normalise a theorem*)
fun norm_thm norm_types norm_terms ctxt (env as Envir.Envir {tyenv,...}) thm =
  if Envir.is_empty env then thm
  else let
    val prop = Thm.full_prop_of thm
    val type_inst = collect_norm_types norm_types ctxt tyenv prop
    val term_inst = collect_norm_terms norm_types norm_terms ctxt env prop
    val inst = (type_inst, term_inst)
  in Thm.instantiate inst thm end

val norm_thm_match = norm_thm norm_type_match norm_term_match
val norm_thm_unif = norm_thm norm_type_unif norm_term_unif

end
