(*  Title:      ML_Unification/first_order_unification.ML
    Author:     Kevin Kappelmann, Paul Bachmann

Proof-producing first-order E-unification.
*)
signature FIRST_ORDER_UNIFICATION =
sig
  include HAS_LOGGER

  (* E-matching *)
  (*precondition: types of terms are matched*)
  val gen_e_match : Unification_Base.term_type_matcher *
    Envir_Normalisation.term_type_norm * Envir_Normalisation.thm_type_norm ->
    Unification_Base.e_matcher
  val gen_match_args_match : Unification_Base.term_type_matcher *
    Envir_Normalisation.term_type_norm * Envir_Normalisation.thm_type_norm
  val gen_match_args_unify : Unification_Base.term_type_matcher *
    Envir_Normalisation.term_type_norm * Envir_Normalisation.thm_type_norm
  val e_match : Unification_Base.e_matcher
  val match : Unification_Base.matcher
  val norms_match : Unification_Base.norms
  val e_match_type_unify : Unification_Base.e_matcher
  val match_type_unify : Unification_Base.matcher
  val norms_match_type_unify : Unification_Base.norms

  (* E-unification *)
  (*precondition: types of terms are unified*)
  val e_unify : Unification_Base.e_unifier
  val unify : Unification_Base.unifier
  val norms_unify : Unification_Base.norms
end

structure First_Order_Unification : FIRST_ORDER_UNIFICATION =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "First_Order_Unification"

(* shared utils *)
structure UBase = Unification_Base
structure Util = Unification_Util
structure Norm = Envir_Normalisation
structure Comb = Unification_Combinator

exception FALLBACK

(*check if sequence is empty or raise FALLBACK exception*)
fun seq_try sq = General_Util.seq_try FALLBACK sq

(* E-matching *)
fun gen_e_match (match_term_types, norm_term_types, norm_thm_types) match_theory
  binders ctxt pt env = Seq.make (fn _ =>
  let
    val reflexive = Util.reflexive norm_term_types
    fun normp (env as Envir.Envir {tyenv, ...}) =
      Same.compose (norm_term_types tyenv) (Norm.norm_term_match env)
    val norm_pt = apfst o Same.commit o normp
    fun rigid_rigid ctxt p t env =
      Util.rigid_rigid norm_term_types (K o K I) ctxt p t env |> seq_try
    (*standard first-order matcher that calls match_theory on failure*)
    fun match binders ctxt (pt as (p, t)) (env as Envir.Envir {tenv, tyenv, ...}) =
      case Util.pointer_eq_match norm_term_types binders ctxt pt env of
        SOME res => res
      | NONE => (case pt of
        (Var (x, Tx), _) => (case Envir.lookup1 tenv (x, Tx) of
          NONE =>
            if Term.is_open t then
              (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
                  Pretty.str "Failed to match (open term) ",
                  Util.pretty_unif_problem binders ctxt (norm_pt env pt)
                ] |> Pretty.string_of);
              raise FALLBACK)
            else Seq.single (Envir.update ((x, Tx), t) env, reflexive ctxt env t)
        | SOME p' =>
            let
              fun norm_eq norm eq (p, t) = p aconv t orelse
                (case Same.catch (Same.map norm) [p, t] of
                  SOME [p', t'] => eq (p', t')
                | _ => false)
              val eta_eq = norm_eq Term_Normalisation.eta_short (op aconv)
            in
              if eta_eq (p', t) orelse norm_eq (norm_term_types tyenv) eta_eq (p', t)
              then Seq.single (env, reflexive ctxt env t)
              else raise FALLBACK
            end)
      | (Abs absp, Abs abst) =>
          Util.abstract_abstract norm_term_types match binders ctxt absp abst env |> seq_try
      (*eta-expand on the fly*)
      | (Abs absp, _) => Util.abstract_left norm_term_types match binders ctxt absp t env |> seq_try
      | (_, Abs abst) => Util.abstract_right norm_term_types match binders ctxt p abst env |> seq_try
      | (Bound i, Bound j) =>
          Util.bound_bound norm_term_types binders ctxt (i, j) env |> Seq.map (pair env) |> seq_try
      | (Free f, Free _) => rigid_rigid ctxt f t env
      | (Const c, Const _) => rigid_rigid ctxt c t env
      | (f $ x, g $ y) => ((match_term_types (Binders.binder_types binders) ctxt (x, y) env
          |> Util.comb_comb norm_thm_types (match binders) ctxt (f, x) (g, y) |> seq_try)
          handle UBase.UNIF => raise FALLBACK)
      | _ => raise FALLBACK)
      handle FALLBACK => (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
            Pretty.str "First-order matching failed.",
            Util.pretty_call_theory_match binders ctxt (norm_pt env pt)
          ] |> Pretty.block |> Pretty.string_of);
        match_theory binders ctxt pt env)
  in
    (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "First-order E-matching ",
        Util.pretty_unif_problem binders ctxt (norm_pt env pt)
      ] |> Pretty.string_of);
    match binders ctxt pt env)
    |> Seq.pull
  end)

(*standard first-order matching*)
val gen_match_args_match = (Util.match_term_types, K Same.same, K (K I))
val gen_match_args_unify = (Util.unify_term_types, Norm.norm_term_types_unif,
  Norm.norm_thm_types_unif)
val e_match = gen_e_match gen_match_args_match
val match = e_match Comb.fail_match
val norms_match = Util.eta_short_norms_match
val e_match_type_unify = gen_e_match gen_match_args_unify
val match_type_unify = e_match_type_unify Comb.fail_match
val norms_match_type_unify = Util.eta_short_norms_match_type_unify

(* E-unification *)

fun e_unify unify_theory binders ctxt st env = Seq.make (fn _ =>
  let
    val norm_type = Norm.norm_type_unif
    val norm_term_types = Norm.norm_term_types norm_type
    val norm_thm_types = Norm.norm_thm_types norm_type
    val norm_st = apply2 o Same.commit o Norm.norm_term_unif
    val reflexive = Util.reflexive norm_term_types
    fun rigid_rigid ctxt t n env =
      Util.rigid_rigid norm_term_types (K o K I) ctxt t n env |> seq_try
    (*standard first-order unifier that calls unify_theory on failure*)
    fun unif binders ctxt (st as (s, t)) env =
      case Util.pointer_eq_unif norm_term_types binders ctxt st env of
        SOME res => res
      | NONE => (case st of
        (Var (x, Tx), _) => (case Envir.lookup env (x, Tx) of
          SOME s => unif binders ctxt (s, t) env
        | NONE =>
            let
              fun fail reason = (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
                  Pretty.str ("Failed to unify (" ^ reason ^ ") "),
                  Util.pretty_unif_problem binders ctxt (norm_st env st)
                ] |> Pretty.string_of);
                raise FALLBACK)
              val check = Util.norm_check {beta = false, occurs = SOME x, bounds = SOME []} env
              val t = Same.commit check t
                handle Util.OCCURS => fail "occurs check" | Util.OPEN => fail "open term"
            (*Envir.vupdate does not assign x to itself*)
            in Seq.single (Envir.vupdate ((x, Tx), t) env, reflexive ctxt env t) end)
      | (_, Var _) => Comb.flip_unifier unif binders ctxt st env
      | (Abs abss, Abs abst) =>
          Util.abstract_abstract norm_term_types unif binders ctxt abss abst env |> seq_try
      (*eta-expand on the fly*)
      | (Abs abss, _) => Util.abstract_left norm_term_types unif binders ctxt abss t env |> seq_try
      | (_, Abs abst) => Util.abstract_right norm_term_types unif binders ctxt s abst env |> seq_try
      | (Bound i, Bound j) =>
          Util.bound_bound norm_term_types binders ctxt (i, j) env |> Seq.map (pair env) |> seq_try
      | (Free f, Free _) => rigid_rigid ctxt f t env
      | (Const c, Const _) => rigid_rigid ctxt c t env
      | (f $ x, g $ y) => ((Util.unify_term_types (Binders.binder_types binders) ctxt (x, y) env
          |> Util.comb_comb norm_thm_types (unif binders) ctxt (f, x) (g, y) |> seq_try)
          handle UBase.UNIF => raise FALLBACK (*types do not unify*))
      | _ => raise FALLBACK)
      handle FALLBACK =>
        (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
            Pretty.str "First-order unification failed.",
            Util.pretty_call_theory_unif binders ctxt (norm_st env st)
          ] |> Pretty.block |> Pretty.string_of);
        unify_theory binders ctxt st env)
  in
    (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "First-order E-unifying ",
        Util.pretty_unif_problem binders ctxt (norm_st env st)
      ] |> Pretty.string_of);
    unif binders ctxt st env)
    |> Seq.pull
  end)

(*standard first-order unification*)
val unify = e_unify Comb.fail_unify
val norms_unify = Util.eta_short_norms_unif

end
