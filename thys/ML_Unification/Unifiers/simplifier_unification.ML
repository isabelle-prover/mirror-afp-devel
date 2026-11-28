(*  Title:      ML_Unification/simplifier_unification.ML
    Author:     Kevin Kappelmann

Solving equations for unification problems with the simplifier.
*)
signature SIMPLIFIER_UNIFICATION =
sig
  include HAS_LOGGER
  (*solves "(s \<equiv>> t) \<equiv> rhs" via simplification of s when given a theorem
  "s \<equiv>> t \<Longrightarrow> (s \<equiv>> t) \<equiv> rhs"*)
  val SIMPS_TO_unify : thm -> Unification_Base.unifier
  (*solves "s \<equiv>\<^sup>?> t \<equiv> rhs" via simplification of s to s', followed by unification of
  "s' \<equiv>\<^sup>? t", when given a theorem "s \<equiv>\<^sup>?> t \<Longrightarrow> (s \<equiv>\<^sup>?> t) \<equiv> rhs"*)
  val SIMPS_TO_UNIF_unify : thm -> Unification_Base.joint_norms -> Unification_Base.unifier ->
    Unification_Base.unifier
  (*solves "s \<equiv>\<^sup>? t" via simplification followed by unification*)
  (*precondition: term types are unified and normalised*)
  val simp_unify : Unification_Base.joint_norms -> Unification_Base.unifier ->
    Unification_Base.unifier
  (*updates passed simplification unifier such that it aborts if no progress was made*)
  (*precondition: terms are normalised*)
  val simp_unify_progress : ((term * term) * (term * term) -> bool) ->
    Envir_Normalisation.term_norm * Envir_Normalisation.term_norm ->
    (Unification_Base.unifier -> Unification_Base.unifier) ->
    Unification_Base.unifier -> Unification_Base.unifier
end

structure Simplifier_Unification : SIMPLIFIER_UNIFICATION =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Simplifier_Unification"

structure TUtil = Tactic_Util
structure UUtil = Unification_Util

(*some "safe" solvers create instantiations via flex-flex pairs, which we disallow*)
fun safe_simp_tac ctxt =
  (*stop higher-order unifier from entering difficult unification problems*)
  let val ctxt = TUtil.set_kernel_ho_unif_bound 1 ctxt |> TUtil.silence_kernel_ho_bound_exceeded
  in TUtil.FLEX_PAIRS_UNCHANGED o Simplifier.safe_simp_tac ctxt end

fun match_tac ctxt = Tactic.match_tac ctxt o single

fun SIMPS_TO_unify preprocess_rule binders ctxt (tp as (lhs, _)) =
  if can Simps_To.dest_SIMPS_TO lhs
  then
    let fun tac tp =
      (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
          Pretty.block [Pretty.str "Solving ", Syntax.pretty_term ctxt @{term SIMPS_TO},
            Pretty.str " unification problem"],
          UUtil.pretty_unif_problem binders ctxt tp
        ] |> Pretty.block |> Pretty.string_of);
      match_tac ctxt preprocess_rule
      THEN' Simps_To.SIMPS_TO_tac (safe_simp_tac ctxt) ctxt)
    in
      Tactic_Unification.unify (K Same.same) (Tactic_Unification.env_tac_from_no_inst_tac o tac)
        binders ctxt tp
    end
  else K Seq.empty

fun SIMPS_TO_UNIF_unify preprocess_rule norms unif binders ctxt (tp as (lhs, _)) =
  if can Simps_To_Unif.dest_SIMPS_TO_UNIF lhs
  then
    let fun tac tp i (env, state) =
      (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
          Pretty.block [Pretty.str "Solving ", Syntax.pretty_term ctxt @{term SIMPS_TO_UNIF},
            Pretty.str " unification problem"],
          UUtil.pretty_unif_problem binders ctxt tp
        ] |> Pretty.block |> Pretty.string_of);
      Tactic_Unification.env_tac_from_no_inst_tac (match_tac ctxt preprocess_rule) i (env, state)
      |> Seq.maps (Simps_To_Unif.SIMPS_TO_UNIF_env_tac (safe_simp_tac ctxt) norms unif ctxt i))
    in Tactic_Unification.unify (#inst_norm_params norms) tac binders ctxt tp end
  else K Seq.empty

fun simp_unify norms2 unif2 binders ctxt =
  let open TUtil
    val norms_hop = UUtil.joint_norms_of_norms Higher_Order_Pattern_Unification.norms_match
    fun SIMPS_TO_UNIF_env_tac norms unif =
      Simps_To_Unif.SIMPS_TO_UNIF_env_tac (safe_simp_tac ctxt) norms unif ctxt
    fun eq_tac tp i (env, state) =
      (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
          Pretty.str "Solving unification problem via simplification followed by unification",
          UUtil.pretty_unif_problem binders ctxt tp
        ] |> Pretty.block |> Pretty.string_of);
      (Tactic_Unification.env_tac_from_no_inst_tac (match_tac ctxt
        (Thm.incr_indexes (Envir.maxidx_of env + 1) @{thm eq_if_SIMPS_TO_UNIF_if_SIMPS_TO_UNIF}))
      THEN' (fn i => fn (env, state) =>
        SIMPS_TO_UNIF_env_tac norms_hop
          (Unification_Combinator.flip_matcher Higher_Order_Pattern_Unification.match)
          i (Envir.empty (Envir.maxidx_of env), state)
        |> Seq.map (apfst (fn env' => UUtil.update_maxidx_envir (Envir.maxidx_of env') env)))
      THEN' SIMPS_TO_UNIF_env_tac norms2 unif2)
      i (env, state))
  in Tactic_Unification.unify (#inst_norm_params norms2) eq_tac binders ctxt end

fun simp_unify_progress teq (norm_s, norm_t) simp_unify unif binders ctxt (tp as (s, t)) env =
  Seq.make (fn _ =>
  let fun unify binders ctxt (s', t') env =
    let val tp' as (s', t') = (Same.commit (norm_s env) s', Same.commit (norm_t env) t')
    in
      if teq ((s, t), (s', t'))
      then (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
            Pretty.str "Simplification of ",
            UUtil.pretty_unif_problem binders ctxt tp,
            Pretty.str " failed (no progress)"
          ] |> Pretty.string_of);
        Seq.empty)
      else unif binders ctxt tp' env
    end
  in simp_unify unify binders ctxt tp env |> Seq.pull end)

end
