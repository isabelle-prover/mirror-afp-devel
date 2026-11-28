\<^marker>\<open>creator "Kevin Kappelmann"\<close>
section \<open>Setup for HOL\<close>
theory ML_Unification_HOL_Setup
  imports
    HOL.HOL
    ML_Unification_Hints
begin

lemma eq_eq_True: "P \<equiv> (P \<equiv> Trueprop True)" by standard+ simp_all
declare [[uhint config hint_preprocessor: \<open>Unification_Hints_Base.obj_logic_hint_preprocessor
  @{thm atomize_eq[symmetric]} (Conv.rewr_conv @{thm eq_eq_True})\<close>]]
and [[rec_uhint config hint_preprocessor: \<open>Unification_Hints_Base.obj_logic_hint_preprocessor
  @{thm atomize_eq[symmetric]} (Conv.rewr_conv @{thm eq_eq_True})\<close>]]

lemma eq_TrueI: "PROP P \<Longrightarrow> PROP P \<equiv> Trueprop True" by (standard) simp
declare [[ucombine \<open>Unification_Combine.eunif_data
    (Unification_Combine.metadata (\<^binding>\<open>SIMPS_TO_unify\<close>, Prio.HIGH),
    Simplifier_Unification.SIMPS_TO_unify @{thm eq_TrueI}
  |> Unification_Combinator.norm_unifier
    (Unification_Util.inst_norm_terms Mixed_Comb_Unification.norms_fo_hop_comb_unify)
  |> K)\<close>]]

declare [[ucombine \<open>
  let
    val e_unif = Mixed_Comb_Unification.fo_hop_comb_e_unify
    val norms = Mixed_Comb_Unification.norms_fo_hop_comb_unify
    (*ignore changes of schematic variables to avoid loops due to index-raising of some tactics*)
    fun simp_unif unify_theory = Simplifier_Unification.simp_unify_progress
        (Term_Util.are_variants_list o apply2 (fn (s, t) => [s, t]))
        (Unification_Util.inst_norm_terms norms)
        (Simplifier_Unification.SIMPS_TO_UNIF_unify @{thm eq_TrueI}
          (Unification_Util.joint_norms_of_norms norms))
        (e_unif unify_theory)
      |> Unification_Combinator.norm_unifier (Unification_Util.inst_norm_terms norms)
  in
    Unification_Combine.eunif_data
      (Unification_Combine.metadata (\<^binding>\<open>SIMPS_TO_UNIF_unify\<close>, Prio.HIGH), simp_unif)
  end\<close>]]

end
