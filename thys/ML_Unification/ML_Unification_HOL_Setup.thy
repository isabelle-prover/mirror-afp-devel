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
    (Unification_Util.inst_norm_term' Mixed_Comb_Unification.norms_fo_hop_comb_unify)
  |> K)\<close>]]

declare [[ucombine \<open>
  let open Term_Normalisation
    (*ignore changes of schematic variables to avoid loops due to index-raising of some tactics*)
    val eq_beta_eta_dummy_vars = apply2 (Same.commit beta_eta_short #> Same.commit dummy_vars) #> (op aconv)
    val e_unif = Mixed_Comb_Unification.fo_hop_comb_e_unify
    val norms = Mixed_Comb_Unification.norms_fo_hop_comb_unify
    fun simp_unif unify_theory = Simplifier_Unification.simp_unify_progress eq_beta_eta_dummy_vars
      (Unification_Util.inst_norm_term' norms)
      (Simplifier_Unification.SIMPS_TO_UNIF_unify @{thm eq_TrueI} norms) (e_unif unify_theory)
      |> Unification_Combinator.norm_unifier (#inst_term norms)
  in
    Unification_Combine.eunif_data
      (Unification_Combine.metadata (\<^binding>\<open>SIMPS_TO_UNIF_unify\<close>, Prio.HIGH), simp_unif)
  end\<close>]]

end
