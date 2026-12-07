theory Ordered_Resolution_Welltypedness_Preservation
  imports Ordered_Resolution
begin


section \<open>Preservation of welltypedness\<close>

text \<open>The conclusion of an inference is welltyped in its environment.\<close>

context ordered_resolution_calculus
begin

lemma factoring_preserves_typing:
  assumes "factoring (\<V>', D) (\<V>, C)"
  shows "clause.is_welltyped \<V> C"
  using assms
proof (cases "(\<V>', D)" "(\<V>, C)" rule: factoring.cases)
  case (factoringI \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 l\<^sub>2 D')

  have "clause.is_welltyped \<V> (D \<cdot> \<mu>)"
    using
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
        factoringI(1) clause.is_welltyped_imp_welltyped_env_on[OF factoringI(4)]] factoringI(4)]
    unfolding factoringI(9) .

  then show ?thesis
    unfolding factoringI(5, 8)
    by simp
qed

lemma resolution_preserves_typing:
  assumes "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
  shows "clause.is_welltyped \<V>\<^sub>3 C"
  using assms
proof (cases "(\<V>\<^sub>2, D)" "(\<V>\<^sub>1, E)" "(\<V>\<^sub>3, C)" rule: resolution.cases)
  case (resolutionI \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 l\<^sub>2 E' D')

  have E_\<rho>\<^sub>1: "clause.is_welltyped \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1)" and D_\<rho>\<^sub>2: "clause.is_welltyped \<V>\<^sub>3' (D \<cdot> \<rho>\<^sub>2)"
    using
      clause.is_welltyped_subst_stability[OF resolutionI(14, 10)]
      clause.is_welltyped_subst_stability[OF resolutionI(15, 11)] .

  have "clause.is_welltyped \<V>\<^sub>3 (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu>)" and "clause.is_welltyped \<V>\<^sub>3 (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu>)"
    using
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
          resolutionI(4) clause.is_welltyped_imp_welltyped_env_on[OF E_\<rho>\<^sub>1]] E_\<rho>\<^sub>1]
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
          resolutionI(4) clause.is_welltyped_imp_welltyped_env_on[OF D_\<rho>\<^sub>2]] D_\<rho>\<^sub>2]
    unfolding resolutionI(21) .

  then show ?thesis
    unfolding resolutionI(16-20)
    by simp
qed

end

end
