theory Superposition_Welltypedness_Preservation
  imports Superposition
begin


section \<open>Preservation of welltypedness\<close>

text \<open>The conclusion of an inference is welltyped in its environment.\<close>

context superposition_calculus
begin

lemma eq_resolution_preserves_typing:
  assumes "eq_resolution (\<V>', D) (\<V>, C)"
  shows "clause.is_welltyped \<V> C"
  using assms
proof (cases "(\<V>', D)" "(\<V>, C)" rule: eq_resolution.cases)
  case (eq_resolutionI \<mu> t t' l D')

  have D': "clause.is_welltyped \<V>' D'"
    using eq_resolutionI(4)
    unfolding eq_resolutionI(5)
    by simp

  show ?thesis
    using
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
          eq_resolutionI(1) clause.is_welltyped_imp_welltyped_env_on[OF D']] D']
    unfolding eq_resolutionI(7, 8) .
qed

lemma eq_factoring_preserves_typing:
  assumes "eq_factoring (\<V>', D) (\<V>, C)"
  shows "clause.is_welltyped \<V> C"
  using assms
proof (cases "(\<V>', D)" "(\<V>, C)" rule: eq_factoring.cases)
  case (eq_factoringI \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 t\<^sub>1' l\<^sub>2 D' t\<^sub>2')

  have "clause.is_welltyped \<V> (D \<cdot> \<mu>)"
    using
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
        eq_factoringI(1) clause.is_welltyped_imp_welltyped_env_on[OF eq_factoringI(5)]]
        eq_factoringI(5)]
    unfolding eq_factoringI(10) .

  then show ?thesis
    using term.is_typed_imgu_unifies_pair[OF eq_factoringI(1)]
    unfolding eq_factoringI(6-9)
    by auto
qed

lemma superposition_preserves_typing:
  assumes "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
  shows "clause.is_welltyped \<V>\<^sub>3 C"
  using assms
proof (cases "(\<V>\<^sub>2, D)" "(\<V>\<^sub>1, E)" "(\<V>\<^sub>3, C)" rule: superposition.cases)
  case (superpositionI \<P> t\<^sub>1 \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<mu> t\<^sub>2 l\<^sub>1 l\<^sub>2 c\<^sub>1 t\<^sub>1' t\<^sub>2' E' D')

  have E_\<rho>\<^sub>1: "clause.is_welltyped \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1)" and D_\<rho>\<^sub>2: "clause.is_welltyped \<V>\<^sub>3' (D \<cdot> \<rho>\<^sub>2)"
    using
      clause.is_welltyped_subst_stability[OF superpositionI(20, 16)]
      clause.is_welltyped_subst_stability[OF superpositionI(21, 17)] .

  have "clause.is_welltyped \<V>\<^sub>3 (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu>)" and "clause.is_welltyped \<V>\<^sub>3 (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu>)"
    using
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
          superpositionI(6) clause.is_welltyped_imp_welltyped_env_on[OF E_\<rho>\<^sub>1]] E_\<rho>\<^sub>1]
      clause.is_welltyped_subst_stability[OF is_typed_imgu_type_preserving_on_clause[OF
          superpositionI(6) clause.is_welltyped_imp_welltyped_env_on[OF D_\<rho>\<^sub>2]] D_\<rho>\<^sub>2]
    unfolding superpositionI(27) .

  then obtain \<tau> \<tau>' where
    c\<^sub>1: "welltyped \<V>\<^sub>3 (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1 \<cdot>t\<^sub>c \<mu>)\<langle>t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<cdot>t \<mu>\<rangle> \<tau>" and
    t\<^sub>1': "welltyped \<V>\<^sub>3 (t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<cdot>t \<mu>) \<tau>" and
    t\<^sub>2: "welltyped \<V>\<^sub>3 (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<cdot>t \<mu>) \<tau>'" and
    t\<^sub>2': "welltyped \<V>\<^sub>3 (t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<cdot>t \<mu>) \<tau>'" and
    E': "clause.is_welltyped \<V>\<^sub>3 (E' \<cdot> \<rho>\<^sub>1 \<cdot> \<mu>)" and
    D': "clause.is_welltyped \<V>\<^sub>3 (D' \<cdot> \<rho>\<^sub>2 \<cdot> \<mu>)"
    using term.is_typed_imgu_unifies_pair[OF superpositionI(6)]
    unfolding superpositionI(22-25)
    by (simp add: \<P>_simps[OF superpositionI(1)] \<P>_is_welltyped[OF superpositionI(1)]) blast

  have "welltyped \<V>\<^sub>3 (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1 \<cdot>t\<^sub>c \<mu>)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<cdot>t \<mu>\<rangle> \<tau>"
    using term.welltyped_context_compatible[OF t\<^sub>2 t\<^sub>2' c\<^sub>1] .

  then show ?thesis
    using t\<^sub>1' E' D'
    unfolding superpositionI(26)
    by (auto simp: \<P>_simps[OF superpositionI(1)] \<P>_is_welltyped[OF superpositionI(1)])
qed

end

end
