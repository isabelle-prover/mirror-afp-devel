theory Superposition_Subsumption
  imports
    Superposition_Calculus.Grounded_Superposition
    First_Order_Clause_Simplification.Typed_Clause_Simplification
begin


section \<open>Subsumption\<close>

text \<open>A ground clause is redundant if a strict sub-multiset of it is in the set: the sub-multiset
  entails the clause and is smaller.\<close>

context ground_superposition_redundancy
begin

lemma redundant_if_strict_submset:
  assumes "D \<in> N" "D \<subset># C"
  shows "C \<in> GRed_F N"
proof -

  have "G_entails {D} {C}"
    using assms(2) true_cls_mono set_mset_mono subset_mset.less_imp_le
    unfolding G_entails_def true_clss_singleton
    by meson

  moreover have "D \<prec>\<^sub>c C"
    using assms(2)
    unfolding less\<^sub>c_def
    by (simp add: subset_implies_multp)

  ultimately show ?thesis
    using assms(1) empty_subsetI insert_subset
    unfolding Red_F_def
    by blast
qed

text \<open>A ground clause that the empty set entails is redundant in every set.\<close>

lemma redundant_if_valid:
  assumes "G_entails {} {C}"
  shows "C \<in> GRed_F N"
  using assms
  unfolding Red_F_def
  by blast

end

text \<open>Hence the superposition calculus has the simplification rules on typed equational clauses
  (\<^locale>\<open>simplifying_equational_clause_calculus\<close>), each registered as a simplification rule
  (\<^locale>\<open>simplification_rule\<close>) with its facts \<open>rule_redundant\<close> and \<open>rule_sound\<close>:
  \<open>subsumption\<close>, \<open>subsumption_resolution\<close>, the deletion of duplicate literals
  (\<open>duplicate_literal_deletion\<close>), the deletion of tautologies (\<open>tautology\<close>), and the deletion of
  reflexive negative literals (\<open>reflexive_literal_deletion\<close>).\<close>

context superposition_calculus
begin

sublocale_ext simplifying_equational_clause_calculus
  via typed_clause_calculus_lifting
  by unfold_locales (fact ground.redundant_if_strict_submset ground.redundant_if_valid)+

end

end
