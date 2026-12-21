theory Typed_Clause_Validity
  imports First_Order_Clause.Grounded_Typed_Clause_Calculus
begin


section \<open>Valid typed clauses\<close>

text \<open>A typed clause is redundant if all its ground instances are valid, that is, the empty set
  entails them. The ground criterion has to admit this: a valid ground clause is redundant in
  every set. A test for validity then has to show only validity, not redundancy.\<close>

locale tautology_deleting_typed_clause_calculus_lifting =
  typed_clause_calculus_lifting +
  assumes ground_tautology_deletion: "\<And>N C. G_entails {} {C} \<Longrightarrow> C \<in> GRed_F N"
begin

lemma redundant_if_ground_instances_valid:
  assumes "\<And>C\<^sub>G. C\<^sub>G \<in> ground_instances C \<Longrightarrow> G_entails {} {C\<^sub>G}"
  shows "C \<in> Red_F_\<G> N"
  using assms ground_tautology_deletion
  unfolding redundant_iff
  by blast

end

text \<open>A clause with an atom that occurs both positive and negative is redundant, if the ground
  entailment makes every such ground clause valid: every ground instance of the clause has the
  atom with both polarities.\<close>

locale complementary_deleting_typed_clause_calculus_lifting =
  tautology_deleting_typed_clause_calculus_lifting +
  assumes ground_complementary: "\<And>a C. Pos a \<in># C \<Longrightarrow> Neg a \<in># C \<Longrightarrow> G_entails {} {C}"
begin

lemma redundant_if_complementary:
  assumes "Pos a \<in># C" "Neg a \<in># C"
  shows "(\<V>, C) \<in> Red_F_\<G> N"
proof (rule redundant_if_ground_instances_valid)
  fix C\<^sub>G
  assume "C\<^sub>G \<in> ground_instances (\<V>, C)"

  then obtain \<gamma> where C\<^sub>G: "C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>)"
    unfolding ground_instances_Pair
    by blast

  have literal_in:
    "literal.to_ground (l \<cdot>l \<gamma>) \<in># clause.to_ground (C \<cdot> \<gamma>)" if "l \<in># C" for l
    using clause.subst_in_to_set_subst[OF that]
    unfolding clause.to_ground_eq
    by blast

  show "G_entails {} {C\<^sub>G}"
    using literal_in[OF assms(1)] literal_in[OF assms(2)] ground_complementary
    unfolding C\<^sub>G
    by force
qed

end

end
