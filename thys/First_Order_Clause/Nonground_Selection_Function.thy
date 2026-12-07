theory Nonground_Selection_Function
  imports
    Clause_Substitution_Lifting
    Selection_Function
begin

context clause_grounding_lifting
begin

definition is_select_grounding where
  "is_select_grounding select select\<^sub>G \<equiv> \<forall>C\<^sub>G. \<exists>C \<gamma>.
    clause.is_ground (C \<cdot> \<gamma>) \<and>
    C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>) \<and>
    select\<^sub>G C\<^sub>G = clause.to_ground ((select C) \<cdot> \<gamma>)"

end

locale nonground_selection_function =
  clause_grounding_lifting where sub_to_ground = sub_to_ground +
  clause_substitution_action_lifting +
  selection_function select
  for
    select :: "'a clause \<Rightarrow> 'a clause" and
    sub_to_ground :: "'a \<Rightarrow> 'a\<^sub>G"
begin

abbreviation is_grounding :: "'a\<^sub>G select \<Rightarrow> bool" where
  "is_grounding select\<^sub>G \<equiv> is_select_grounding select select\<^sub>G"

definition select\<^sub>G\<^sub>s where
  "select\<^sub>G\<^sub>s = { select\<^sub>G. is_grounding select\<^sub>G }"

definition select\<^sub>G_simple where
  "select\<^sub>G_simple C = clause.to_ground (select (clause.from_ground C))"

lemma select\<^sub>G_simple: "is_grounding select\<^sub>G_simple"
  unfolding is_select_grounding_def select\<^sub>G_simple_def
  using clause.ground.from_is_viewable clause.ground.to_from clause.subst_id_subst
  by metis

lemma select_is_ground:
  assumes "clause.is_ground C"
  shows "clause.is_ground (select C)"
  using assms clause.submset_is_ground select_subset
  by blast

lemma is_ground_in_selection:
  assumes "l \<in># select (clause.from_ground C)"
  shows "literal.is_ground l"
  using assms clause.ground.from_is_viewable select_is_ground
  by blast

lemma select_ground_subst:
  assumes "clause.is_ground (C \<cdot> \<gamma>)"
  shows "clause.is_ground (select C \<cdot> \<gamma>)"
  using assms select_subset
  unfolding clause.is_ground_def
  by auto

lemma select_neg_subst:
  assumes "l \<in># select C \<cdot> \<gamma>"
  shows "is_neg l"
  using assms literal.subst_neg_stable select_negative_literals
  unfolding clause.subst_def
  by blast

lemma select_vars_subset: "clause.vars (select C) \<subseteq> clause.vars C"
  using select_subset clause.submset_vars_subset
  by simp

end

end
