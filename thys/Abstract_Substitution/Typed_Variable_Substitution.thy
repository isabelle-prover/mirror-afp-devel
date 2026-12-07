theory Typed_Variable_Substitution
  imports
    Variable_Substitution
    Typed_Abstract_Substitution
begin


section \<open>Typed Variable Substitutions\<close>

locale base_typed_variable_substitution =
  base_variable_substitution where subst = subst and apply_subst = apply_subst +
  base_typed_abstract_substitution where subst = subst and welltyped = welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>v\<close> 69) and
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)
begin

abbreviation type_preserving_on ::
  "'v set \<Rightarrow> ('v \<rightharpoonup> 'ty) \<Rightarrow> ('v \<rightharpoonup> 'ty) \<Rightarrow> 'subst \<Rightarrow> bool" where
  "type_preserving_on X \<V> \<V>' \<sigma> \<equiv>
    \<forall>x \<in> X. \<forall>\<tau>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<longrightarrow> \<V>' \<turnstile> x \<cdot>v \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"

abbreviation type_preserving :: "('v \<rightharpoonup> 'ty) \<Rightarrow> ('v \<rightharpoonup> 'ty) \<Rightarrow> 'subst \<Rightarrow> bool" where
  "type_preserving \<equiv> type_preserving_on UNIV"

text \<open>Often both environments are the same, e.g.\ for groundings.\<close>

abbreviation type_preserving_within :: "'v set \<Rightarrow> ('v \<rightharpoonup> 'ty) \<Rightarrow> 'subst \<Rightarrow> bool" where
  "type_preserving_within X \<V> \<sigma> \<equiv> type_preserving_on X \<V> \<V> \<sigma>"

definition type_subst_env :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'subst \<Rightarrow> ('v \<rightharpoonup> 'ty)"
  (infixl \<open>\<cdot>\<V>\<close> 69) where
  "\<V> \<cdot>\<V> \<sigma> = (\<lambda>x. \<V> x \<cdot>\<tau>? \<sigma>)"

lemma type_subst_env_apply [simp]: "(\<V> \<cdot>\<V> \<sigma>) x = \<V> x \<cdot>\<tau>? \<sigma>"
  by (simp add: type_subst_env_def)

lemma type_subst_env_id_subst [simp]: "\<V> \<cdot>\<V> id_subst = \<V>"
  unfolding type_subst_env_def
  by (simp add: option.map_ident)

lemma type_preserving_on_subset:
  assumes "type_preserving_on Y \<V> \<V>' \<sigma>" "X \<subseteq> Y"
  shows "type_preserving_on X \<V> \<V>' \<sigma>"
  using assms
  by blast

lemma type_preserving_on_union [simp]:
  "type_preserving_on (X \<union> Y) \<V> \<V>' \<sigma> \<longleftrightarrow>
    type_preserving_on X \<V> \<V>' \<sigma> \<and> type_preserving_on Y \<V> \<V>' \<sigma>"
  using Set.ball_Un .

lemma type_preserving_on_id_subst [intro]: "type_preserving_within X \<V> id_subst"
  by simp

end

text \<open>A variable can only have the type that the environment assigns to it.\<close>

locale welltyped_id_subst =
  base_typed_variable_substitution +
  assumes welltyped_id_subst_type:
    "\<And>\<V> x \<tau>. exists_nonground \<Longrightarrow> \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow> \<V> x = Some \<tau>"
begin

lemma type_of_id_subst:
  assumes exists_nonground and "is_welltyped \<V> (x \<cdot>v id_subst)"
  shows "type_of \<V> (x \<cdot>v id_subst) = \<V> x"
  using assms welltyped_id_subst_type
  by (metis type_of_Some_iff)

end

end
