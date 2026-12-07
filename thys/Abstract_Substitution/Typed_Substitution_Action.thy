theory Typed_Substitution_Action
  imports
    Substitution_Action
    Typed_Abstract_Substitution
begin


section \<open>Typed Substitution Actions\<close>

locale base_typed_substitution_action =
  substitution_action where subst = subst and vars = vars +
  type: substitution_action where
    subst = type_subst and vars = type_vars and is_ground = type_is_ground +
  base_typed_abstract_substitution where subst = subst and welltyped = welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    vars :: "'expr \<Rightarrow> 'v set" and
    type_vars :: "'ty \<Rightarrow> 'v set" and
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)

locale type_vars_subset =
  base_typed_substitution_action +
  assumes type_vars_subset:
    "\<And>\<V> e \<tau>. \<V> \<turnstile> e : \<tau> \<Longrightarrow> type_vars \<tau> \<subseteq> vars e \<union> \<Union> (type_vars ` ran (\<V> |` vars e))"
begin

lemma type_vars_ground:
  assumes "is_ground e" "\<V> \<turnstile> e : \<tau>"
  shows "type_vars \<tau> = {}"
  using type_vars_subset[OF assms(2)] is_ground_imp[OF assms(1)]
  by simp

end

lemma type_vars_subset_const [locale_witness]:
  assumes
    "base_typed_substitution_action comp_subst id_subst is_ground type_subst type_is_ground subst
      vars (const {}) welltyped"
  shows
    "type_vars_subset comp_subst id_subst is_ground type_subst type_is_ground subst vars (const {})
      welltyped"
proof -

  interpret base_typed_substitution_action comp_subst id_subst is_ground type_subst type_is_ground
    subst vars "const {}" welltyped
    using assms .

  show ?thesis
    by unfold_locales simp
qed

end
