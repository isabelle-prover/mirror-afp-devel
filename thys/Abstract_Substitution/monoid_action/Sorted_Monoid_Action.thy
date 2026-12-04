theory Sorted_Monoid_Action
  imports
    Indexed_Monoid_Action
    Const_Function
    Locale_Witness
begin

locale sorted_right_monoid_action =
  indexed_right_monoid_action +
  assumes sort_apply [simp]: "\<And>a f. sort (apply a f) = sort a"

lemma sorted_right_monoid_action_const [locale_witness]:
  fixes comp id "apply"
  assumes "right_monoid_action comp id apply"
  shows "sorted_right_monoid_action comp id apply (const the_sort)"
proof -

  interpret right_monoid_action comp id "apply"
    using assms .

  show ?thesis
    by unfold_locales simp
qed

locale sorted_right_monoid_action_conversion =
  conditional_right_monoid_action_conversion +
  a: sorted_right_monoid_action where sort = sort +
  b: sorted_right_monoid_action where
    comp = comp' and id = id' and "apply" = apply' and sort = sort'
  for
    sort :: "'a \<Rightarrow> 'sort" and
    sort' :: "'b \<Rightarrow> 'sort" +
  assumes
    sort_apply_to_if [simp]: "\<And>a t. is_convertible a \<Longrightarrow> sort' (apply_to a t) = sort a" and
    sort_apply_from [simp]: "\<And>b f. sort (apply_from b f) = sort' b"

text \<open>Every conversion is sorted with a single sort. This is only a witness and not a sublocale of
  @{locale conditional_right_monoid_action_conversion}: its facts would clash with the ones of other
  conversions under the same qualifier.\<close>

lemma sorted_right_monoid_action_conversion_const [locale_witness]:
  fixes comp id "apply"
  assumes
    "conditional_right_monoid_action_conversion comp id apply comp' id' apply' apply_to apply_from
      comp_to_from comp_from_to comp_a_to comp_to_b comp_b_from comp_from_a is_convertible"
  shows
    "sorted_right_monoid_action_conversion comp id apply comp' id' apply' apply_to apply_from
      comp_to_from comp_from_to comp_a_to comp_to_b comp_b_from comp_from_a is_convertible
      (const the_sort) (const the_sort)"
proof -

  interpret conditional_right_monoid_action_conversion comp id "apply" comp' id' apply' apply_to
    apply_from comp_to_from comp_from_to comp_a_to comp_to_b comp_b_from comp_from_a is_convertible
    using assms .

  show ?thesis
    by unfold_locales auto
qed

end
