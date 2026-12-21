theory Sorted_Monoid_Action
  imports
    Monoid_Action
    Const_Function
    Locale_Witness
begin

locale sorted_right_monoid_action =
  right_monoid_action comp id "apply"
  for comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and id :: 'f and "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" +
  fixes sort :: "'a \<Rightarrow> 'sort"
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

end
