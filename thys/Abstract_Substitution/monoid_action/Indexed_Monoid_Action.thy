theory Indexed_Monoid_Action
  imports Monoid_Action
begin

locale indexed_right_monoid_action =
  right_monoid_action comp id "apply"
  for comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and id :: 'f and "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" +
  fixes sort :: "'a \<Rightarrow> 'sort"

end
