theory Maximal_Element
  imports
    Restricted_Order
    Min_Max_Least_Greatest.Min_Max_Least_Greatest_Multiset
begin


section \<open>Maximal elements\<close>

text \<open>The maximal and strictly maximal elements of an object with a multiset of elements, e.g.\ the
  literals of a clause or the sub-expressions of an expression.\<close>

locale maximal_element = strict_order +
  fixes to_mset :: "'b \<Rightarrow> 'a multiset"
begin

abbreviation is_maximal :: "'a \<Rightarrow> 'b \<Rightarrow> bool" where
  "is_maximal a b \<equiv> is_maximal_in_mset_wrt (\<prec>) (to_mset b) a"

abbreviation is_strictly_maximal :: "'a \<Rightarrow> 'b \<Rightarrow> bool" where
  "is_strictly_maximal a b \<equiv> is_strictly_maximal_in_mset_wrt (\<prec>) (to_mset b) a"

lemmas is_maximal_def = is_maximal_in_mset_iff

lemmas is_strictly_maximal_def = is_strictly_maximal_in_mset_iff

lemmas is_maximal_if_is_strictly_maximal =
  is_maximal_in_mset_if_is_strictly_maximal_in_mset

lemma is_maximal_in_to_mset:
  assumes "is_maximal a b"
  shows "a \<in># to_mset b"
  using assms
  unfolding is_maximal_def
  by (rule conjunct1)

lemma is_strictly_maximal_in_to_mset:
  assumes "is_strictly_maximal a b"
  shows "a \<in># to_mset b"
  using assms
  unfolding is_strictly_maximal_def
  by (rule conjunct1)

lemma to_mset_not_empty_if_is_maximal [intro]: "is_maximal a b \<Longrightarrow> to_mset b \<noteq> {#}"
  using is_maximal_in_to_mset
  by fastforce

lemma to_mset_not_empty_if_is_strictly_maximal [intro]:
  "is_strictly_maximal a b \<Longrightarrow> to_mset b \<noteq> {#}"
  using is_strictly_maximal_in_to_mset
  by fastforce

end

end
