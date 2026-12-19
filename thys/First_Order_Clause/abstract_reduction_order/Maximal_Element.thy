theory Maximal_Element
  imports
    Restricted_Order
    Min_Max_Least_Greatest.Min_Max_Least_Greatest_Multiset
begin


section \<open>Minimal and maximal elements of strict orders\<close>

text \<open>The integration of \<^session>\<open>Min_Max_Least_Greatest\<close> into the type classes \<^class>\<open>order\<close> and \<^class>\<open>linorder\<close>,
  stated for \<^locale>\<open>strict_order\<close> and \<^locale>\<open>total_strict_order\<close>, which are not sublocales of these classes
  due to performance reasons.\<close>

(* TODO: Get rid of this if locale performance is better *)
locale strict_order_mset_extrema = strict_order
begin

abbreviation is_minimal_in_mset where
  "is_minimal_in_mset \<equiv> is_minimal_in_mset_wrt (\<prec>)"

abbreviation is_maximal_in_mset where
  "is_maximal_in_mset \<equiv> is_maximal_in_mset_wrt (\<prec>)"

abbreviation is_strictly_minimal_in_mset where
  "is_strictly_minimal_in_mset \<equiv> is_strictly_minimal_in_mset_wrt (\<prec>)"

abbreviation is_strictly_maximal_in_mset where
  "is_strictly_maximal_in_mset \<equiv> is_strictly_maximal_in_mset_wrt (\<prec>)"

lemmas is_minimal_in_mset_iff =
  is_minimal_in_mset_wrt_iff[OF transp_on_less asymp_on_less]

lemmas is_maximal_in_mset_iff =
  is_maximal_in_mset_wrt_iff[OF transp_on_less asymp_on_less]

lemmas is_strictly_minimal_in_mset_iff =
  is_strictly_minimal_in_mset_wrt_iff[OF transp_on_less asymp_on_less]

lemmas is_strictly_maximal_in_mset_iff =
  is_strictly_maximal_in_mset_wrt_iff[OF transp_on_less asymp_on_less]

lemmas is_minimal_in_mset_if_is_strictly_minimal_in_mset[intro] =
  is_minimal_in_mset_wrt_if_is_strictly_minimal_in_mset_wrt[OF transp_on_less asymp_on_less]

lemmas is_maximal_in_mset_if_is_strictly_maximal_in_mset[intro] =
  is_maximal_in_mset_wrt_if_is_strictly_maximal_in_mset_wrt[OF transp_on_less asymp_on_less]

lemmas ex_minimal_in_mset =
  ex_minimal_in_mset_wrt[OF transp_on_less asymp_on_less]

lemmas ex_maximal_in_mset =
  ex_maximal_in_mset_wrt[OF transp_on_less asymp_on_less]

lemmas explode_maximal_in_mset =
  explode_maximal_in_mset_wrt[OF transp_on_less asymp_on_less]

lemmas explode_strictly_maximal_in_mset =
  explode_strictly_maximal_in_mset_wrt[OF transp_on_less asymp_on_less]

lemmas is_minimal_in_filter_mset_iff =
  is_minimal_in_filter_mset_wrt_iff[OF transp_on_less asymp_on_less]

end

sublocale strict_order \<subseteq> order?: strict_order_mset_extrema
  by intro_locales

locale total_strict_order_mset_extrema = total_strict_order + strict_order_mset_extrema
begin

abbreviation is_least_in_mset where
  "is_least_in_mset \<equiv> is_least_in_mset_wrt (\<prec>)"

abbreviation is_greatest_in_mset where
  "is_greatest_in_mset \<equiv> is_greatest_in_mset_wrt (\<prec>)"

lemmas is_least_in_mset_iff =
  is_least_in_mset_wrt_iff[OF transp_on_less asymp_on_less totalp_on_less]

lemmas is_greatest_in_mset_iff =
  is_greatest_in_mset_wrt_iff[OF transp_on_less asymp_on_less totalp_on_less]

lemmas is_minimal_in_mset_if_is_least_in_mset[intro] =
  is_minimal_in_mset_wrt_if_is_least_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas is_maximal_in_mset_if_is_greatest_in_mset[intro] =
  is_maximal_in_mset_wrt_if_is_greatest_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas Uniq_is_minimal_in_mset[intro] =
  Uniq_is_minimal_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas Uniq_is_maximal_in_mset[intro] =
  Uniq_is_maximal_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas Uniq_is_least_in_mset[intro] =
  Uniq_is_least_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas Uniq_is_greatest_in_mset[intro] =
  Uniq_is_greatest_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas Uniq_is_strictly_minimal_in_mset[intro] =
  Uniq_is_strictly_minimal_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas Uniq_is_strictly_maximal_in_mset[intro] =
  Uniq_is_strictly_maximal_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas is_least_in_mset_iff_is_minimal_and_count_eq_one =
  is_least_in_mset_wrt_iff_is_minimal_and_count_eq_one[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas is_greatest_in_mset_iff_is_maximal_and_count_eq_one =
  is_greatest_in_mset_wrt_iff_is_maximal_and_count_eq_one[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas count_ge_2_if_minimal_in_mset_and_not_least_in_mset =
  count_ge_2_if_minimal_in_mset_wrt_and_not_least_in_mset_wrt[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas count_ge_2_if_maximal_in_mset_and_not_greatest_in_mset =
  count_ge_2_if_maximal_in_mset_wrt_and_not_greatest_in_mset_wrt[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas explode_greatest_in_mset =
  explode_greatest_in_mset_wrt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas multp\<^sub>H\<^sub>O_if_maximal_less_that_maximal =
  multp\<^sub>H\<^sub>O_if_maximal_wrt_less_that_maximal_wrt[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas multp\<^sub>D\<^sub>M_if_maximal_less_that_maximal =
  multp\<^sub>D\<^sub>M_if_maximal_wrt_less_that_maximal_wrt[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas multp_if_maximal_less_that_maximal =
  multp_if_maximal_wrt_less_that_maximal_wrt[OF transp_on_less asymp_on_less
    totalp_on_less]

lemmas multp\<^sub>H\<^sub>O_if_same_maximal_and_count_lt =
  multp\<^sub>H\<^sub>O_if_same_maximal_wrt_and_count_lt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas multp_if_same_maximal_and_count_lt =
  multp_if_same_maximal_wrt_and_count_lt[OF transp_on_less asymp_on_less totalp_on_less]

lemmas less_than_maximal_if_multp\<^sub>H\<^sub>O =
  less_than_maximal_wrt_if_multp\<^sub>H\<^sub>O[OF transp_on_less asymp_on_less totalp_on_less]

end

sublocale total_strict_order \<subseteq> order?: total_strict_order_mset_extrema
  by intro_locales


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
