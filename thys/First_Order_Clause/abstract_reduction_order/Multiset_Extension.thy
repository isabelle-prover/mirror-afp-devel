theory Multiset_Extension
  imports
    Restricted_Order
    Monoid_Action.Multiset_Extra
begin


section \<open>Multiset Extensions\<close>

locale multiset_extension = base: strict_order +
  fixes to_mset :: "'b \<Rightarrow> 'a multiset"
begin

definition multiset_extension :: "'b \<Rightarrow> 'b \<Rightarrow> bool" where
  "multiset_extension b1 b2 \<equiv> multp (\<prec>) (to_mset b1) (to_mset b2)"

named_notation less_m: multiset_extension

text \<open>The multiset extension is the pullback of the multiset order along the encoding into
  multisets.\<close>

sublocale multiset: strict_order "multp (\<prec>)"
proof unfold_locales

  show "transp (multp (\<prec>))"
    by (rule transp_multp)
next

  show "asymp (multp (\<prec>))"
    by (simp add: asympD asymp_multp\<^sub>H\<^sub>O asymp_onI multp_eq_multp\<^sub>H\<^sub>O base.asymp base.transp)
qed

sublocale strict_order_pullback where
  R = "multp (\<prec>)" and lift = to_mset and less = "(\<prec>\<^sub>m)"
proof unfold_locales
  fix b b'

  show "b \<prec>\<^sub>m b' \<longleftrightarrow> multp (\<prec>) (to_mset b) (to_mset b')"
    unfolding multiset_extension_def ..
qed

text \<open>The reflexive closure of the multiset extension is \<open>\<preceq>\<^sub>m\<close>; \<open>\<preceq>\<close> stays with the order of the
  elements.\<close>

no_named_notation less_eq: less_eq
named_notation less_eq_m: less_eq

text \<open>The standard ways to compare multiset extensions: replacing a nonempty part by smaller
  elements, bounding all elements with one element of the other side, and cancelling a common
  part.\<close>

lemma multiset_extension_if_one_step:
  assumes
    "to_mset b = I + K"
    "to_mset b' = I + J"
    "J \<noteq> {#}"
    "\<forall>k \<in># K. \<exists>j \<in># J. k \<prec> j"
  shows "b \<prec>\<^sub>m b'"
  unfolding multiset_extension_def assms(1, 2)
  using one_step_implies_multp[OF assms(3, 4)] .

lemma multiset_extension_if_all_less:
  assumes "x \<in># to_mset b'" "\<forall>y \<in># to_mset b. y \<prec> x"
  shows "b \<prec>\<^sub>m b'"
  using assms
  by (intro multiset_extension_if_one_step[of b "{#}" "to_mset b" b' "to_mset b'"]) auto

lemma multiset_extension_cancel:
  assumes "to_mset b = I + K" "to_mset b' = I + J"
  shows "b \<prec>\<^sub>m b' \<longleftrightarrow> multp (\<prec>) K J"
  unfolding multiset_extension_def assms add.commute[of I]
  using multp_cancel[OF base.transp base.irreflp_on_less] .

end


subsection \<open>Wellfounded Multiset Extensions\<close>

locale wellfounded_multiset_extension =
  base: wellfounded_strict_order +
  multiset_extension
begin

sublocale multiset: restricted_wellfounded_strict_order "multp (\<prec>)" "range to_mset"
proof unfold_locales

  show "wfp_on (range to_mset) (multp (\<prec>))"
    using wfp_multp[OF base.wfp] subset_UNIV
    by (rule wfp_on_subset)
qed

sublocale wellfounded_strict_order_pullback where
  R = "multp (\<prec>)" and lift = to_mset and less = "(\<prec>\<^sub>m)"
  by unfold_locales

end

text \<open>The multiset extension of an order that is wellfounded on a set is wellfounded on the
  expressions whose elements are in that set.\<close>

locale restricted_wellfounded_multiset_extension =
  base: restricted_wellfounded_strict_order +
  multiset_extension
begin

sublocale multiset: restricted_wellfounded_strict_order
  "multp (\<prec>)" "to_mset ` {b. set_mset (to_mset b) \<subseteq> restriction}"
proof unfold_locales

  have "wfp_on {b. set_mset b \<subseteq> restriction} (multp (\<prec>))"
    using wfp_on_multp[OF base.transp base.wfp] .

  then show "wfp_on (to_mset ` {b. set_mset (to_mset b) \<subseteq> restriction}) (multp (\<prec>))"
    by (rule wfp_on_subset) auto
qed

sublocale restricted_wellfounded_strict_order_pullback where
  R = "multp (\<prec>)" and lift = to_mset and less = "(\<prec>\<^sub>m)" and
  restriction = "{b. set_mset (to_mset b) \<subseteq> restriction}"
  by unfold_locales

end


subsection \<open>Total Multiset Extensions\<close>

text \<open>The multiset extension of an order that is total on a set is total on the expressions whose
  elements are in that set if the encoding into multisets is injective.\<close>

locale restricted_total_multiset_extension =
  base: restricted_total_strict_order +
  multiset_extension +
  injection where f = to_mset
begin

sublocale multiset: restricted_total_strict_order
  "multp (\<prec>)" "to_mset ` {b. set_mset (to_mset b) \<subseteq> restriction}"
proof unfold_locales

  have "totalp_on {b. set_mset b \<subseteq> restriction} (multp (\<prec>))"
    using totalp_on_multp[OF base.totalp base.transp]
    by fastforce

  then show "totalp_on (to_mset ` {b. set_mset (to_mset b) \<subseteq> restriction}) (multp (\<prec>))"
    by (rule totalp_on_subset) auto
qed

sublocale restricted_total_strict_order_pullback where
  R = "multp (\<prec>)" and lift = to_mset and less = "(\<prec>\<^sub>m)" and
  restriction = "{b. set_mset (to_mset b) \<subseteq> restriction}"
  by unfold_locales

end

text \<open>The multiset extension of a total order is total. It is not registered as the restricted
  extension above with the restriction @{term UNIV}: its restriction would differ syntactically
  from @{term UNIV}, and the two instances of @{locale restricted_total_strict_order} would clash
  in every interpretation.\<close>

locale total_multiset_extension =
  base: total_strict_order +
  multiset_extension +
  injection where f = to_mset
begin

sublocale multiset: restricted_total_strict_order "multp (\<prec>)" "range to_mset"
proof unfold_locales

  have "totalp (multp (\<prec>))"
    using totalp_on_multp[OF base.totalp base.transp]
    by fastforce

  then show "totalp_on (range to_mset) (multp (\<prec>))"
    using subset_UNIV
    by (rule totalp_on_subset)
qed

sublocale total_strict_order_pullback where
  R = "multp (\<prec>)" and lift = to_mset and less = "(\<prec>\<^sub>m)"
  by unfold_locales

end

locale total_wellfounded_multiset_extension =
  wellfounded_multiset_extension +
  total_multiset_extension

end
