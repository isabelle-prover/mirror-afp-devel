theory Restricted_Order
  imports
    (* TODO: Complete_Non_Orders.Binary_Relations, once its sublocales of preorder, order and
       linorder use a qualifier other than HOL's "order" *)
    Monoid_Action.Injection
    Abstract_Reduction_Order_Notation
begin


section \<open>Restricted Orders\<close>

text \<open>A relation \<open>R\<^sub>r\<close> is the pullback of a relation \<open>R\<close> along \<open>lift\<close> if it relates exactly the
  elements whose lifts are related by \<open>R\<close>. It is a restriction of \<open>R\<close> if \<open>lift\<close> is injective.\<close>

locale relation_pullback =
  fixes
    R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and
    R\<^sub>r :: "'b \<Rightarrow> 'b \<Rightarrow> bool" and
    lift :: "'b \<Rightarrow> 'a"
  assumes R\<^sub>r_iff: "R\<^sub>r b b' \<longleftrightarrow> R (lift b) (lift b')"

locale relation_restriction =
  restriction: relation_pullback +
  restriction: injection where f = lift


subsection \<open>Strict Orders\<close>

locale strict_order =
  fixes
    less :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<prec>\<close> 50)
  assumes
    transp [intro]: "transp (\<prec>)" and
    asymp [intro]: "asymp (\<prec>)"
begin

abbreviation less_eq where "less_eq \<equiv> (\<prec>)\<^sup>=\<^sup>="

named_notation less_eq: less_eq

sublocale order "(\<preceq>)" "(\<prec>)"
  by (rule order_reflclp_if_transp_and_asymp[OF transp asymp])

end

text \<open>The pullback of a strict order is a strict order.\<close>

locale strict_order_pullback =
  relation_pullback where R\<^sub>r = less +
  base: strict_order where less = R
  for less :: "'b \<Rightarrow> 'b \<Rightarrow> bool" (infix \<open>\<prec>\<close> 50)
begin

sublocale strict_order "(\<prec>)"
proof unfold_locales

  show "transp (\<prec>)"
    using base.transp
    unfolding R\<^sub>r_iff transp_on_def
    by blast
next

  show "asymp (\<prec>)"
    using base.asymp
    unfolding R\<^sub>r_iff asymp_on_def
    by blast
qed

end

locale strict_order_restriction =
  strict_order +
  relation_restriction where R = "(\<prec>)" and R\<^sub>r = less\<^sub>r
  for less\<^sub>r (infix \<open>\<prec>\<^sub>r\<close> 50)
begin

lemmas less\<^sub>r_iff = restriction.R\<^sub>r_iff

sublocale restriction: strict_order_pullback where R = "(\<prec>)" and less = "(\<prec>\<^sub>r)"
  by unfold_locales

abbreviation "less_eq\<^sub>r \<equiv> restriction.less_eq"
named_notation less_eq_r: less_eq\<^sub>r

lemma less_eq\<^sub>r_iff [simp]:
  "e\<^sub>G \<preceq>\<^sub>r e\<^sub>G' \<longleftrightarrow> lift e\<^sub>G \<preceq> lift e\<^sub>G'"
  unfolding less\<^sub>r_iff
  using restriction.inj
  by (auto simp: injD)

end


subsection \<open>Wellfounded Strict Orders\<close>

locale restricted_wellfounded_strict_order = strict_order +
  fixes restriction
  assumes wfp [intro]: "wfp_on restriction (\<prec>)"

locale wellfounded_strict_order =
  restricted_wellfounded_strict_order where restriction = UNIV

text \<open>The pullback of an order that is well-founded on the image of a set is well-founded on the
  set.\<close>

locale restricted_wellfounded_strict_order_pullback =
  strict_order_pullback +
  base: restricted_wellfounded_strict_order where less = R and restriction = "lift ` restriction"
  for restriction
begin

sublocale restricted_wellfounded_strict_order "(\<prec>)" restriction
proof unfold_locales

  show "wfp_on restriction (\<prec>)"
    using wfp_on_if_convertible_to_wfp_on[OF base.wfp]
    unfolding R\<^sub>r_iff
    by simp
qed

end

locale wellfounded_strict_order_pullback =
  restricted_wellfounded_strict_order_pullback where restriction = UNIV
begin

sublocale wellfounded_strict_order "(\<prec>)"
  by unfold_locales

end

locale wellfounded_strict_order_restriction =
  strict_order_restriction +
  restricted_wellfounded_strict_order where restriction = "range lift" and less = "(\<prec>)"
begin

sublocale restriction: wellfounded_strict_order_pullback where R = "(\<prec>)" and less = "(\<prec>\<^sub>r)"
  by unfold_locales

end


subsection \<open>Total Strict Orders\<close>

locale restricted_total_strict_order = strict_order +
  fixes restriction
  assumes totalp [intro]: "totalp_on restriction (\<prec>)"
begin

lemma restricted_not_le:
  assumes "a \<in> restriction" "b \<in> restriction" "\<not> b \<prec> a"
  shows "a \<preceq> b"
  using assms
  by (metis less_le local.order_refl totalp totalp_on_def)

end

locale total_strict_order =
  restricted_total_strict_order where restriction = UNIV
begin

sublocale linorder "(\<preceq>)" "(\<prec>)"
  using totalpD
  by unfold_locales fastforce

end

text \<open>The pullback of an order that is total on the image of a set is total on the set if the lift
  is injective.\<close>

locale restricted_total_strict_order_pullback =
  strict_order_pullback +
  base: restricted_total_strict_order where less = R and restriction = "lift ` restriction" +
  injection where f = lift
  for restriction
begin

sublocale restricted_total_strict_order "(\<prec>)" restriction
proof unfold_locales

  show "totalp_on restriction (\<prec>)"
    using base.totalp inj
    unfolding R\<^sub>r_iff totalp_on_def inj_def
    by blast
qed

end

locale total_strict_order_pullback =
  restricted_total_strict_order_pullback where restriction = UNIV
begin

sublocale total_strict_order "(\<prec>)"
  by unfold_locales

end

locale total_strict_order_restriction =
  strict_order_restriction +
  restricted_total_strict_order where restriction = "range lift" and less = "(\<prec>)"
begin

sublocale restriction: total_strict_order_pullback where R = "(\<prec>)" and less = "(\<prec>\<^sub>r)"
  by unfold_locales

end

text \<open>A well-founded total order, i.e.\ a well-order.\<close>

locale wellfounded_total_strict_order =
  wellfounded_strict_order +
  total_strict_order

text \<open>The order @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} on the natural numbers is a well-founded total
  strict order.\<close>

global_interpretation nat_less: wellfounded_total_strict_order "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"
proof unfold_locales

  show "wfp ((<) :: nat \<Rightarrow> nat \<Rightarrow> bool)"
    using wf_less
    unfolding wfp_def .
qed (auto simp: transp_on_def totalp_on_def)

text \<open>Its converse is a strict order as well.\<close>

global_interpretation nat_greater: strict_order "(>) :: nat \<Rightarrow> nat \<Rightarrow> bool"
  by unfold_locales (auto simp: transp_on_def)

end
