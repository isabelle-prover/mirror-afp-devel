theory Abstract_Rewriting_Extra
  imports
    Transitive_Closure_Extra
    Restricted_Order
    "Abstract-Rewriting.Abstract_Rewriting"
begin


section \<open>Joinability\<close>

text \<open>Rules whose left-hand sides are not reachable from two elements do not change whether the
  two elements are joinable.\<close>

lemma mem_join_union_iff_mem_join_lhs:
  assumes
    "\<And>z. (x, z) \<in> A\<^sup>* \<Longrightarrow> z \<notin> Domain B"
    "\<And>z. (y, z) \<in> A\<^sup>* \<Longrightarrow> z \<notin> Domain B"
  shows "(x, y) \<in> (A \<union> B)\<^sup>\<down> \<longleftrightarrow> (x, y) \<in> A\<^sup>\<down>"
proof (rule iffI)
  assume "(x, y) \<in> (A \<union> B)\<^sup>\<down>"

  then obtain z where x_z: "(x, z) \<in> (A \<union> B)\<^sup>*" and y_z: "(y, z) \<in> (A \<union> B)\<^sup>*"
    by auto

  show "(x, y) \<in> A\<^sup>\<down>"
  proof (rule joinI)

    show "(x, z) \<in> A\<^sup>*"
      using assms(1) x_z mem_rtrancl_union_iff_mem_rtrancl_lhs[of x A B z]
      by simp
  next

    show "(y, z) \<in> A\<^sup>*"
      using assms(2) y_z mem_rtrancl_union_iff_mem_rtrancl_lhs[of y A B z]
      by simp
  qed
next
  assume "(x, y) \<in> A\<^sup>\<down>"

  then show "(x, y) \<in> (A \<union> B)\<^sup>\<down>"
    by (metis UnCI join_mono subset_Un_eq sup.left_idem)
qed

lemma mem_join_union_iff_mem_join_rhs:
  assumes
    "\<And>z. (x, z) \<in> B\<^sup>* \<Longrightarrow> z \<notin> Domain A"
    "\<And>z. (y, z) \<in> B\<^sup>* \<Longrightarrow> z \<notin> Domain A"
  shows "(x, y) \<in> (A \<union> B)\<^sup>\<down> \<longleftrightarrow> (x, y) \<in> B\<^sup>\<down>"
  using mem_join_union_iff_mem_join_lhs assms
  by (metis sup_commute)

lemma refl_join: "refl (r\<^sup>\<down>)"
  by (simp add: joinI_right reflI)

text \<open>For a terminating and locally confluent relation, joinability is the conversion, so it is
  transitive.\<close>

lemma trans_join:
  assumes strongly_normalizing: "SN r" and locally_confluent: "WCR r"
  shows "trans (r\<^sup>\<down>)"
proof -

  have "CR r"
    using locally_confluent strongly_normalizing Newman
    by metis

  then have "r\<^sup>\<leftrightarrow>\<^sup>* = r\<^sup>\<down>"
    using CR_imp_conversionIff_join
    by metis

  then show ?thesis
    using conversion_trans
    by metis
qed

text \<open>If two elements rewrite to a common element and one of them is greater than the other, the
  greater one takes a step towards the common element, unless the smaller one is the common
  element.\<close>

lemma ex_step_if_joinable:
  assumes "asymp R" "(x, z) \<in> r\<^sup>*" "(y, z) \<in> r\<^sup>*"
  shows
    "R\<^sup>=\<^sup>= z y \<Longrightarrow> R y x \<Longrightarrow> \<exists>w. (x, w) \<in> r \<and> (w, z) \<in> r\<^sup>*"
    "R\<^sup>=\<^sup>= z x \<Longrightarrow> R x y \<Longrightarrow> \<exists>w. (y, w) \<in> r \<and> (w, z) \<in> r\<^sup>*"
  using assms
  by (metis asympD converse_rtranclE reflclp_iff)+


subsection \<open>Joinability with ordered rules\<close>

context strict_order
begin

text \<open>Rewriting with decreasing rules only reaches smaller elements.\<close>

lemma less_eq_if_mem_rtrancl_decreasing:
  assumes decreasing: "\<And>z z'. (z, z') \<in> A \<Longrightarrow> z' \<prec> z" and "(x, y) \<in> A\<^sup>*"
  shows "y \<preceq> x"
  using assms(2)
proof (induction rule: rtrancl_induct)
  case base

  show ?case
    by order
next
  case (step y z)

  then show ?case
    using decreasing
    by (metis reflclp_iff transpD transp)
qed

text \<open>Rewriting with decreasing rules does not reach rules whose left-hand sides are greater than
  the two elements, so these rules do not change whether the two elements are joinable.\<close>

lemma mem_join_union_iff_mem_join_lhs_if_decreasing:
  assumes
    decreasing: "\<And>z z'. (z, z') \<in> A \<Longrightarrow> z' \<prec> z" and
    greater: "\<And>z z'. (z, z') \<in> B \<Longrightarrow> x \<prec> z \<and> y \<prec> z"
  shows "(x, y) \<in> (A \<union> B)\<^sup>\<down> \<longleftrightarrow> (x, y) \<in> A\<^sup>\<down>"
proof (rule mem_join_union_iff_mem_join_lhs)

  show "z \<notin> Domain B" if "(x, z) \<in> A\<^sup>*" for z
  proof
    assume "z \<in> Domain B"

    then have "x \<prec> z"
      using greater
      by blast

    moreover have "z \<preceq> x"
      using decreasing that
      by (rule less_eq_if_mem_rtrancl_decreasing)

    ultimately show False
      by order
  qed

  show "z \<notin> Domain B" if "(y, z) \<in> A\<^sup>*" for z
  proof
    assume "z \<in> Domain B"

    then have "y \<prec> z"
      using greater
      by blast

    moreover have "z \<preceq> y"
      using decreasing that
      by (rule less_eq_if_mem_rtrancl_decreasing)

    ultimately show False
      by order
  qed
qed

lemma mem_join_union_iff_mem_join_rhs_if_decreasing:
  assumes
    "\<And>z z'. (z, z') \<in> B \<Longrightarrow> z' \<prec> z"
    "\<And>z z'. (z, z') \<in> A \<Longrightarrow> x \<prec> z \<and> y \<prec> z"
  shows "(x, y) \<in> (A \<union> B)\<^sup>\<down> \<longleftrightarrow> (x, y) \<in> B\<^sup>\<down>"
  using mem_join_union_iff_mem_join_lhs_if_decreasing[of B A x y] assms
  by (simp add: sup_commute)

end

end
