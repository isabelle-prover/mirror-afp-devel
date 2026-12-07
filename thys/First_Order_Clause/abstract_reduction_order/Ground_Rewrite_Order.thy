theory Ground_Rewrite_Order
  imports
    Abstract_Critical_Pairs.Context_Rewriting
    Reduction_Order
    Abstract_Rewriting_Extra
begin


section \<open>Rewriting with decreasing rules\<close>

text \<open>A ground term rewrite system with a simplification order on its terms. Rewriting with rules
  that are decreasing in the order takes only decreasing steps, so it terminates, and rules whose
  left-hand sides are greater than two terms do not change whether the two terms are joinable.\<close>

locale ground_rewrite_order =
  context_rewriting +
  total_simplification_order
begin

interpretation term_order_notation .

lemma rhs_less_lhs_if_mem_rewrite_in_context:
  assumes
    decreasing: "\<And>t t'. (t, t') \<in> R \<Longrightarrow> t' \<prec>\<^sub>t t" and
    step: "(t\<^sub>1, t\<^sub>2) \<in> rewrite_in_context R"
  shows "t\<^sub>2 \<prec>\<^sub>t t\<^sub>1"
  using step decreasing less_context_compatible
  by (rule rhs_lt_lhs_if_rule_in_rewrite_in_context)

lemma less_eq_if_mem_rtrancl_rewrite_in_context:
  assumes
    decreasing: "\<And>t t'. (t, t') \<in> R \<Longrightarrow> t' \<prec>\<^sub>t t" and
    steps: "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context R)\<^sup>*"
  shows "t\<^sub>2 \<preceq>\<^sub>t t\<^sub>1"
proof (rule less_eq_if_mem_rtrancl_decreasing[OF _ steps])

  show "\<And>t t'. (t, t') \<in> rewrite_in_context R \<Longrightarrow> t' \<prec>\<^sub>t t"
    using decreasing
    by (rule rhs_less_lhs_if_mem_rewrite_in_context)
qed

lemma SN_rewrite_in_context:
  assumes decreasing: "\<And>t t'. (t, t') \<in> R \<Longrightarrow> t' \<prec>\<^sub>t t"
  shows "SN (rewrite_in_context R)"
proof -

  have "wf ((rewrite_in_context R)\<inverse>)"
    using wfp less_context_compatible decreasing
    by (rule wf_converse_rewrite_in_context)

  then show ?thesis
    unfolding SN_iff_wf .
qed

text \<open>A rewrite step with rules whose left-hand sides are greater than a term starts at a term that
  is greater than that term.\<close>

lemma less_lhs_if_mem_rewrite_in_context:
  assumes
    greater: "\<And>t' t''. (t', t'') \<in> R \<Longrightarrow> t \<prec>\<^sub>t t'" and
    step: "(t\<^sub>1, t\<^sub>2) \<in> rewrite_in_context R"
  shows "t \<prec>\<^sub>t t\<^sub>1"
proof -

  obtain c t' t'' where rule: "(t', t'') \<in> R" and t\<^sub>1: "t\<^sub>1 = c\<langle>t'\<rangle>"
    using step
    unfolding rewrite_in_context_def
    by blast

  have "t \<prec>\<^sub>t t'"
    using rule
    by (rule greater)

  then show ?thesis
    using less_eq_subterm_property[of t' c]
    unfolding t\<^sub>1
    by order
qed

text \<open>A rewrite step at the left-hand side of a single rule applies the rule at the root.\<close>

lemma rhs_eq_if_mem_rewrite_in_context_singleton:
  assumes "(t, t') \<in> rewrite_in_context {(t, t'')}"
  shows "t' = t''"
proof -

  have "\<exists>c. t = c\<langle>t\<rangle> \<and> t' = c\<langle>t''\<rangle>"
    using assms
    by (simp add: rewrite_in_context_def)

  then show ?thesis
  proof (elim exE conjE)
    fix c
    assume t: "t = c\<langle>t\<rangle>" and t': "t' = c\<langle>t''\<rangle>"

    have "c = \<box>"
    proof (rule ccontr)
      assume "c \<noteq> \<box>"

      then have "t \<prec>\<^sub>t c\<langle>t\<rangle>"
        by (rule subterm_property)

      then show False
        unfolding t[symmetric]
        by order
    qed

    then show "t' = t''"
      unfolding t'
      by simp
  qed
qed

lemma mem_join_rewrite_in_context_union_iff_lhs:
  assumes
    decreasing: "\<And>t t'. (t, t') \<in> R \<Longrightarrow> t' \<prec>\<^sub>t t" and
    greater: "\<And>t t'. (t, t') \<in> R' \<Longrightarrow> t\<^sub>1 \<prec>\<^sub>t t \<and> t\<^sub>2 \<prec>\<^sub>t t"
  shows
    "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (R \<union> R'))\<^sup>\<down> \<longleftrightarrow> (t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context R)\<^sup>\<down>"
  unfolding rewrite_in_context_union
proof (rule mem_join_union_iff_mem_join_lhs_if_decreasing)

  show "\<And>t t'. (t, t') \<in> rewrite_in_context R \<Longrightarrow> t' \<prec>\<^sub>t t"
    using decreasing
    by (rule rhs_less_lhs_if_mem_rewrite_in_context)
next

  show "\<And>t t'. (t, t') \<in> rewrite_in_context R' \<Longrightarrow> t\<^sub>1 \<prec>\<^sub>t t \<and> t\<^sub>2 \<prec>\<^sub>t t"
    using greater less_lhs_if_mem_rewrite_in_context
    by meson
qed

lemma mem_join_rewrite_in_context_union_iff_rhs:
  assumes
    "\<And>t t'. (t, t') \<in> R \<Longrightarrow> t' \<prec>\<^sub>t t"
    "\<And>t t'. (t, t') \<in> R' \<Longrightarrow> t\<^sub>1 \<prec>\<^sub>t t \<and> t\<^sub>2 \<prec>\<^sub>t t"
  shows
    "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (R' \<union> R))\<^sup>\<down> \<longleftrightarrow> (t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context R)\<^sup>\<down>"
  using mem_join_rewrite_in_context_union_iff_lhs[of R R' t\<^sub>1 t\<^sub>2] assms
  by (simp add: sup_commute)

end

end
