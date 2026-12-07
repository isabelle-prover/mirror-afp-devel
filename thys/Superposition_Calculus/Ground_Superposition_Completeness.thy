theory Ground_Superposition_Completeness
  imports
    Ground_Superposition
    Abstract_Critical_Pairs.HOL_Extra
    Abstract_Reduction_Order.Ground_Rewrite_Order
    First_Order_Clause.Standard_Redundancy_Extra
begin


subsection \<open>Model Construction\<close>

context ground_superposition_calculus
begin

sublocale ground_rewrite_order
  by unfold_locales

text \<open>The candidate model of Bachmair and Ganzinger. A clause produces the rule of its strictly
  maximal positive literal if no literal is selected in it, it is false in the rules produced by the
  smaller clauses, its other literals stay false after adding the rule, and the left-hand side of
  the rule is irreducible.\<close>

function epsilon :: "'t clause set \<Rightarrow> 't clause \<Rightarrow> 't rel" where
  "epsilon N C = {(t, t') | t t' C'.
    C \<in> N \<and>
    C = add_mset (t \<approx> t') C' \<and>
    select C = {#} \<and>
    is_strictly_maximal (t \<approx> t') C \<and>
    t' \<prec>\<^sub>t t \<and>
    (let R\<^sub>C = (\<Union>D \<in> {D \<in> N. D \<prec>\<^sub>c C}. epsilon {E \<in> N. E \<preceq>\<^sub>c D} D) in
    \<not> upair ` (rewrite_in_context R\<^sub>C)\<^sup>\<down> \<TTurnstile> C \<and>
    \<not> upair ` (rewrite_in_context (insert (t, t') R\<^sub>C))\<^sup>\<down> \<TTurnstile> C' \<and>
    t \<in> NF (rewrite_in_context R\<^sub>C))}"
  by auto

termination epsilon
proof (relation "{((_, C), (_, C')). C \<prec>\<^sub>c C'}")

  have "wfp (\<lambda>(_, C) (_, C'). C \<prec>\<^sub>c C')"
    by (rule wfp_if_convertible_to_wfp[OF wfp_less, of _ snd]) auto

  then show "wf {((_, C), (_, C')). C \<prec>\<^sub>c C'}"
    by (simp add: wfp_def)
qed simp

declare epsilon.simps [simp del]

lemma epsilon_filter_le_conv: "epsilon {D \<in> N. D \<preceq>\<^sub>c C} C = epsilon N C"
proof -

  have "{E \<in> {D \<in> N. D \<preceq>\<^sub>c C}. E \<preceq>\<^sub>c D} = {E \<in> N. E \<preceq>\<^sub>c D}" if "D \<prec>\<^sub>c C" for D
    using that clause.order.le_less_trans
    by auto

  then have
    "(\<Union>D \<in> {D \<in> {D \<in> N. D \<preceq>\<^sub>c C}. D \<prec>\<^sub>c C}. epsilon {E \<in> {D \<in> N. D \<preceq>\<^sub>c C}. E \<preceq>\<^sub>c D} D) =
      (\<Union>D \<in> {D \<in> N. D \<prec>\<^sub>c C}. epsilon {E \<in> N. E \<preceq>\<^sub>c D} D)"
    by auto

  then show ?thesis
    unfolding epsilon.simps[of _ C]
    by simp
qed

lemma epsilon_eq_empty_or_singleton: "epsilon N C = {} \<or> (\<exists>t t'. epsilon N C = {(t, t')})"
proof -

  have "\<exists>\<^sub>\<le>\<^sub>1 (t, t'). \<exists>C'. C = add_mset (t \<approx> t') C' \<and> is_strictly_maximal (t \<approx> t') C \<and> t' \<prec>\<^sub>t t"
    by (rule Uniq_prodI)
      (metis (mono_tags, lifting) Upair_inject add_mset_remove_trivial insert_noteq_member
        is_strictly_maximal_def literal.order.nle_le literal.simps(1)
        term.order.dual_order.strict_implies_not_eq term.order.dual_order.strict_trans)

  then have Uniq_epsilon: "\<exists>\<^sub>\<le>\<^sub>1 (t, t'). \<exists>C'.
    C \<in> N \<and>
    C = add_mset (t \<approx> t') C' \<and>
    select C = {#} \<and>
    is_strictly_maximal (t \<approx> t') C \<and>
    t' \<prec>\<^sub>t t \<and>
    (let R\<^sub>C = \<Union>D \<in> {D \<in> N. D \<prec>\<^sub>c C}. epsilon {E \<in> N. E \<preceq>\<^sub>c D} D in
      \<not> upair ` (rewrite_in_context R\<^sub>C)\<^sup>\<down> \<TTurnstile> C \<and>
      \<not> upair ` (rewrite_in_context (insert (t, t') R\<^sub>C))\<^sup>\<down> \<TTurnstile> C' \<and>
      t \<in> NF (rewrite_in_context R\<^sub>C))"
    using Uniq_antimono'
    by (smt (verit) Uniq_def Uniq_prodI case_prod_conv)

  show ?thesis
    unfolding epsilon.simps[of N C]
    using Collect_eq_if_Uniq_prod[OF Uniq_epsilon]
    by (smt (verit, best) Collect_cong Collect_empty_eq Uniq_def Uniq_epsilon case_prod_conv
        insertCI mem_Collect_eq)
qed

text \<open>The rules produced by the clauses smaller than a clause.\<close>

definition rewrite_sys where
  "rewrite_sys N C \<equiv> (\<Union>D \<in> {D \<in> N. D \<prec>\<^sub>c C}. epsilon {E \<in> N. E \<preceq>\<^sub>c D} D)"

lemma rewrite_sys_eq: "rewrite_sys N C = (\<Union>D \<in> {D \<in> N. D \<prec>\<^sub>c C}. epsilon N D)"
  unfolding rewrite_sys_def epsilon_filter_le_conv
  by (rule refl)

lemma mem_epsilonE:
  assumes rule_in: "rule \<in> epsilon N C"
  obtains t t' C' where
    "C \<in> N"
    "rule = (t, t')"
    "C = add_mset (t \<approx> t') C'"
    "select C = {#}"
    "is_strictly_maximal (t \<approx> t') C"
    "t' \<prec>\<^sub>t t"
    "\<not> upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile> C"
    "\<not> upair ` (rewrite_in_context (insert (t, t') (rewrite_sys N C)))\<^sup>\<down> \<TTurnstile> C'"
    "t \<in> NF (rewrite_in_context (rewrite_sys N C))"
  using rule_in
  unfolding epsilon.simps[of N C] mem_Collect_eq Let_def rewrite_sys_def
  by (metis (no_types, lifting))

lemma epsilon_eq_singleton_if_mem:
  assumes "(t, t') \<in> epsilon N C"
  shows "epsilon N C = {(t, t')}"
  using assms epsilon_eq_empty_or_singleton
  by (metis empty_iff singletonD)

lemma rhs_lt_lhs_if_mem_epsilon:
  assumes "(t, t') \<in> epsilon N C"
  shows "t' \<prec>\<^sub>t t"
  using assms
  by (auto elim: mem_epsilonE)

lemma rhs_lt_lhs_if_mem_Union_epsilon:
  assumes "(t, t') \<in> (\<Union>D \<in> M. epsilon N D)"
  shows "t' \<prec>\<^sub>t t"
  using assms rhs_lt_lhs_if_mem_epsilon
  by blast

lemma rhs_lt_lhs_if_mem_rewrite_sys:
  assumes "(t, t') \<in> rewrite_sys N C"
  shows "t' \<prec>\<^sub>t t"
  using assms
  unfolding rewrite_sys_eq
  by (rule rhs_lt_lhs_if_mem_Union_epsilon)

lemma mem_rewrite_sys_if_less_cls:
  assumes "D \<in> N" "D \<prec>\<^sub>c C" "(t, t') \<in> epsilon N D"
  shows "(t, t') \<in> rewrite_sys N C"
  using assms
  unfolding rewrite_sys_eq
  by blast

lemma less_trm_iff_less_cls_if_lhs_epsilon:
  assumes epsilon_C: "epsilon N C = {(t\<^sub>C, t\<^sub>C')}" and epsilon_D: "epsilon N D = {(t\<^sub>D, t\<^sub>D')}"
  shows "t\<^sub>D \<prec>\<^sub>t t\<^sub>C \<longleftrightarrow> D \<prec>\<^sub>c C"
proof -

  have "(t\<^sub>C, t\<^sub>C') \<in> epsilon N C"
    using epsilon_C
    by simp

  then obtain C' where
    C: "C = add_mset (t\<^sub>C \<approx> t\<^sub>C') C'" and
    "is_strictly_maximal (t\<^sub>C \<approx> t\<^sub>C') C"
    "t\<^sub>C' \<prec>\<^sub>t t\<^sub>C" and
    t\<^sub>C_irreducible: "t\<^sub>C \<in> NF (rewrite_in_context (rewrite_sys N C))"
    by (auto elim!: mem_epsilonE)

  then have C'_less: "\<forall>L \<in># C'. L \<prec>\<^sub>l t\<^sub>C \<approx> t\<^sub>C'"
    unfolding is_strictly_maximal_def
    by auto

  have rule_D: "(t\<^sub>D, t\<^sub>D') \<in> epsilon N D"
    using epsilon_D
    by simp

  then obtain D' where
    "D \<in> N" and
    D: "D = add_mset (t\<^sub>D \<approx> t\<^sub>D') D'" and
    "is_strictly_maximal (t\<^sub>D \<approx> t\<^sub>D') D"
    "t\<^sub>D' \<prec>\<^sub>t t\<^sub>D"
    by (auto elim!: mem_epsilonE)

  then have D'_less: "\<forall>L \<in># D'. L \<prec>\<^sub>l t\<^sub>D \<approx> t\<^sub>D'"
    unfolding is_strictly_maximal_def
    by auto

  show ?thesis
  proof (rule iffI)
    assume "t\<^sub>D \<prec>\<^sub>t t\<^sub>C"

    moreover then have "t\<^sub>D' \<prec>\<^sub>t t\<^sub>C"
      using \<open>t\<^sub>D' \<prec>\<^sub>t t\<^sub>D\<close>
      by order

    ultimately have "t\<^sub>D \<approx> t\<^sub>D' \<prec>\<^sub>l t\<^sub>C \<approx> t\<^sub>C'"
      using literal.order.multiset_extension_if_all_less[of t\<^sub>C "t\<^sub>C \<approx> t\<^sub>C'" "t\<^sub>D \<approx> t\<^sub>D'"]
      by simp

    moreover then have "\<forall>L \<in># D'. L \<prec>\<^sub>l t\<^sub>C \<approx> t\<^sub>C'"
      using D'_less
      by fastforce

    ultimately show "D \<prec>\<^sub>c C"
      using clause.order.multiset_extension_if_all_less[of "t\<^sub>C \<approx> t\<^sub>C'" C D]
      by (simp add: D C)
  next
    assume "D \<prec>\<^sub>c C"

    with \<open>D \<in> N\<close> have "(t\<^sub>D, t\<^sub>D') \<in> rewrite_sys N C"
      using rule_D
      by (rule mem_rewrite_sys_if_less_cls)

    then have "(t\<^sub>D, t\<^sub>D') \<in> rewrite_in_context (rewrite_sys N C)"
      by blast

    then have "t\<^sub>C \<noteq> t\<^sub>D"
      using t\<^sub>C_irreducible
      by auto

    moreover have "\<not> t\<^sub>C \<prec>\<^sub>t t\<^sub>D"
    proof (rule notI)
      assume "t\<^sub>C \<prec>\<^sub>t t\<^sub>D"

      moreover then have "t\<^sub>C' \<prec>\<^sub>t t\<^sub>D"
        using \<open>t\<^sub>C' \<prec>\<^sub>t t\<^sub>C\<close>
        by order

      ultimately have "t\<^sub>C \<approx> t\<^sub>C' \<prec>\<^sub>l t\<^sub>D \<approx> t\<^sub>D'"
        using literal.order.multiset_extension_if_all_less[of t\<^sub>D "t\<^sub>D \<approx> t\<^sub>D'" "t\<^sub>C \<approx> t\<^sub>C'"]
        by simp

      moreover then have "\<forall>L \<in># C'. L \<prec>\<^sub>l t\<^sub>D \<approx> t\<^sub>D'"
        using C'_less
        by fastforce

      ultimately have "C \<prec>\<^sub>c D"
        using clause.order.multiset_extension_if_all_less[of "t\<^sub>D \<approx> t\<^sub>D'" D C]
        by (simp add: D C)

      then show False
        using \<open>D \<prec>\<^sub>c C\<close>
        by order
    qed

    ultimately show "t\<^sub>D \<prec>\<^sub>t t\<^sub>C"
      by order
  qed
qed

text \<open>The produced rules have no critical pairs: two rules whose left-hand sides overlap are
  produced by the same clause, since a clause produces no rule whose left-hand side is reducible by
  the rules of the smaller clauses.\<close>

lemma WCR_Union_epsilon: "WCR (rewrite_in_context (\<Union>D \<in> M. epsilon N D))"
  unfolding ground_critical_pair_theorem
proof (rule subsetI)
  fix pair
  assume "pair \<in> ground_critical_pairs (\<Union>D \<in> M. epsilon N D)"

  then obtain c t t\<^sub>1 t\<^sub>2 C\<^sub>1 C\<^sub>2 where
    pair: "pair = (c\<langle>t\<^sub>2\<rangle>, t\<^sub>1)" and
    rule\<^sub>1: "(c\<langle>t\<rangle>, t\<^sub>1) \<in> epsilon N C\<^sub>1" and
    rule\<^sub>2: "(t, t\<^sub>2) \<in> epsilon N C\<^sub>2"
    unfolding ground_critical_pairs_def
    by blast

  have epsilon_C\<^sub>1: "epsilon N C\<^sub>1 = {(c\<langle>t\<rangle>, t\<^sub>1)}"
    using rule\<^sub>1
    by (rule epsilon_eq_singleton_if_mem)

  have epsilon_C\<^sub>2: "epsilon N C\<^sub>2 = {(t, t\<^sub>2)}"
    using rule\<^sub>2
    by (rule epsilon_eq_singleton_if_mem)

  show "pair \<in> (rewrite_in_context (\<Union>D \<in> M. epsilon N D))\<^sup>\<down>"
  proof (cases "c = \<box>")
    case True

    then have "\<not> c\<langle>t\<rangle> \<prec>\<^sub>t t" and "\<not> t \<prec>\<^sub>t c\<langle>t\<rangle>"
      by simp_all

    then have "\<not> C\<^sub>1 \<prec>\<^sub>c C\<^sub>2" and "\<not> C\<^sub>2 \<prec>\<^sub>c C\<^sub>1"
      using
        less_trm_iff_less_cls_if_lhs_epsilon[OF epsilon_C\<^sub>2 epsilon_C\<^sub>1]
        less_trm_iff_less_cls_if_lhs_epsilon[OF epsilon_C\<^sub>1 epsilon_C\<^sub>2]
      by simp_all

    then have "C\<^sub>1 = C\<^sub>2"
      by order

    then have "t\<^sub>1 = t\<^sub>2"
      using epsilon_C\<^sub>1 epsilon_C\<^sub>2 True
      by simp

    then show ?thesis
      unfolding pair True
      by auto
  next
    case False

    then have "t \<prec>\<^sub>t c\<langle>t\<rangle>"
      by (rule term.order.subterm_property)

    then have "C\<^sub>2 \<prec>\<^sub>c C\<^sub>1"
      using less_trm_iff_less_cls_if_lhs_epsilon[OF epsilon_C\<^sub>1 epsilon_C\<^sub>2]
      by simp

    moreover have "C\<^sub>2 \<in> N"
      using rule\<^sub>2
      by (auto elim: mem_epsilonE)

    ultimately have "(t, t\<^sub>2) \<in> rewrite_sys N C\<^sub>1"
      using rule\<^sub>2 mem_rewrite_sys_if_less_cls
      by blast

    then have "(c\<langle>t\<rangle>, c\<langle>t\<^sub>2\<rangle>) \<in> rewrite_in_context (rewrite_sys N C\<^sub>1)"
      by blast

    moreover have "c\<langle>t\<rangle> \<in> NF (rewrite_in_context (rewrite_sys N C\<^sub>1))"
      using rule\<^sub>1
      by (auto elim: mem_epsilonE)

    ultimately show ?thesis
      by auto
  qed
qed

text \<open>The candidate models are congruences, so they are models of all clauses entailed by their
  true clauses.\<close>

lemma true_clss_if_G_entails:
  assumes
    "G_entails N\<^sub>1 N\<^sub>2"
    "upair ` (rewrite_in_context (\<Union>D \<in> M. epsilon N D))\<^sup>\<down> \<TTurnstile>s N\<^sub>1"
  shows "upair ` (rewrite_in_context (\<Union>D \<in> M. epsilon N D))\<^sup>\<down> \<TTurnstile>s N\<^sub>2"
proof -

  have "SN (rewrite_in_context (\<Union>D \<in> M. epsilon N D))"
    using rhs_lt_lhs_if_mem_Union_epsilon
    by (rule SN_rewrite_in_context)

  then have "trans ((rewrite_in_context (\<Union>D \<in> M. epsilon N D))\<^sup>\<down>)"
    using WCR_Union_epsilon
    by (rule trans_join)

  then show ?thesis
    using
      assms refl_join sym_join
      compatible_with_context_join[OF compatible_with_context_rewrite_in_context]
    unfolding G_entails_def
    by blast
qed

lemma
  assumes
    "D \<preceq>\<^sub>c C" and
    epsilon_C: "epsilon N C = {(t\<^sub>C, t\<^sub>C')}" and
    L_in: "L \<in># D" and
    L: "mset_uprod (atm_of L) = {#t\<^sub>1, t\<^sub>2#}"
  shows
    less_eq_trm_if_pos: "is_pos L \<Longrightarrow> t\<^sub>1 \<preceq>\<^sub>t t\<^sub>C" and
    less_trm_if_neg: "is_neg L \<Longrightarrow> t\<^sub>1 \<prec>\<^sub>t t\<^sub>C"
proof -

  have "(t\<^sub>C, t\<^sub>C') \<in> epsilon N C"
    using epsilon_C
    by simp

  then obtain C' where
    C: "C = add_mset (t\<^sub>C \<approx> t\<^sub>C') C'" and
    C_max: "is_strictly_maximal (t\<^sub>C \<approx> t\<^sub>C') C" and
    "t\<^sub>C' \<prec>\<^sub>t t\<^sub>C"
    by (auto elim: mem_epsilonE)

  have "t\<^sub>C \<approx> t\<^sub>C' \<prec>\<^sub>l L" if "is_pos L" and "\<not> t\<^sub>1 \<preceq>\<^sub>t t\<^sub>C"
  proof -

    have "t\<^sub>C \<prec>\<^sub>t t\<^sub>1"
      using that(2)
      by order

    then have "multp (\<prec>\<^sub>t) {#t\<^sub>C, t\<^sub>C'#} {#t\<^sub>1, t\<^sub>2#}"
      using \<open>t\<^sub>C' \<prec>\<^sub>t t\<^sub>C\<close>
      by (smt (verit, del_insts) add.right_neutral empty_iff insert_iff one_step_implies_multp
          set_mset_add_mset_insert set_mset_empty transpD term.order.transp
          union_mset_add_mset_right)

    then show ?thesis
      using that(1) L
      by (cases L) (simp_all add: less\<^sub>l_def)
  qed

  moreover have "t\<^sub>C \<approx> t\<^sub>C' \<prec>\<^sub>l L" if "is_neg L" and "\<not> t\<^sub>1 \<prec>\<^sub>t t\<^sub>C"
  proof -

    have "t\<^sub>C \<preceq>\<^sub>t t\<^sub>1"
      using that(2)
      by order

    have "multp (\<prec>\<^sub>t) {#t\<^sub>C, t\<^sub>C'#} {#t\<^sub>1, t\<^sub>2, t\<^sub>1, t\<^sub>2#}"
    proof (cases "t\<^sub>C \<prec>\<^sub>t t\<^sub>1")
      case True

      then show ?thesis
        using
          \<open>t\<^sub>C' \<prec>\<^sub>t t\<^sub>C\<close>
          multp_add_mset[OF term.order.asymp term.order.transp]
          multp_singleton_left[OF term.order.transp]
        by force
    next
      case False

      then have "t\<^sub>C = t\<^sub>1"
        using \<open>t\<^sub>C \<preceq>\<^sub>t t\<^sub>1\<close>
        by order

      then show ?thesis
        using \<open>t\<^sub>C' \<prec>\<^sub>t t\<^sub>C\<close>
        by auto
    qed

    then show ?thesis
      using that(1) L
      by (cases L) (simp_all add: less\<^sub>l_def)
  qed

  moreover have False if "t\<^sub>C \<approx> t\<^sub>C' \<prec>\<^sub>l L"
  proof -

    have "C \<prec>\<^sub>c D"
      unfolding less\<^sub>c_def
    proof (rule multp_if_maximal_of_lhs_is_less)

      show "t\<^sub>C \<approx> t\<^sub>C' \<in># C"
        by (simp add: C)
    next

      show "L \<in># D"
        by (rule L_in)
    next

      show "is_maximal (t\<^sub>C \<approx> t\<^sub>C') C"
        using C_max
        by (rule is_maximal_if_is_strictly_maximal)
    next

      show "t\<^sub>C \<approx> t\<^sub>C' \<prec>\<^sub>l L"
        by (rule that)
    qed simp_all

    then show False
      using \<open>D \<preceq>\<^sub>c C\<close>
      by order
  qed

  ultimately show "is_pos L \<Longrightarrow> t\<^sub>1 \<preceq>\<^sub>t t\<^sub>C" and "is_neg L \<Longrightarrow> t\<^sub>1 \<prec>\<^sub>t t\<^sub>C"
    by argo+
qed

lemma split_Union_epsilon:
  assumes "C \<in> N"
  shows
    "(\<Union>D \<in> N. epsilon N D) = rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> {D \<in> N. C \<prec>\<^sub>c D}. epsilon N D)"
  using assms clause.order.less_linear
  unfolding rewrite_sys_eq
  by blast

lemma split_rewrite_sys:
  assumes "C \<in> N" "C \<prec>\<^sub>c D"
  shows
    "rewrite_sys N D =
      rewrite_sys N C \<union> epsilon N C \<union> (\<Union>C' \<in> {C' \<in> N. C \<prec>\<^sub>c C' \<and> C' \<prec>\<^sub>c D}. epsilon N C')"
  using assms clause.order.less_linear clause.order.less_trans
  unfolding rewrite_sys_eq
  by blast

lemma true_cls_if_productive_epsilon:
  assumes "epsilon N C = {(t, t')}"
  shows "upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down> \<TTurnstile> C"
proof -

  have rule: "(t, t') \<in> epsilon N C"
    using assms
    by simp

  then obtain C' where C: "C = add_mset (t \<approx> t') C'"
    by (elim mem_epsilonE) auto

  have "t \<approx> t' \<in># C"
    unfolding C
    by simp

  moreover have "Upair t t' \<in> upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down>"
    unfolding uprod_mem_image_iff_prod_mem[OF sym_join]
    using rule mem_rewrite_in_context_if_mem_rewrite_rules
    by blast

  ultimately show ?thesis
    by (rule pos_literal_in_imp_true_cls)
qed

text \<open>A clause that is true in the rules produced up to it stays true when the rules of greater
  clauses are added: their left-hand sides are greater than the terms of its negative literals.\<close>

lemma lift_entailment_to_greater_clauses:
  assumes
    C_true: "upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down> \<TTurnstile> C" and
    greater: "\<And>D. D \<in> M \<Longrightarrow> C \<prec>\<^sub>c D"
  shows
    "upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down> \<TTurnstile> C"
proof -

  obtain L where
    L_in: "L \<in># C" and
    L_true: "upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down> \<TTurnstile>l L"
    using C_true
    unfolding true_cls_def
    by blast

  show ?thesis
  proof (cases L)
    case (Pos a)

    obtain t\<^sub>1 t\<^sub>2 where L: "L = t\<^sub>1 \<approx> t\<^sub>2"
      using Pos
      by (metis uprod_exhaust)

    have "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down>"
      using L_true
      unfolding L true_lit_uprod_iff_true_lit_prod[OF sym_join]
      by simp

    then have
      "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down>"
      using join_mono rewrite_in_context_mono
      by (metis subsetD sup_ge1)

    then have
      "Upair t\<^sub>1 t\<^sub>2 \<in>
        upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down>"
      unfolding uprod_mem_image_iff_prod_mem[OF sym_join] .

    then show ?thesis
      using L_in
      unfolding L
      by blast
  next
    case (Neg a)

    obtain t\<^sub>1 t\<^sub>2 where L: "L = t\<^sub>1 !\<approx> t\<^sub>2"
      using Neg
      by (metis uprod_exhaust)

    have "(t\<^sub>1, t\<^sub>2) \<notin> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down>"
      using L_true
      unfolding L true_lit_uprod_iff_true_lit_prod[OF sym_join]
      by simp

    moreover have
      "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down> \<longleftrightarrow>
        (t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C))\<^sup>\<down>"
    proof (rule mem_join_rewrite_in_context_union_iff_lhs)

      show "\<And>t t'. (t, t') \<in> rewrite_sys N C \<union> epsilon N C \<Longrightarrow> t' \<prec>\<^sub>t t"
        using rhs_lt_lhs_if_mem_rewrite_sys rhs_lt_lhs_if_mem_epsilon
        by blast
    next
      fix t t'
      assume "(t, t') \<in> (\<Union>D \<in> M. epsilon N D)"

      then obtain D where "D \<in> M" and rule: "(t, t') \<in> epsilon N D"
        by blast

      have "C \<preceq>\<^sub>c D"
        using greater[OF \<open>D \<in> M\<close>]
        by simp

      then show "t\<^sub>1 \<prec>\<^sub>t t \<and> t\<^sub>2 \<prec>\<^sub>t t"
        using less_trm_if_neg[OF _ epsilon_eq_singleton_if_mem[OF rule] L_in]
        by (simp add: L)
    qed

    ultimately have
      "(t\<^sub>1, t\<^sub>2) \<notin> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down>"
      by blast

    then have
      "Upair t\<^sub>1 t\<^sub>2 \<notin>
        upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down>"
      unfolding uprod_mem_image_iff_prod_mem[OF sym_join] .

    then show ?thesis
      using L_in
      unfolding L
      by blast
  qed
qed

text \<open>The other literals of a productive clause stay false when the rules of greater clauses are
  added: their terms are not greater than the left-hand side of the produced rule, which is smaller
  than the left-hand sides of the added rules.\<close>

lemma false_cls_if_productive_epsilon:
  assumes
    productive: "epsilon N C = {(t, t')}" and
    greater: "\<And>D. D \<in> M \<Longrightarrow> C \<prec>\<^sub>c D"
  shows
    "\<not> upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down> \<TTurnstile>
      C - {#t \<approx> t'#}"
proof -

  have rule: "(t, t') \<in> epsilon N C"
    using productive
    by simp

  then obtain C' where
    C: "C = add_mset (t \<approx> t') C'" and
    "t' \<prec>\<^sub>t t" and
    C'_false: "\<not> upair ` (rewrite_in_context (insert (t, t') (rewrite_sys N C)))\<^sup>\<down> \<TTurnstile> C'"
    by (elim mem_epsilonE) auto

  have rules: "rewrite_sys N C \<union> epsilon N C = insert (t, t') (rewrite_sys N C)"
    unfolding productive
    by blast

  have join_iff:
    "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down> \<longleftrightarrow>
      (t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (insert (t, t') (rewrite_sys N C)))\<^sup>\<down>"
    if "t\<^sub>1 \<preceq>\<^sub>t t" and "t\<^sub>2 \<preceq>\<^sub>t t"
    for t\<^sub>1 t\<^sub>2
    unfolding rules
  proof (rule mem_join_rewrite_in_context_union_iff_lhs)

    show "\<And>t\<^sub>3 t\<^sub>4. (t\<^sub>3, t\<^sub>4) \<in> insert (t, t') (rewrite_sys N C) \<Longrightarrow> t\<^sub>4 \<prec>\<^sub>t t\<^sub>3"
      using \<open>t' \<prec>\<^sub>t t\<close> rhs_lt_lhs_if_mem_rewrite_sys
      by blast
  next
    fix t\<^sub>3 t\<^sub>4
    assume "(t\<^sub>3, t\<^sub>4) \<in> (\<Union>D \<in> M. epsilon N D)"

    then obtain D where "D \<in> M" and rule_D: "(t\<^sub>3, t\<^sub>4) \<in> epsilon N D"
      by blast

    have "t \<prec>\<^sub>t t\<^sub>3"
      using
        less_trm_iff_less_cls_if_lhs_epsilon[OF epsilon_eq_singleton_if_mem[OF rule_D] productive]
        greater[OF \<open>D \<in> M\<close>]
      by blast

    then show "t\<^sub>1 \<prec>\<^sub>t t\<^sub>3 \<and> t\<^sub>2 \<prec>\<^sub>t t\<^sub>3"
      using that term.order.le_less_trans
      by blast
  qed

  have
    "\<not> upair ` (rewrite_in_context (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> M. epsilon N D)))\<^sup>\<down> \<TTurnstile>l L"
    if L_in: "L \<in># C'"
    for L
  proof -

    obtain t\<^sub>1 t\<^sub>2 where L: "atm_of L = Upair t\<^sub>1 t\<^sub>2"
      by (metis uprod_exhaust)

    then have L_terms: "mset_uprod (atm_of L) = {#t\<^sub>1, t\<^sub>2#}"
      by simp

    have "L \<in># C"
      using L_in
      unfolding C
      by simp

    with L_terms have "t\<^sub>1 \<preceq>\<^sub>t t" and "t\<^sub>2 \<preceq>\<^sub>t t"
      unfolding atomize_conj
      using
        less_trm_if_neg[OF reflclp_refl productive \<open>L \<in># C\<close>]
        less_eq_trm_if_pos[OF reflclp_refl productive \<open>L \<in># C\<close>]
      by (metis (no_types, opaque_lifting) add_mset_commute sup2CI)

    moreover have "\<not> upair ` (rewrite_in_context (insert (t, t') (rewrite_sys N C)))\<^sup>\<down> \<TTurnstile>l L"
      using C'_false L_in
      unfolding true_cls_def
      by blast

    ultimately show ?thesis
      using join_iff L
      by (cases L) (simp_all add: uprod_mem_image_iff_prod_mem[OF sym_join])
  qed

  moreover have "C - {#t \<approx> t'#} = C'"
    unfolding C
    by simp

  ultimately show ?thesis
    unfolding true_cls_def
    by simp
qed

lemma true_cls_insert_and_not_true_clsE:
  assumes
    "upair ` (rewrite_in_context (insert r R))\<^sup>\<down> \<TTurnstile> C"
    "\<not> upair ` (rewrite_in_context R)\<^sup>\<down> \<TTurnstile> C"
  obtains C' t t' where
    "C = add_mset (t \<approx> t') C'"
    "t' \<prec>\<^sub>t t"
    "(t, t') \<in> (rewrite_in_context (insert r R))\<^sup>\<down>"
    "(t, t') \<notin> (rewrite_in_context R)\<^sup>\<down>"
proof -

  obtain L where
    "L \<in># C" and
    L_true: "upair ` (rewrite_in_context (insert r R))\<^sup>\<down> \<TTurnstile>l L" and
    L_false: "\<not> upair ` (rewrite_in_context R)\<^sup>\<down> \<TTurnstile>l L"
    using assms
    unfolding true_cls_def
    by blast

  have "totalp_on (set_uprod (atm_of L)) (\<prec>\<^sub>t)"
    by simp

  then obtain t t' where atm_L: "atm_of L = Upair t t'" and "t' \<preceq>\<^sub>t t"
    using ex_ordered_Upair[of "atm_of L" "(\<prec>\<^sub>t)"]
    by fastforce

  show ?thesis
  proof (cases L)
    case (Pos a)

    then have L: "L = t \<approx> t'"
      using atm_L
      by simp

    have "(t, t') \<in> (rewrite_in_context (insert r R))\<^sup>\<down>" and "(t, t') \<notin> (rewrite_in_context R)\<^sup>\<down>"
      using L_true L_false
      unfolding L true_lit_uprod_iff_true_lit_prod[OF sym_join]
      by (simp_all add: true_lit_def)

    moreover then have "t' \<prec>\<^sub>t t"
      using \<open>t' \<preceq>\<^sub>t t\<close>
      by auto

    moreover have "C = add_mset (t \<approx> t') (C - {#t \<approx> t'#})"
      using \<open>L \<in># C\<close>
      unfolding L
      by simp

    ultimately show ?thesis
      using that
      by blast
  next
    case (Neg a)

    then have L: "L = t !\<approx> t'"
      using atm_L
      by simp

    have "(t, t') \<notin> (rewrite_in_context (insert r R))\<^sup>\<down>" and "(t, t') \<in> (rewrite_in_context R)\<^sup>\<down>"
      using L_true L_false
      unfolding L true_lit_uprod_iff_true_lit_prod[OF sym_join]
      by (simp_all add: true_lit_def)

    moreover have "(rewrite_in_context R)\<^sup>\<down> \<subseteq> (rewrite_in_context (insert r R))\<^sup>\<down>"
      using join_mono rewrite_in_context_mono
      by (metis subset_insertI)

    ultimately show ?thesis
      by blast
  qed
qed

lemma false_cls_rewrite_sys_if_productive_epsilon:
  assumes "(t, t') \<in> epsilon N D" "D \<in> N" "D \<prec>\<^sub>c C"
  shows "\<not> upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile> D - {#t \<approx> t'#}"
proof -

  have
    "\<not> upair ` (rewrite_in_context (rewrite_sys N D \<union> epsilon N D \<union>
      (\<Union>E \<in> {E \<in> N. D \<prec>\<^sub>c E \<and> E \<prec>\<^sub>c C}. epsilon N E)))\<^sup>\<down> \<TTurnstile> D - {#t \<approx> t'#}"
    using epsilon_eq_singleton_if_mem[OF assms(1)]
    by (rule false_cls_if_productive_epsilon) simp

  then show ?thesis
    unfolding split_rewrite_sys[OF assms(2,3)] .
qed

text \<open>The main lemma of the model construction: in a saturated set of clauses without the empty
  clause, a clause produces no rule exactly if it is true in the rules of the smaller clauses, and
  it is true in the rules of all greater clauses.\<close>

lemma model_preconstruction:
  fixes
    N :: "'t clause set" and
    C :: "'t clause"
  defines
    "entails \<equiv> \<lambda>E C. upair ` (rewrite_in_context E)\<^sup>\<down> \<TTurnstile> C"
  assumes "saturated N" "{#} \<notin> N" and C_in: "C \<in> N"
  shows
    "epsilon N C = {} \<longleftrightarrow> entails (rewrite_sys N C) C"
    "\<And>D. D \<in> N \<Longrightarrow> C \<prec>\<^sub>c D \<Longrightarrow> entails (rewrite_sys N D) C"
  unfolding atomize_all atomize_conj atomize_imp
  using clause.order.wfp C_in
proof (induction C rule: wfp_induct_rule)
  case (less C)

  note IH = less.IH

  have "C \<noteq> {#}"
    using \<open>{#} \<notin> N\<close> \<open>C \<in> N\<close>
    by metis

  have entails_smaller: "entails (rewrite_sys N C) D" if "D \<in> N" and "D \<prec>\<^sub>c C" for D
    using IH[THEN conjunct2, rule_format, of D C] that \<open>C \<in> N\<close>
    by blast

  have entails_concl_if_inference: "entails (rewrite_sys N C) (concl_of \<iota>)"
    if
      \<iota>_in: "\<iota> \<in> G_Inf" and
      prems_in: "set (prems_of \<iota>) \<subseteq> N" and
      main_prem: "main_prem_of \<iota> = C" and
      side_prems_less: "\<forall>D \<in> set (side_prems_of \<iota>). D \<prec>\<^sub>c C"
    for \<iota>
  proof (rule concl_if_saturated[OF \<open>saturated N\<close>, where P = "entails (rewrite_sys N C)"])

    show "\<iota> \<in> Inf_from N"
      using \<iota>_in prems_in
      unfolding Inf_from_def
      by blast

    show "\<And>D. D \<in> N \<Longrightarrow> D \<prec>\<^sub>c main_prem_of \<iota> \<Longrightarrow> entails (rewrite_sys N C) D"
      using entails_smaller
      unfolding main_prem .

    show "\<forall>D \<in> set (side_prems_of \<iota>). D \<prec>\<^sub>c main_prem_of \<iota>"
      using side_prems_less
      unfolding main_prem .

    show "entails (rewrite_sys N C) E"
      if "G_entails DD {E}" and "\<forall>D \<in> DD. entails (rewrite_sys N C) D" for DD E
      using true_clss_if_G_entails[OF that(1)] that(2)
      unfolding entails_def rewrite_sys_eq true_clss_def
      by blast
  qed

  have i: "epsilon N C = {} \<longleftrightarrow> entails (rewrite_sys N C) C"
  proof (rule iffI)

    show "entails (rewrite_sys N C) C \<Longrightarrow> epsilon N C = {}"
      unfolding entails_def
      by (auto elim: mem_epsilonE)
  next
    assume "epsilon N C = {}"

    show "entails (rewrite_sys N C) C"
    proof (cases "\<exists>L. is_maximal L (select C) \<or> select C = {#} \<and> is_maximal L C \<and> is_neg L")
      case True

      then have
        "\<exists>a. Neg a \<in># C \<and> (is_maximal (Neg a) (select C) \<or> select C = {#} \<and> is_maximal (Neg a) C)"
        by (metis (lifting) literal.collapse(2) maximal_in_clause mset_subset_eqD
            select_negative_literals select_subset)

      then obtain a where
        "Neg a \<in># C" and
        sel_or_max: "select C = {#} \<and> is_maximal (Neg a) C \<or> is_maximal (Neg a) (select C)"
        by blast

      have "totalp_on (set_uprod a) (\<prec>\<^sub>t)"
        by simp

      then obtain t\<^sub>1 t\<^sub>2 where a: "a = Upair t\<^sub>1 t\<^sub>2" and "t\<^sub>2 \<preceq>\<^sub>t t\<^sub>1"
        using ex_ordered_Upair[of a "(\<prec>\<^sub>t)"]
        by fastforce

      obtain C' where C: "C = add_mset (t\<^sub>1 !\<approx> t\<^sub>2) C'"
        using \<open>Neg a \<in># C\<close>
        unfolding a
        by (metis mset_add)

      show ?thesis
      proof (cases "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>")
        case False

        then have "Upair t\<^sub>1 t\<^sub>2 \<notin> upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
          unfolding uprod_mem_image_iff_prod_mem[OF sym_join] .

        then show ?thesis
          using \<open>Neg a \<in># C\<close>
          unfolding entails_def a
          by blast
      next
        case joinable: True

        show ?thesis
        proof (cases "t\<^sub>2 = t\<^sub>1")
          case True

          have "eq_resolution C C'"
          proof (rule eq_resolutionI)

            show "C = add_mset (t\<^sub>1 !\<approx> t\<^sub>2) C'"
              by (rule C)
          next

            show "t\<^sub>1 !\<approx> t\<^sub>2 = t\<^sub>1 !\<approx> t\<^sub>1"
              using True
              by simp
          next

            show "select C = {#} \<and> is_maximal (t\<^sub>1 !\<approx> t\<^sub>2) C \<or> is_maximal (t\<^sub>1 !\<approx> t\<^sub>2) (select C)"
              using sel_or_max
              unfolding a .
          qed simp

          then have "entails (rewrite_sys N C) C'"
            using entails_concl_if_inference[of "Infer [C] C'"] \<open>C \<in> N\<close>
            by (auto simp: G_Inf_def)

          then show ?thesis
            using C entails_def
            by simp
        next
          case False

          then have "t\<^sub>2 \<prec>\<^sub>t t\<^sub>1"
            using \<open>t\<^sub>2 \<preceq>\<^sub>t t\<^sub>1\<close>
            by order

          obtain u where
            t\<^sub>1_u: "(t\<^sub>1, u) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>*" and
            t\<^sub>2_u: "(t\<^sub>2, u) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>*"
            using joinable
            by auto

          have "u \<preceq>\<^sub>t t\<^sub>2"
            using rhs_lt_lhs_if_mem_rewrite_sys t\<^sub>2_u
            by (rule less_eq_if_mem_rtrancl_rewrite_in_context)

          then obtain t\<^sub>0 where
            t\<^sub>1_t\<^sub>0: "(t\<^sub>1, t\<^sub>0) \<in> rewrite_in_context (rewrite_sys N C)" and
            t\<^sub>0_u: "(t\<^sub>0, u) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>*"
            using ex_step_if_joinable(1)[OF term.order.asymp t\<^sub>1_u t\<^sub>2_u _ \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close>]
            by blast

          then obtain c t t' where
            t\<^sub>1: "t\<^sub>1 = c\<langle>t\<rangle>" and
            t\<^sub>0: "t\<^sub>0 = c\<langle>t'\<rangle>" and
            "(t, t') \<in> rewrite_sys N C"
            unfolding rewrite_in_context_def
            by blast

          then obtain D where
            rule: "(t, t') \<in> epsilon N D" and
            "D \<in> N"
            "D \<prec>\<^sub>c C"
            unfolding rewrite_sys_eq
            by blast

          obtain D' where
            D: "D = add_mset (t \<approx> t') D'" and
            "select D = {#}" and
            D_max: "is_strictly_maximal (t \<approx> t') D" and
            "t' \<prec>\<^sub>t t"
            using rule
            by (elim mem_epsilonE) fast

          let ?concl = "add_mset (c\<langle>t'\<rangle> !\<approx> t\<^sub>2) (C' + D')"

          have "neg_superposition D C ?concl"
          proof (rule neg_superpositionI)

            show "C = add_mset (t\<^sub>1 !\<approx> t\<^sub>2) C'"
              by (rule C)
          next

            show "D = add_mset (t \<approx> t') D'"
              by (rule D)
          next

            show "t\<^sub>1 !\<approx> t\<^sub>2 = c\<langle>t\<rangle> !\<approx> t\<^sub>2"
              unfolding t\<^sub>1
              by (rule refl)
          next

            show "D \<prec>\<^sub>c C"
              by (rule \<open>D \<prec>\<^sub>c C\<close>)
          next

            show "select C = {#} \<and> is_maximal (t\<^sub>1 !\<approx> t\<^sub>2) C \<or> is_maximal (t\<^sub>1 !\<approx> t\<^sub>2) (select C)"
              using sel_or_max
              unfolding a .
          next

            show "select D = {#}"
              by (rule \<open>select D = {#}\<close>)
          next

            show "is_strictly_maximal (t \<approx> t') D"
              by (rule D_max)
          next

            show "t\<^sub>2 \<prec>\<^sub>t c\<langle>t\<rangle>"
              using \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close>
              unfolding t\<^sub>1 .
          next

            show "t' \<prec>\<^sub>t t"
              by (rule \<open>t' \<prec>\<^sub>t t\<close>)
          qed simp_all

          then have "superposition D C ?concl"
            by (rule superposition_if_neg_superposition)

          then have "entails (rewrite_sys N C) ?concl"
            using entails_concl_if_inference[of "Infer [D, C] ?concl"] \<open>C \<in> N\<close> \<open>D \<in> N\<close> \<open>D \<prec>\<^sub>c C\<close>
            by (auto simp: G_Inf_def)

          moreover have "\<not> entails (rewrite_sys N C) D'"
            using false_cls_rewrite_sys_if_productive_epsilon[OF rule \<open>D \<in> N\<close> \<open>D \<prec>\<^sub>c C\<close>] D
            unfolding entails_def
            by simp

          moreover have "\<not> upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile>l c\<langle>t'\<rangle> !\<approx> t\<^sub>2"
            using t\<^sub>0_u t\<^sub>2_u
            unfolding t\<^sub>0
            by blast

          ultimately have "entails (rewrite_sys N C) C'"
            unfolding entails_def
            by simp

          then show ?thesis
            using C entails_def
            by simp
        qed
      qed
    next
      case False

      then have "select C = {#}"
        using literal.order.ex_maximal_in_mset
        by blast

      obtain a where "Pos a \<in># C" and a_max: "is_maximal (Pos a) C"
        using False \<open>select C = {#}\<close> literal.order.ex_maximal_in_mset[OF \<open>C \<noteq> {#}\<close>]
        by (metis (lifting) is_pos_def maximal_in_clause)

      have "totalp_on (set_uprod a) (\<prec>\<^sub>t)"
        by simp

      then obtain t\<^sub>1 t\<^sub>2 where a: "a = Upair t\<^sub>1 t\<^sub>2" and "t\<^sub>2 \<preceq>\<^sub>t t\<^sub>1"
        using ex_ordered_Upair[of a "(\<prec>\<^sub>t)"]
        by fastforce

      obtain C' where C: "C = add_mset (t\<^sub>1 \<approx> t\<^sub>2) C'"
        using \<open>Pos a \<in># C\<close>
        unfolding a
        by (metis mset_add)

      show ?thesis
      proof (cases "upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile> C' \<or> t\<^sub>1 = t\<^sub>2")
        case True

        then show ?thesis
          using C entails_def
          by (auto simp: uprod_mem_image_iff_prod_mem[OF sym_join])
      next
        case False

        then have C'_false: "\<not> upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile> C'"
          by simp

        have "t\<^sub>2 \<prec>\<^sub>t t\<^sub>1"
          using False \<open>t\<^sub>2 \<preceq>\<^sub>t t\<^sub>1\<close>
          by auto

        show ?thesis
        proof (cases "is_strictly_maximal (t\<^sub>1 \<approx> t\<^sub>2) C")
          case strictly_maximal: True

          show ?thesis
          proof (cases "t\<^sub>1 \<in> NF (rewrite_in_context (rewrite_sys N C))")
            case t\<^sub>1_irreducible: True

            have
              "upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile> C \<or>
                upair ` (rewrite_in_context (insert (t\<^sub>1, t\<^sub>2) (rewrite_sys N C)))\<^sup>\<down> \<TTurnstile> C'"
              using \<open>epsilon N C = {}\<close>[unfolded epsilon.simps[of N C]]
                \<open>C \<in> N\<close> C \<open>select C = {#}\<close> strictly_maximal \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close> t\<^sub>1_irreducible
              unfolding rewrite_sys_def
              by (smt (verit, best) Collect_empty_eq)

            then show ?thesis
            proof (elim disjE)
              assume "upair ` (rewrite_in_context (rewrite_sys N C))\<^sup>\<down> \<TTurnstile> C"

              then show ?thesis
                unfolding entails_def .
            next
              assume "upair ` (rewrite_in_context (insert (t\<^sub>1, t\<^sub>2) (rewrite_sys N C)))\<^sup>\<down> \<TTurnstile> C'"

              then obtain C'' t\<^sub>3 t\<^sub>4 where
                C': "C' = add_mset (t\<^sub>3 \<approx> t\<^sub>4) C''" and
                "t\<^sub>4 \<prec>\<^sub>t t\<^sub>3" and
                t\<^sub>3_t\<^sub>4_insert:
                  "(t\<^sub>3, t\<^sub>4) \<in> (rewrite_in_context (insert (t\<^sub>1, t\<^sub>2) (rewrite_sys N C)))\<^sup>\<down>" and
                t\<^sub>3_t\<^sub>4: "(t\<^sub>3, t\<^sub>4) \<notin> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
                using C'_false
                by (rule true_cls_insert_and_not_true_clsE)

              have "t\<^sub>3 \<approx> t\<^sub>4 \<prec>\<^sub>l t\<^sub>1 \<approx> t\<^sub>2"
                using strictly_maximal literal.order.not_less_iff_gr_or_eq
                unfolding literal.order.is_strictly_maximal_in_mset_iff C C'
                by auto

              have "\<not> t\<^sub>3 \<prec>\<^sub>t t\<^sub>1"
              proof (rule notI)
                assume "t\<^sub>3 \<prec>\<^sub>t t\<^sub>1"

                have
                  "(t\<^sub>3, t\<^sub>4) \<in> (rewrite_in_context ({(t\<^sub>1, t\<^sub>2)} \<union> rewrite_sys N C))\<^sup>\<down> \<longleftrightarrow>
                    (t\<^sub>3, t\<^sub>4) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
                proof (rule mem_join_rewrite_in_context_union_iff_rhs)

                  show "\<And>t t'. (t, t') \<in> rewrite_sys N C \<Longrightarrow> t' \<prec>\<^sub>t t"
                    by (rule rhs_lt_lhs_if_mem_rewrite_sys)
                next

                  show "\<And>t t'. (t, t') \<in> {(t\<^sub>1, t\<^sub>2)} \<Longrightarrow> t\<^sub>3 \<prec>\<^sub>t t \<and> t\<^sub>4 \<prec>\<^sub>t t"
                    using \<open>t\<^sub>3 \<prec>\<^sub>t t\<^sub>1\<close> \<open>t\<^sub>4 \<prec>\<^sub>t t\<^sub>3\<close>
                    by (auto intro: term.order.less_trans)
                qed

                then show False
                  using t\<^sub>3_t\<^sub>4_insert t\<^sub>3_t\<^sub>4
                  by simp
              qed

              moreover have "\<not> t\<^sub>1 \<prec>\<^sub>t t\<^sub>3"
              proof (rule notI)
                assume "t\<^sub>1 \<prec>\<^sub>t t\<^sub>3"

                then have "multp (\<prec>\<^sub>t) {#t\<^sub>1, t\<^sub>2#} {#t\<^sub>3, t\<^sub>4#}"
                  using
                    \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close> \<open>t\<^sub>4 \<prec>\<^sub>t t\<^sub>3\<close>
                    one_step_implies_multp[of _ _ _ "{#}", simplified]
                  by (metis (mono_tags, opaque_lifting) empty_not_add_mset insert_iff
                      set_mset_add_mset_insert set_mset_empty singletonD transpD term.order.transp)

                then have "t\<^sub>1 \<approx> t\<^sub>2 \<prec>\<^sub>l t\<^sub>3 \<approx> t\<^sub>4"
                  by (simp add: less\<^sub>l_def)

                then show False
                  using \<open>t\<^sub>3 \<approx> t\<^sub>4 \<prec>\<^sub>l t\<^sub>1 \<approx> t\<^sub>2\<close>
                  by order
              qed

              ultimately have "t\<^sub>3 = t\<^sub>1"
                by order

              then have "t\<^sub>4 \<prec>\<^sub>t t\<^sub>2"
                using \<open>t\<^sub>4 \<prec>\<^sub>t t\<^sub>3\<close> \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close> \<open>t\<^sub>3 \<approx> t\<^sub>4 \<prec>\<^sub>l t\<^sub>1 \<approx> t\<^sub>2\<close>
                unfolding less\<^sub>l_def
                by (simp add: multp_cancel_add_mset term.order.transp)

              obtain t\<^sub>0 where
                t\<^sub>3_t\<^sub>0: "(t\<^sub>3, t\<^sub>0) \<in> rewrite_in_context (insert (t\<^sub>1, t\<^sub>2) (rewrite_sys N C))" and
                t\<^sub>0_t\<^sub>4: "(t\<^sub>0, t\<^sub>4) \<in> (rewrite_in_context (insert (t\<^sub>1, t\<^sub>2) (rewrite_sys N C)))\<^sup>\<down>"
                using
                  t\<^sub>3_t\<^sub>4_insert[THEN joinD]
                  ex_step_if_joinable[OF term.order.asymp _ _ _ \<open>t\<^sub>4 \<prec>\<^sub>t t\<^sub>3\<close>]
                by (smt (verit, ccfv_threshold) \<open>t\<^sub>3 = t\<^sub>1\<close> converse_rtranclE insertCI joinI_right
                    join_sym r_into_rtrancl mem_rewrite_in_context_if_mem_rewrite_rules
                    rtrancl_join_join)

              have "(t\<^sub>3, t\<^sub>0) \<in> rewrite_in_context {(t\<^sub>1, t\<^sub>2)}"
                using
                  t\<^sub>3_t\<^sub>0 \<open>t\<^sub>3 = t\<^sub>1\<close> t\<^sub>1_irreducible mem_rewrite_step_union_NF
                  rewrite_in_context_insert
                by blast

              then have "t\<^sub>0 = t\<^sub>2"
                unfolding \<open>t\<^sub>3 = t\<^sub>1\<close>
                by (rule rhs_eq_if_mem_rewrite_in_context_singleton)

              have t\<^sub>2_t\<^sub>4: "(t\<^sub>2, t\<^sub>4) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
              proof -

                have
                  "(t\<^sub>2, t\<^sub>4) \<in> (rewrite_in_context ({(t\<^sub>1, t\<^sub>2)} \<union> rewrite_sys N C))\<^sup>\<down> \<longleftrightarrow>
                    (t\<^sub>2, t\<^sub>4) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
                proof (rule mem_join_rewrite_in_context_union_iff_rhs)

                  show "\<And>t t'. (t, t') \<in> rewrite_sys N C \<Longrightarrow> t' \<prec>\<^sub>t t"
                    by (rule rhs_lt_lhs_if_mem_rewrite_sys)
                next

                  show "\<And>t t'. (t, t') \<in> {(t\<^sub>1, t\<^sub>2)} \<Longrightarrow> t\<^sub>2 \<prec>\<^sub>t t \<and> t\<^sub>4 \<prec>\<^sub>t t"
                    using \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close> \<open>t\<^sub>4 \<prec>\<^sub>t t\<^sub>2\<close>
                    by (auto intro: term.order.less_trans)
                qed

                then show ?thesis
                  using t\<^sub>0_t\<^sub>4 \<open>t\<^sub>0 = t\<^sub>2\<close>
                  by simp
              qed

              let ?concl = "add_mset (t\<^sub>2 !\<approx> t\<^sub>4) (add_mset (t\<^sub>1 \<approx> t\<^sub>4) C'')"

              have "eq_factoring C ?concl"
              proof (rule eq_factoringI)

                show "C = add_mset (t\<^sub>1 \<approx> t\<^sub>2) (add_mset (t\<^sub>1 \<approx> t\<^sub>4) C'')"
                  using C C' \<open>t\<^sub>3 = t\<^sub>1\<close>
                  by simp
              next

                show "t\<^sub>1 \<approx> t\<^sub>4 = t\<^sub>1 \<approx> t\<^sub>4"
                  by (rule refl)
              next

                show "select C = {#}"
                  by (rule \<open>select C = {#}\<close>)
              next

                show "is_maximal (t\<^sub>1 \<approx> t\<^sub>2) C"
                  using a_max
                  unfolding a .
              next

                show "t\<^sub>2 \<prec>\<^sub>t t\<^sub>1"
                  by (rule \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close>)
              qed simp_all

              then have "entails (rewrite_sys N C) ?concl"
                using entails_concl_if_inference[of "Infer [C] ?concl"] \<open>C \<in> N\<close>
                by (auto simp: G_Inf_def)

              then show ?thesis
                using t\<^sub>2_t\<^sub>4 C C' \<open>t\<^sub>3 = t\<^sub>1\<close> entails_def
                by (auto simp: uprod_mem_image_iff_prod_mem[OF sym_join])
            qed
          next
            case t\<^sub>1_reducible: False

            then obtain t\<^sub>0 where "(t\<^sub>1, t\<^sub>0) \<in> rewrite_in_context (rewrite_sys N C)"
              unfolding NF_def
              by auto

            then obtain c t t' D where
              t\<^sub>1: "t\<^sub>1 = c\<langle>t\<rangle>" and
              rule: "(t, t') \<in> epsilon N D" and
              "D \<in> N"
              "D \<prec>\<^sub>c C"
              unfolding rewrite_in_context_def rewrite_sys_eq
              by blast

            obtain D' where
              D: "D = add_mset (t \<approx> t') D'" and
              "select D = {#}" and
              D_max: "is_strictly_maximal (t \<approx> t') D" and
              "t' \<prec>\<^sub>t t"
              using rule
              by (elim mem_epsilonE) fast

            let ?concl = "add_mset (c\<langle>t'\<rangle> \<approx> t\<^sub>2) (C' + D')"

            have "pos_superposition D C ?concl"
            proof (rule pos_superpositionI)

              show "C = add_mset (t\<^sub>1 \<approx> t\<^sub>2) C'"
                by (rule C)
            next

              show "D = add_mset (t \<approx> t') D'"
                by (rule D)
            next

              show "t\<^sub>1 \<approx> t\<^sub>2 = c\<langle>t\<rangle> \<approx> t\<^sub>2"
                unfolding t\<^sub>1
                by (rule refl)
            next

              show "D \<prec>\<^sub>c C"
                by (rule \<open>D \<prec>\<^sub>c C\<close>)
            next

              show "select C = {#}"
                by (rule \<open>select C = {#}\<close>)
            next

              show "is_strictly_maximal (t\<^sub>1 \<approx> t\<^sub>2) C"
                by (rule strictly_maximal)
            next

              show "select D = {#}"
                by (rule \<open>select D = {#}\<close>)
            next

              show "is_strictly_maximal (t \<approx> t') D"
                by (rule D_max)
            next

              show "t\<^sub>2 \<prec>\<^sub>t c\<langle>t\<rangle>"
                using \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close>
                unfolding t\<^sub>1 .
            next

              show "t' \<prec>\<^sub>t t"
                by (rule \<open>t' \<prec>\<^sub>t t\<close>)
            qed simp_all

            then have "superposition D C ?concl"
              by (rule superposition_if_pos_superposition)

            then have "entails (rewrite_sys N C) ?concl"
              using entails_concl_if_inference[of "Infer [D, C] ?concl"] \<open>C \<in> N\<close> \<open>D \<in> N\<close> \<open>D \<prec>\<^sub>c C\<close>
              by (auto simp: G_Inf_def)

            moreover have "\<not> entails (rewrite_sys N C) D'"
              using false_cls_rewrite_sys_if_productive_epsilon[OF rule \<open>D \<in> N\<close> \<open>D \<prec>\<^sub>c C\<close>] D
              unfolding entails_def
              by simp

            ultimately have "(c\<langle>t'\<rangle>, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
              using C'_false
              unfolding entails_def
              by (simp add: uprod_mem_image_iff_prod_mem[OF sym_join])

            moreover have "(c\<langle>t\<rangle>, c\<langle>t'\<rangle>) \<in> rewrite_in_context (rewrite_sys N C)"
              using rule \<open>D \<in> N\<close> \<open>D \<prec>\<^sub>c C\<close> mem_rewrite_sys_if_less_cls
              by blast

            ultimately have "(t\<^sub>1, t\<^sub>2) \<in> (rewrite_in_context (rewrite_sys N C))\<^sup>\<down>"
              unfolding t\<^sub>1
              by (metis r_into_rtrancl rtrancl_join_join)

            then show ?thesis
              using C entails_def
              by (simp add: uprod_mem_image_iff_prod_mem[OF sym_join])
          qed
        next
          case False

          then have "2 \<le> count C (t\<^sub>1 \<approx> t\<^sub>2)"
            using a_max
            unfolding a C is_maximal_def is_strictly_maximal_def
            by auto

          then obtain C'' where C_twice: "C = add_mset (t\<^sub>1 \<approx> t\<^sub>2) (add_mset (t\<^sub>1 \<approx> t\<^sub>2) C'')"
            using two_le_countE
            by metis

          let ?concl = "add_mset (t\<^sub>2 !\<approx> t\<^sub>2) (add_mset (t\<^sub>1 \<approx> t\<^sub>2) C'')"

          have "eq_factoring C ?concl"
          proof (rule eq_factoringI)

            show "C = add_mset (t\<^sub>1 \<approx> t\<^sub>2) (add_mset (t\<^sub>1 \<approx> t\<^sub>2) C'')"
              by (rule C_twice)
          next

            show "t\<^sub>1 \<approx> t\<^sub>2 = t\<^sub>1 \<approx> t\<^sub>2"
              by (rule refl)
          next

            show "t\<^sub>1 \<approx> t\<^sub>2 = t\<^sub>1 \<approx> t\<^sub>2"
              by (rule refl)
          next

            show "select C = {#}"
              by (rule \<open>select C = {#}\<close>)
          next

            show "is_maximal (t\<^sub>1 \<approx> t\<^sub>2) C"
              using a_max
              unfolding a .
          next

            show "t\<^sub>2 \<prec>\<^sub>t t\<^sub>1"
              by (rule \<open>t\<^sub>2 \<prec>\<^sub>t t\<^sub>1\<close>)
          qed simp_all

          then have "entails (rewrite_sys N C) ?concl"
            using entails_concl_if_inference[of "Infer [C] ?concl"] \<open>C \<in> N\<close>
            by (auto simp: G_Inf_def)

          then show ?thesis
            using C_twice entails_def
            by (simp add: joinI_right pair_imageI)
        qed
      qed
    qed
  qed

  moreover have "entails (rewrite_sys N D) C" if "D \<in> N" and "C \<prec>\<^sub>c D" for D
  proof -

    have "entails (rewrite_sys N C \<union> epsilon N C) C"
      using epsilon_eq_empty_or_singleton[of N C]
    proof (elim disjE exE)
      assume "epsilon N C = {}"

      then show ?thesis
        using i
        by simp
    next
      fix t t'
      assume "epsilon N C = {(t, t')}"

      then show ?thesis
        unfolding entails_def
        by (rule true_cls_if_productive_epsilon)
    qed

    then have
      "entails (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>E \<in> {E \<in> N. C \<prec>\<^sub>c E \<and> E \<prec>\<^sub>c D}. epsilon N E)) C"
      unfolding entails_def
      by (rule lift_entailment_to_greater_clauses) simp

    then show ?thesis
      unfolding split_rewrite_sys[OF \<open>C \<in> N\<close> \<open>C \<prec>\<^sub>c D\<close>] .
  qed

  ultimately show ?case
    by argo
qed

lemma model_construction:
  fixes
    N :: "'t clause set" and
    C :: "'t clause"
  defines
    "entails \<equiv> \<lambda>E C. upair ` (rewrite_in_context E)\<^sup>\<down> \<TTurnstile> C"
  assumes "saturated N" "{#} \<notin> N" and C_in: "C \<in> N"
  shows "entails (\<Union>D \<in> N. epsilon N D) C"
proof -

  have "entails (rewrite_sys N C \<union> epsilon N C) C"
    using epsilon_eq_empty_or_singleton[of N C]
  proof (elim disjE exE)
    assume "epsilon N C = {}"

    then show ?thesis
      using model_preconstruction(1)[OF assms(2-4)]
      unfolding entails_def
      by simp
  next
    fix t t'
    assume "epsilon N C = {(t, t')}"

    then show ?thesis
      unfolding entails_def
      by (rule true_cls_if_productive_epsilon)
  qed

  then have "entails (rewrite_sys N C \<union> epsilon N C \<union> (\<Union>D \<in> {D \<in> N. C \<prec>\<^sub>c D}. epsilon N D)) C"
    unfolding entails_def
    by (rule lift_entailment_to_greater_clauses) simp

  then show ?thesis
    unfolding split_Union_epsilon[OF C_in] .
qed


subsection \<open>Static Refutational Completeness\<close>

sublocale_ext statically_complete_calculus where Red_I = Red_I and Red_F = Red_F
  via calc: calculus
proof unfold_locales
  fix B and N :: "'t clause set"
  assume "B \<in> G_Bot" "saturated N" "G_entails N {B}"

  then have "G_entails N {{#}}"
    by simp

  have "{#} \<in> N"
  proof (rule ccontr)
    assume "{#} \<notin> N"

    then have "upair ` (rewrite_in_context (\<Union>D \<in> N. epsilon N D))\<^sup>\<down> \<TTurnstile>s N"
      using model_construction[OF \<open>saturated N\<close>]
      by (simp add: true_clss_def)

    with \<open>G_entails N {{#}}\<close> have "upair ` (rewrite_in_context (\<Union>D \<in> N. epsilon N D))\<^sup>\<down> \<TTurnstile>s {{#}}"
      by (rule true_clss_if_G_entails)

    then show False
      by simp
  qed

  then show "\<exists>B' \<in> G_Bot. B' \<in> N"
    by simp
qed

end

end
