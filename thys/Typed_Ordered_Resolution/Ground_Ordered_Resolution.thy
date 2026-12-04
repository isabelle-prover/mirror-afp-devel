theory Ground_Ordered_Resolution
  imports
    First_Order_Clause.Clause_Order
    First_Order_Clause.Selection_Function
begin


section \<open>Ground ordered resolution\<close>

text \<open>The atoms are ordered by a well-founded total order. Literals are compared as the multisets
  of their atoms in the encoding of Bachmair and Ganzinger, and clauses as the multisets of their
  literals.\<close>

locale ground_ordered_resolution_calculus =
  clause_order where less\<^sub>t = less\<^sub>t and literal_to_mset = mset_literal +
  selection_function select
  for
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    select :: "'t clause \<Rightarrow> 't clause"
begin


subsection \<open>Rules\<close>

inductive resolution :: "'t clause \<Rightarrow> 't clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  resolutionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = Neg t \<Longrightarrow>
      l\<^sub>2 = Pos t \<Longrightarrow>
      C = E' + D' \<Longrightarrow>
      resolution D E C"
    if
      "D \<prec>\<^sub>c E"
      "select E = {#} \<and> is_maximal l\<^sub>1 E \<or> is_maximal l\<^sub>1 (select E)"
      "select D = {#}"
      "is_strictly_maximal l\<^sub>2 D"

inductive factoring :: "'t clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  factoringI:
    "D = add_mset l (add_mset l D') \<Longrightarrow>
      l = Pos t \<Longrightarrow>
      C = add_mset l D' \<Longrightarrow>
      factoring D C"
    if
      "select D = {#}"
      "is_maximal l D"

abbreviation resolution_inferences where
  "resolution_inferences \<equiv> {Infer [D, E] C | D E C. resolution D E C}"

abbreviation factoring_inferences where
  "factoring_inferences \<equiv> {Infer [D] C | D C. factoring D C}"

definition G_Inf :: "'t clause inference set" where
  "G_Inf = resolution_inferences \<union> factoring_inferences"

abbreviation G_Bot :: "'t clause set" where
  "G_Bot \<equiv> {{#}}"

definition G_entails :: "'t clause set \<Rightarrow> 't clause set \<Rightarrow> bool" where
  "G_entails N\<^sub>1 N\<^sub>2 \<longleftrightarrow> (\<forall>I. I \<TTurnstile>s N\<^sub>1 \<longrightarrow> I \<TTurnstile>s N\<^sub>2)"


subsection \<open>Smaller conclusions\<close>

lemma ground_resolution_smaller_conclusion:
  assumes "resolution D E C"
  shows "C \<prec>\<^sub>c E"
  using assms
proof (cases rule: resolution.cases)
  case (resolutionI l\<^sub>1 l\<^sub>2 E' D' t)

  have "\<forall>l \<in># D'. l \<prec>\<^sub>l Pos t"
    using resolutionI(4, 6, 8)
    unfolding is_strictly_maximal_def
    by auto

  then have "\<forall>l \<in># D'. \<exists>l' \<in># {#Neg t#}. l \<prec>\<^sub>l l'"
    by (auto intro: literal.order.less_trans[OF _ less\<^sub>l_Pos_Neg])

  then show ?thesis
    unfolding resolutionI(5, 7, 9)
    by (intro clause.order.multiset_extension_if_one_step[of _ E' D' _ "{#Neg t#}"]) simp_all
qed

lemma ground_factoring_smaller_conclusion:
  assumes "factoring D C"
  shows "C \<prec>\<^sub>c D"
  using assms
proof (cases rule: factoring.cases)
  case (factoringI l D' t)

  show ?thesis
    unfolding factoringI(3, 5) less\<^sub>c_def
    by (intro subset_implies_multp) simp
qed

end


subsection \<open>Redundancy criterion\<close>

sublocale ground_ordered_resolution_calculus \<subseteq> consequence_relation where
  Bot = G_Bot and entails = G_entails
proof unfold_locales

  show "G_Bot \<noteq> {}"
    by simp
next

  show "\<And>B N. B \<in> G_Bot \<Longrightarrow> G_entails {B} N"
    by (simp add: G_entails_def)
next

  show "\<And>N2 N1. N2 \<subseteq> N1 \<Longrightarrow> G_entails N1 N2"
    by (auto simp: G_entails_def elim!: true_clss_mono[rotated])
next
  fix N1 N2
  assume ball_G_entails: "\<forall>C \<in> N2. G_entails N1 {C}"

  show "G_entails N1 N2"
    unfolding G_entails_def
  proof (intro allI impI)
    fix I :: "'t set"
    assume "I \<TTurnstile>s N1"

    then have "\<forall>C \<in> N2. I \<TTurnstile>s {C}"
      using ball_G_entails
      by (simp add: G_entails_def)

    then show "I \<TTurnstile>s N2"
      by (simp add: true_clss_def)
  qed
next

  show "\<And>N1 N2 N3. G_entails N1 N2 \<Longrightarrow> G_entails N2 N3 \<Longrightarrow> G_entails N1 N3"
    using G_entails_def
    by simp
qed

sublocale ground_ordered_resolution_calculus \<subseteq> calculus_with_finitary_standard_redundancy where
  Inf = G_Inf and Bot = G_Bot and entails = G_entails and less = "(\<prec>\<^sub>c)"
  defines GRed_I = Red_I and GRed_F = Red_F
proof unfold_locales

  show "transp (\<prec>\<^sub>c)"
    by simp
next

  show "wfP (\<prec>\<^sub>c)"
    by auto
next

  show "\<And>\<iota>. \<iota> \<in> G_Inf \<Longrightarrow> prems_of \<iota> \<noteq> []"
    by (auto simp: G_Inf_def)
next
  fix \<iota>
  assume "\<iota> \<in> G_Inf"

  then show "concl_of \<iota> \<prec>\<^sub>c main_prem_of \<iota>"
    using ground_resolution_smaller_conclusion ground_factoring_smaller_conclusion
    unfolding G_Inf_def
    by auto
qed

text \<open>The selection function as a function of the literal order.\<close>

locale ground_ordered_resolution_calculus_select_by =
  clause_order where less\<^sub>t = less\<^sub>t and literal_to_mset = mset_literal +
  ground_ordered_resolution_calculus where less\<^sub>t = less\<^sub>t and select = "select_by (\<prec>\<^sub>l)"
  for
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    select_by :: "('t literal \<Rightarrow> 't literal \<Rightarrow> bool) \<Rightarrow> 't select"

end
