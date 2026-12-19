theory Ground_Superposition
  imports
    Abstract_Critical_Pairs.Ground_Critical_Pairs
    Abstract_Reduction_Order.Reduction_Order
    First_Order_Clause.Clause_Order
    First_Order_Clause.Ground_Congruence_Entailment
    First_Order_Clause.Selection_Function
begin


section \<open>Superposition Calculus\<close>


subsection \<open>Orders\<close>

text \<open>The terms are ordered by a total simplification order. Literals are compared as the
  multisets of their terms in the encoding of Bachmair and Ganzinger, and clauses as the
  multisets of their literals.\<close>

locale ground_superposition_order =
  term.order: total_simplification_order where less\<^sub>t = less\<^sub>t +
  clause_order where less\<^sub>t = less\<^sub>t and literal_to_mset = uprod_literal_to_mset
  for less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool"


subsection \<open>Redundancy\<close>

text \<open>The entailment by congruences on the ground terms and the clause order give the standard
  redundancy of clauses. Neither depends on the selection function.\<close>

locale ground_superposition_redundancy =
  ground_congruence_entailment where apply_context = apply_context +
  ground_superposition_order where less\<^sub>t = less\<^sub>t and apply_context = apply_context
  for
    apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't" and
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool"
begin

abbreviation G_Bot :: "'t clause set" where
  "G_Bot \<equiv> {{#}}"

sublocale consequence_relation where Bot = G_Bot and entails = G_entails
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
  fix N1 N2 assume ball_G_entails: "\<forall>C \<in> N2. G_entails N1 {C}"

  show "G_entails N1 N2"
    unfolding G_entails_def
  proof (intro allI impI)
    fix I :: "'t rel"
    assume
      "refl I" "trans I" "sym I" "compatible_with_context I"
      "(\<lambda>(x, y). Upair x y) ` I \<TTurnstile>s N1"

    then have "\<forall>C \<in> N2. (\<lambda>(x, y). Upair x y) ` I \<TTurnstile>s {C}"
      using ball_G_entails
      by (simp add: G_entails_def)

    then show "(\<lambda>(x, y). Upair x y) ` I \<TTurnstile>s N2"
      by (simp add: true_clss_def)
  qed
next

  show "\<And>N1 N2 N3. G_entails N1 N2 \<Longrightarrow> G_entails N2 N3 \<Longrightarrow> G_entails N1 N3"
    using G_entails_def
    by simp
qed

sublocale finitary_standard_formula_redundancy where
  Bot = G_Bot and entails = G_entails and less = "(\<prec>\<^sub>c)"
proof unfold_locales

  show "transp (\<prec>\<^sub>c)"
    by simp
next

  show "wfP (\<prec>\<^sub>c)"
    by auto
qed

abbreviation GRed_F :: "'t clause set \<Rightarrow> 't clause set" where
  "GRed_F \<equiv> Red_F"

end


subsection \<open>Calculus\<close>

text \<open>The rewrite systems over the ground terms satisfy the critical pair theorem.\<close>

locale ground_superposition_calculus =
  ground_critical_pairs where apply_context = apply_context +
  ground_superposition_redundancy where apply_context = apply_context and less\<^sub>t = less\<^sub>t +
  selection_function select
  for
    apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't" and
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    select :: "'t clause \<Rightarrow> 't clause"
begin


subsection \<open>Ground Rules\<close>

inductive superposition :: "'t clause \<Rightarrow> 't clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  superpositionI:
    "E = add_mset L\<^sub>E E' \<Longrightarrow>
      D = add_mset L\<^sub>D D' \<Longrightarrow>
      L\<^sub>E = \<P> (Upair \<kappa>\<langle>t\<rangle> u) \<Longrightarrow>
      L\<^sub>D = t \<approx> t' \<Longrightarrow>
      C = add_mset (\<P> (Upair \<kappa>\<langle>t'\<rangle> u)) (E' + D') \<Longrightarrow>
      superposition D E C"
    if
      "\<P> \<in> {Pos, Neg}"
      "D \<prec>\<^sub>c E"
      "(\<P> = Pos \<and> select E = {#} \<and> is_strictly_maximal L\<^sub>E E) \<or>
        (\<P> = Neg \<and> (select E = {#} \<and> is_maximal L\<^sub>E E \<or> is_maximal L\<^sub>E (select E)))"
      "select D = {#}"
      "is_strictly_maximal L\<^sub>D D"
      "u \<prec>\<^sub>t \<kappa>\<langle>t\<rangle>"
      "t' \<prec>\<^sub>t t"

inductive eq_resolution :: "'t clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  eq_resolutionI:
    "D = add_mset L D' \<Longrightarrow>
      L = t !\<approx> t \<Longrightarrow>
      C = D' \<Longrightarrow>
      eq_resolution D C"
    if
      "select D = {#} \<and> is_maximal L D \<or> is_maximal L (select D)"

inductive eq_factoring :: "'t clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  eq_factoringI:
    "D = add_mset L\<^sub>1 (add_mset L\<^sub>2 D') \<Longrightarrow>
      L\<^sub>1 = t \<approx> t' \<Longrightarrow>
      L\<^sub>2 = t \<approx> t'' \<Longrightarrow>
      C = add_mset (t' !\<approx> t'') (add_mset (t \<approx> t'') D') \<Longrightarrow>
      eq_factoring D C"
    if
      "select D = {#}"
      "is_maximal L\<^sub>1 D"
      "t' \<prec>\<^sub>t t"

abbreviation eq_resolution_inferences where
  "eq_resolution_inferences \<equiv> {Infer [D] C | D C. eq_resolution D C}"

abbreviation eq_factoring_inferences where
  "eq_factoring_inferences \<equiv> {Infer [D] C | D C. eq_factoring D C}"

abbreviation superposition_inferences where
  "superposition_inferences \<equiv> {Infer [D, E] C | D E C. superposition D E C}"


subsubsection \<open>Alternative Specification of the Superposition Rule\<close>

inductive superposition' :: "'t clause \<Rightarrow> 't clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  superposition'I:
    "P\<^sub>1 = add_mset L\<^sub>1 P\<^sub>1' \<Longrightarrow>
      P\<^sub>2 = add_mset L\<^sub>2 P\<^sub>2' \<Longrightarrow>
      L\<^sub>1 = \<P> (Upair s\<langle>t\<rangle> s') \<Longrightarrow>
      L\<^sub>2 = t \<approx> t' \<Longrightarrow>
      C = add_mset (\<P> (Upair s\<langle>t'\<rangle> s')) (P\<^sub>1' + P\<^sub>2') \<Longrightarrow>
      superposition' P\<^sub>2 P\<^sub>1 C"
    if
      "\<P> \<in> {Pos, Neg}"
      "P\<^sub>2 \<prec>\<^sub>c P\<^sub>1"
      "\<P> = Pos \<longrightarrow> select P\<^sub>1 = {#} \<and> is_strictly_maximal L\<^sub>1 P\<^sub>1"
      "\<P> = Neg \<longrightarrow> (select P\<^sub>1 = {#} \<and> is_maximal L\<^sub>1 P\<^sub>1 \<or> is_maximal L\<^sub>1 (select P\<^sub>1))"
      "select P\<^sub>2 = {#}"
      "is_strictly_maximal L\<^sub>2 P\<^sub>2"
      "s' \<prec>\<^sub>t s\<langle>t\<rangle>"
      "t' \<prec>\<^sub>t t"

lemma "superposition' = superposition"
proof (intro ext iffI)
  fix P1 P2 C
  assume "superposition' P2 P1 C"

  then show "superposition P2 P1 C"
  proof (cases P2 P1 C rule: superposition'.cases)
    case (superposition'I \<P> L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2')

    then show ?thesis
      using superpositionI
      by force
  qed
next
  fix P1 P2 C
  assume "superposition P1 P2 C"

  then show "superposition' P1 P2 C"
  proof (cases P1 P2 C rule: superposition.cases)
    case (superpositionI \<P> L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2')

    then show ?thesis
      using superposition'I
      by auto
  qed
qed

inductive pos_superposition :: "'t clause \<Rightarrow> 't clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  pos_superpositionI:
    "P\<^sub>1 = add_mset L\<^sub>1 P\<^sub>1' \<Longrightarrow>
      P\<^sub>2 = add_mset L\<^sub>2 P\<^sub>2' \<Longrightarrow>
      L\<^sub>1 = s\<langle>t\<rangle> \<approx> s' \<Longrightarrow>
      L\<^sub>2 = t \<approx> t' \<Longrightarrow>
      C = add_mset (s\<langle>t'\<rangle> \<approx> s') (P\<^sub>1' + P\<^sub>2') \<Longrightarrow>
      pos_superposition P\<^sub>2 P\<^sub>1 C"
    if
      "P\<^sub>2 \<prec>\<^sub>c P\<^sub>1"
      "select P\<^sub>1 = {#}"
      "is_strictly_maximal L\<^sub>1 P\<^sub>1"
      "select P\<^sub>2 = {#}"
      "is_strictly_maximal L\<^sub>2 P\<^sub>2"
      "s' \<prec>\<^sub>t s\<langle>t\<rangle>"
      "t' \<prec>\<^sub>t t"

lemma superposition_if_pos_superposition:
  assumes step: "pos_superposition P\<^sub>2 P\<^sub>1 C"
  shows "superposition P\<^sub>2 P\<^sub>1 C"
  using step
proof (cases P\<^sub>2 P\<^sub>1 C rule: pos_superposition.cases)
  case (pos_superpositionI L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2')

  then show ?thesis
    using superpositionI
    by blast
qed

inductive neg_superposition :: "'t clause \<Rightarrow> 't clause \<Rightarrow> 't clause \<Rightarrow> bool" where
  neg_superpositionI:
    "P\<^sub>1 = add_mset L\<^sub>1 P\<^sub>1' \<Longrightarrow>
      P\<^sub>2 = add_mset L\<^sub>2 P\<^sub>2' \<Longrightarrow>
      L\<^sub>1 = s\<langle>t\<rangle> !\<approx> s' \<Longrightarrow>
      L\<^sub>2 = t \<approx> t' \<Longrightarrow>
      C = add_mset (Neg (Upair s\<langle>t'\<rangle> s')) (P\<^sub>1' + P\<^sub>2') \<Longrightarrow>
      neg_superposition P\<^sub>2 P\<^sub>1 C"
    if
      "P\<^sub>2 \<prec>\<^sub>c P\<^sub>1"
      "select P\<^sub>1 = {#} \<and> is_maximal L\<^sub>1 P\<^sub>1 \<or> is_maximal L\<^sub>1 (select P\<^sub>1)"
      "select P\<^sub>2 = {#}"
      "is_strictly_maximal L\<^sub>2 P\<^sub>2"
      "s' \<prec>\<^sub>t s\<langle>t\<rangle>"
      "t' \<prec>\<^sub>t t"

lemma superposition_if_neg_superposition:
  assumes "neg_superposition P\<^sub>2 P\<^sub>1 C"
  shows "superposition P\<^sub>2 P\<^sub>1 C"
  using assms
proof (cases P\<^sub>2 P\<^sub>1 C rule: neg_superposition.cases)
  case (neg_superpositionI L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2')

  then show ?thesis
    using superpositionI
    by blast
qed

lemma superposition_iff_pos_or_neg:
  "superposition P\<^sub>2 P\<^sub>1 C \<longleftrightarrow>
    pos_superposition P\<^sub>2 P\<^sub>1 C \<or> neg_superposition P\<^sub>2 P\<^sub>1 C"
proof (rule iffI)
  assume "superposition P\<^sub>2 P\<^sub>1 C"

  then show "pos_superposition P\<^sub>2 P\<^sub>1 C \<or> neg_superposition P\<^sub>2 P\<^sub>1 C"
  proof (cases P\<^sub>2 P\<^sub>1 C rule: superposition.cases)
    case (superpositionI \<P> L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2')

    then show ?thesis
      using pos_superpositionI[of P\<^sub>2 P\<^sub>1 L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2']
      using neg_superpositionI[of P\<^sub>2 P\<^sub>1 L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2']
      by auto
  qed
next
  assume "pos_superposition P\<^sub>2 P\<^sub>1 C \<or> neg_superposition P\<^sub>2 P\<^sub>1 C"

  then show "superposition P\<^sub>2 P\<^sub>1 C"
    using
      superposition_if_neg_superposition
      superposition_if_pos_superposition
    by metis
qed


subsection \<open>Ground Layer\<close>

sublocale context_rewriting
  by unfold_locales

definition G_Inf :: "'t clause inference set" where
  "G_Inf =
    {Infer [P\<^sub>2, P\<^sub>1] C | P\<^sub>2 P\<^sub>1 C. superposition P\<^sub>2 P\<^sub>1 C} \<union>
    {Infer [P] C | P C. eq_resolution P C} \<union>
    {Infer [P] C | P C. eq_factoring P C}"

lemma superposition_smaller_conclusion:
  assumes
    step: "superposition P1 P2 C"
  shows "C \<prec>\<^sub>c P2"
  using step
proof (cases P1 P2 C rule: superposition.cases)
  case (superpositionI \<P> L\<^sub>1 L\<^sub>2 s' s t t' P\<^sub>1' P\<^sub>2')

  have "P\<^sub>1' + add_mset (\<P> (Upair s\<langle>t'\<rangle> s')) P\<^sub>2' \<prec>\<^sub>c P\<^sub>1' + {#\<P> (Upair s\<langle>t\<rangle> s')#}"
    unfolding less\<^sub>c_def
  proof (intro one_step_implies_multp ballI)
    fix K assume "K \<in># add_mset (\<P> (Upair s\<langle>t'\<rangle> s')) P\<^sub>2'"

    moreover have "\<P> (Upair s\<langle>t'\<rangle> s') \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
    proof -

      have  "s\<langle>t'\<rangle> \<prec>\<^sub>t s\<langle>t\<rangle>"
        using \<open>t' \<prec>\<^sub>t t\<close>
        by simp

      then have "multp (\<prec>\<^sub>t) {#s\<langle>t'\<rangle>, s'#} {#s\<langle>t\<rangle>, s'#}"
        by (simp add: add_mset_commute multp_cancel_add_mset)

      have ?thesis if "\<P> = Pos"
        unfolding that less\<^sub>l_def
        using \<open>multp (\<prec>\<^sub>t) {#s\<langle>t'\<rangle>, s'#} {#s\<langle>t\<rangle>, s'#}\<close>
        by simp

      moreover have ?thesis if "\<P> = Neg"
        unfolding that less\<^sub>l_def
        using \<open>multp (\<prec>\<^sub>t) {#s\<langle>t'\<rangle>, s'#} {#s\<langle>t\<rangle>, s'#}\<close> multp_double_doubleI
        by force

      ultimately show ?thesis
        using \<open>\<P> \<in> {Pos, Neg}\<close>
        by auto
    qed

    moreover have "\<forall>K \<in># P\<^sub>2'. K \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
    proof -

      have "is_strictly_maximal L\<^sub>2 P1"
        using superpositionI
        by argo

      then have "\<forall>K \<in># P\<^sub>2'. \<not> Pos (Upair t t') \<prec>\<^sub>l K \<and> Pos (Upair t t') \<noteq> K"
        unfolding
          is_strictly_maximal_def
          \<open>P1 = add_mset L\<^sub>2 P\<^sub>2'\<close> \<open>L\<^sub>2 = t \<approx> t'\<close>
        by simp

      then have "\<forall>K \<in># P\<^sub>2'. K \<prec>\<^sub>l Pos (Upair t t')"
        by auto

      have thesis_if_Neg: "Pos (Upair t t') \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
        if "\<P> = Neg"
      proof -

        have "t \<preceq>\<^sub>t s\<langle>t\<rangle>"
          using term.order.less_eq_subterm_property .

        then have "multp (\<prec>\<^sub>t) {#t, t'#} {#s\<langle>t\<rangle>, s', s\<langle>t\<rangle>, s'#}"
          unfolding reflclp_iff
        proof (elim disjE)
          assume "t \<prec>\<^sub>t s\<langle>t\<rangle>"

          moreover then have "t' \<prec>\<^sub>t s\<langle>t\<rangle>"
            using \<open>t' \<prec>\<^sub>t t\<close>
            by order

          ultimately show ?thesis
            by (auto intro: one_step_implies_multp[of _ _ _ "{#}", simplified])
        next
          assume "t = s\<langle>t\<rangle>"

          then show ?thesis
            using \<open>t' \<prec>\<^sub>t t\<close>
            by simp
        qed
        then show "Pos (Upair t t') \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
          using \<open>\<P> = Neg\<close>
          by (simp add: less\<^sub>l_def)
      qed

      have thesis_if_Pos: "Pos (Upair t t') \<preceq>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
        if "\<P> = Pos" and "is_maximal L\<^sub>1 P2"
      proof (cases "s = \<box>")
        case Hole: True

        show ?thesis
        proof (cases "t' \<preceq>\<^sub>t s'")
          case True

          then have "(multp (\<prec>\<^sub>t))\<^sup>=\<^sup>= {#t, t'#} {#s\<langle>t\<rangle>, s'#}"
            unfolding Hole
            by (simp add: multp_cancel_add_mset)

          then show ?thesis
            unfolding Hole \<open>\<P> = Pos\<close>
            by (auto simp: less\<^sub>l_def)
        next
          case False

          then have "s' \<prec>\<^sub>t t'"
            by order

          then have "multp (\<prec>\<^sub>t) {#s\<langle>t\<rangle>, s'#} {#t, t'#}"
            by (simp add: Hole multp_cancel_add_mset)

          then have "\<P> (Upair s\<langle>t\<rangle> s') \<prec>\<^sub>l Pos (Upair t t')"
            using \<open>\<P> = Pos\<close>
            by (simp add: less\<^sub>l_def)

          moreover have "\<forall>K \<in># P\<^sub>1'. K \<preceq>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
            using that
            unfolding superpositionI is_maximal_def
            by auto

          ultimately have "\<forall>K \<in># P\<^sub>1'. K \<preceq>\<^sub>l Pos (Upair t t')"
            by auto

          then have "P2 \<prec>\<^sub>c P1"
            using
              \<open>\<P> (Upair s\<langle>t\<rangle> s') \<prec>\<^sub>l Pos (Upair t t')\<close>
              one_step_implies_multp[of P1 P2 "(\<prec>\<^sub>l)" "{#}", simplified]
              literal.order.multp_if_maximal_less_that_maximal
              superpositionI
              that
              literal.order.less_irrefl
            unfolding less\<^sub>c_def
            by blast

          then have False
            using \<open>P1 \<prec>\<^sub>c P2\<close>
            by order

          then show ?thesis ..
        qed
      next
        case False

        then have "t \<prec>\<^sub>t s\<langle>t\<rangle>"
          using term.order.subterm_property[of s t]
          by simp

        moreover then have "t' \<prec>\<^sub>t s\<langle>t\<rangle>"
          using \<open>t' \<prec>\<^sub>t t\<close>
          by order

        ultimately have "multp (\<prec>\<^sub>t) {#t, t'#} {#s\<langle>t\<rangle>, s'#}"
          using one_step_implies_multp[of "{#s\<langle>t\<rangle>, s'#}" "{#t, t'#}" "(\<prec>\<^sub>t)" "{#}"]
          by simp

        then have "Pos (Upair t t') \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
          using \<open>\<P> = Pos\<close>
          by (simp add: less\<^sub>l_def)

        then show ?thesis
          by order
      qed

      have "\<P> = Pos \<or> \<P> = Neg"
        using \<open>\<P> \<in> {Pos, Neg}\<close>
        by simp

      then show ?thesis
      proof (elim disjE; intro ballI)
        fix K assume "\<P> = Pos" "K \<in># P\<^sub>2'"

        have "K \<prec>\<^sub>l t \<approx> t'"
          using \<open>\<forall>K \<in># P\<^sub>2'. K \<prec>\<^sub>l t \<approx> t'\<close> \<open>K \<in># P\<^sub>2'\<close>
          by metis

        also have "t \<approx> t' \<preceq>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
        proof (rule thesis_if_Pos[OF \<open>\<P> = Pos\<close>])

          have "is_strictly_maximal L\<^sub>1 P2"
            using \<open>\<P> = Pos\<close> superpositionI
            by simp

          then show "is_maximal L\<^sub>1 P2"
            by blast
        qed

        finally show "K \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')" .
      next
        fix K assume "\<P> = Neg" "K \<in># P\<^sub>2'"

        have "K \<prec>\<^sub>l t \<approx> t'"
          using \<open>\<forall>K \<in># P\<^sub>2'. K \<prec>\<^sub>l t \<approx> t'\<close> \<open>K \<in># P\<^sub>2'\<close>
          by metis

        also have "t \<approx> t' \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')"
          using thesis_if_Neg[OF \<open>\<P> = Neg\<close>] .

        finally show "K \<prec>\<^sub>l \<P> (Upair s\<langle>t\<rangle> s')" .
      qed
    qed

    ultimately show "\<exists>j \<in># {#\<P> (Upair s\<langle>t\<rangle> s')#}. K \<prec>\<^sub>l j"
      by auto
  qed simp

  moreover have "C = add_mset (\<P> (Upair s\<langle>t'\<rangle> s')) (P\<^sub>1' + P\<^sub>2')"
    unfolding superpositionI ..

  moreover have "P2 = P\<^sub>1' + {#\<P> (Upair s\<langle>t\<rangle> s')#}"
    unfolding superpositionI
    by simp

  ultimately show ?thesis
    by simp
qed

lemma ground_eq_resolution_smaller_conclusion:
  assumes step: "eq_resolution P C"
  shows "C \<prec>\<^sub>c P"
  using step
proof (cases P C rule: eq_resolution.cases)
  case (eq_resolutionI L t)

  then show ?thesis
    unfolding less\<^sub>c_def
    by (metis add.left_neutral add_single_right_eq_add_mset empty_not_add_mset multi_member_split
        one_step_implies_multp union_commute)
qed

lemma ground_eq_factoring_smaller_conclusion:
  assumes step: "eq_factoring P C"
  shows "C \<prec>\<^sub>c P"
  using step
proof (cases P C rule: eq_factoring.cases)
  case (eq_factoringI L\<^sub>1 t' t L\<^sub>2 P' t'')

  have "is_maximal L\<^sub>1 P"
    using eq_factoringI
    by simp

  then have "\<forall>K \<in># add_mset (Pos (Upair t t'')) P'. \<not> Pos (Upair t t') \<prec>\<^sub>l K"
    unfolding eq_factoringI is_maximal_def
    by auto

  then have "\<not> Pos (Upair t t') \<prec>\<^sub>l Pos (Upair t t'')"
    by simp

  then have "Pos (Upair t t'') \<preceq>\<^sub>l Pos (Upair t t')"
    by order

  then have "t'' \<preceq>\<^sub>t t'"
    unfolding reflclp_iff
    by (auto simp: less\<^sub>l_def multp_cancel_add_mset)

  have "C = add_mset (Neg (Upair t' t'')) (add_mset (Pos (Upair t t'')) P')"
    using eq_factoringI
    by argo

  moreover have "add_mset (Neg (Upair t' t'')) (add_mset (Pos (Upair t t'')) P') \<prec>\<^sub>c P"
    unfolding eq_factoringI less\<^sub>c_def
  proof (intro one_step_implies_multp[of "{#_#}" "{#_#}", simplified])

    have "t'' \<prec>\<^sub>t t"
      using \<open>t' \<prec>\<^sub>t t\<close> \<open>t'' \<preceq>\<^sub>t t'\<close>
      by order

    then have "multp (\<prec>\<^sub>t) {#t', t'', t', t''#} {#t, t'#}"
      using one_step_implies_multp[of _ _ _ "{#}", simplified]
      by (metis \<open>t' \<prec>\<^sub>t t\<close> diff_empty id_remove_1_mset_iff_notin insert_iff
          set_mset_add_mset_insert)

    then show "Neg (Upair t' t'') \<prec>\<^sub>l Pos (Upair t t')"
      by (simp add: less\<^sub>l_def)
  qed

  ultimately show ?thesis
    by argo
qed


subsection \<open>Redundancy Criterion\<close>

sublocale calculus_with_finitary_standard_redundancy where
  Inf = G_Inf and
  Bot = G_Bot and
  entails = G_entails and
  less = "(\<prec>\<^sub>c)"
  defines GRed_I = Red_I
proof unfold_locales

  show "\<And>\<iota>. \<iota> \<in> G_Inf \<Longrightarrow> prems_of \<iota> \<noteq> []"
    by (auto simp: G_Inf_def)
next
  fix \<iota>

  have "concl_of \<iota> \<prec>\<^sub>c main_prem_of \<iota>"
    if \<iota>_def: "\<iota> = Infer [P\<^sub>2, P\<^sub>1] C" and
      infer: "superposition P\<^sub>2 P\<^sub>1 C"
    for P\<^sub>2 P\<^sub>1 C
    unfolding \<iota>_def
    using infer
    using superposition_smaller_conclusion
    by simp

  moreover have "concl_of \<iota> \<prec>\<^sub>c main_prem_of \<iota>"
    if \<iota>_def: "\<iota> = Infer [P] C" and
      infer: "eq_resolution P C"
    for P C
    unfolding \<iota>_def
    using infer
    using ground_eq_resolution_smaller_conclusion
    by simp

  moreover have "concl_of \<iota> \<prec>\<^sub>c main_prem_of \<iota>"
    if \<iota>_def: "\<iota> = Infer [P] C" and
      infer: "eq_factoring P C"
    for P C
    unfolding \<iota>_def
    using infer
    using ground_eq_factoring_smaller_conclusion
    by simp

  ultimately show "\<iota> \<in> G_Inf \<Longrightarrow> concl_of \<iota> \<prec>\<^sub>c main_prem_of \<iota>"
    unfolding G_Inf_def
    by fast
qed

lemma redundant_infer_singleton:
  assumes "\<exists>D \<in> N. G_entails (insert D (set (side_prems_of \<iota>))) {concl_of \<iota>} \<and> D \<prec>\<^sub>c main_prem_of \<iota>"
  shows "redundant_infer N \<iota>"
proof-

  obtain D where D:
    "D \<in> N"
    "G_entails (insert D (set (side_prems_of \<iota>))) {concl_of \<iota>}"
    "D \<prec>\<^sub>c main_prem_of \<iota>"
    using assms
    by blast

  show ?thesis
    unfolding redundant_infer_def
    by (rule exI[of _ "{D}"]) (auto simp: D)
qed

end

text \<open>The selection function as a function of the literal order.\<close>

locale ground_superposition_calculus_select_by =
  ground_superposition_order where less\<^sub>t = less\<^sub>t and apply_context = apply_context +
  ground_superposition_calculus where
    less\<^sub>t = less\<^sub>t and apply_context = apply_context and select = "select_by (\<prec>\<^sub>l)"
  for
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't" and
    select_by :: "('t atom literal \<Rightarrow> 't atom literal \<Rightarrow> bool) \<Rightarrow> 't atom select"

end
