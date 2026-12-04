theory Superposition_Alternative_Rules
  imports Superposition
begin

context superposition_calculus
begin


subsubsection \<open>Alternative Specification of the Superposition Rule\<close>

text \<open>The eligibility conditions of the first premise as two implications, as in the ground
  calculus.\<close>

inductive superposition' ::
  "('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  superposition'I:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = \<P> (Upair c\<^sub>1\<langle>t\<^sub>1\<rangle> t\<^sub>1') \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset (\<P> (Upair (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2\<rangle> (t\<^sub>1' \<cdot>t \<rho>\<^sub>1))) (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      \<V>\<^sub>3 = \<V>\<^sub>3' \<cdot>\<V> \<mu> \<Longrightarrow>
      superposition' (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    if
      "\<P> \<in> {Pos, Neg}"
      "\<not> is_Var t\<^sub>1"
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<P> = Pos \<longrightarrow> select E = {#} \<and> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<P> = Neg \<longrightarrow>
        (select E = {#} \<and> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>) \<or>
         is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) ((select E) \<cdot> \<rho>\<^sub>1 \<odot> \<mu>))"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<not> (c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<not> (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu>)"
      "clause.is_welltyped \<V>\<^sub>1 E"
      "clause.is_welltyped \<V>\<^sub>2 D"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
      "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
      "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"

lemma superposition_eq_superposition': "superposition = superposition'"
proof (intro ext iffI)
  fix D E C
  assume "superposition D E C"

  then show "superposition' D E C"
  proof (cases rule: superposition.cases)
    case (superpositionI \<P> t\<^sub>1 \<rho>\<^sub>1 \<rho>\<^sub>2 E D \<V>\<^sub>3' \<mu> t\<^sub>2 l\<^sub>1 l\<^sub>2 c\<^sub>1 t\<^sub>1' t\<^sub>2' \<V>\<^sub>1 \<V>\<^sub>2 E' D' C \<V>\<^sub>3)

    show ?thesis
    proof (unfold superpositionI(1-3), rule superposition'I; (rule superpositionI)?)

      show "\<P> = Pos \<longrightarrow> select E = {#} \<and> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
        using superpositionI(11, 12)
        by blast
    next

      show
        "\<P> = Neg \<longrightarrow>
          (select E = {#} \<and> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>) \<or>
           is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) ((select E) \<cdot> \<rho>\<^sub>1 \<odot> \<mu>))"
        using superpositionI(13, 14)
        by blast
    qed
  qed
next
  fix D E C
  assume "superposition' D E C"

  then show "superposition D E C"
  proof (cases rule: superposition'.cases)
    case (superposition'I \<P> t\<^sub>1 \<rho>\<^sub>1 \<rho>\<^sub>2 E D \<V>\<^sub>3' \<mu> t\<^sub>2 l\<^sub>1 l\<^sub>2 c\<^sub>1 t\<^sub>1' t\<^sub>2' \<V>\<^sub>1 \<V>\<^sub>2 E' D' C \<V>\<^sub>3)

    show ?thesis
    proof (unfold superposition'I(1-3), rule superpositionI; (rule superposition'I)?)

      show
        "\<P> = Pos \<Longrightarrow> select E = {#}"
        "\<P> = Pos \<Longrightarrow> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
        "\<P> = Neg \<Longrightarrow> select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
        "\<P> = Neg \<Longrightarrow> select E \<noteq> {#} \<Longrightarrow>
          is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) ((select E) \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
        using superposition'I(11, 12) is_maximal_not_empty
        by auto
    qed
  qed
qed

text \<open>Superposition into a positive and into a negative literal.\<close>

inductive pos_superposition ::
  "('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  pos_superpositionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = c\<^sub>1\<langle>t\<^sub>1\<rangle> \<approx> t\<^sub>1' \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset ((c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2\<rangle> \<approx> (t\<^sub>1' \<cdot>t \<rho>\<^sub>1)) (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      \<V>\<^sub>3 = \<V>\<^sub>3' \<cdot>\<V> \<mu> \<Longrightarrow>
      pos_superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    if
      "\<not> is_Var t\<^sub>1"
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "select E = {#}"
      "is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<not> (c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<not> (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu>)"
      "clause.is_welltyped \<V>\<^sub>1 E"
      "clause.is_welltyped \<V>\<^sub>2 D"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
      "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
      "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"

lemma superposition_if_pos_superposition:
  assumes "pos_superposition D E C"
  shows "superposition D E C"
  using assms
proof (cases rule: pos_superposition.cases)
  case pos_superpositionI

  show ?thesis
    unfolding pos_superpositionI(1-3)
    by (intro superpositionI[where \<P> = Pos]; (rule pos_superpositionI)?) simp_all
qed

inductive neg_superposition ::
  "('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  neg_superpositionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = c\<^sub>1\<langle>t\<^sub>1\<rangle> !\<approx> t\<^sub>1' \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset ((c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2\<rangle> !\<approx> (t\<^sub>1' \<cdot>t \<rho>\<^sub>1)) (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      \<V>\<^sub>3 = \<V>\<^sub>3' \<cdot>\<V> \<mu> \<Longrightarrow>
      neg_superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    if
      "\<not> is_Var t\<^sub>1"
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select E \<noteq> {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) ((select E) \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<not> (c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<not> (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu>)"
      "clause.is_welltyped \<V>\<^sub>1 E"
      "clause.is_welltyped \<V>\<^sub>2 D"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
      "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
      "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"

lemma superposition_if_neg_superposition:
  assumes "neg_superposition E D C"
  shows "superposition E D C"
  using assms
proof (cases rule: neg_superposition.cases)
  case neg_superpositionI

  show ?thesis
    unfolding neg_superpositionI(1-3)
    by (intro superpositionI[where \<P> = Neg]; (rule neg_superpositionI)?) simp_all
qed

lemma superposition_iff_pos_or_neg:
  "superposition D E C \<longleftrightarrow> pos_superposition D E C \<or> neg_superposition D E C"
proof (rule iffI)
  assume "superposition D E C"

  then show "pos_superposition D E C \<or> neg_superposition D E C"
  proof (cases rule: superposition.cases)
    case (superpositionI \<P>)

    show ?thesis
    proof (cases "\<P> = Pos")
      case True

      have "pos_superposition D E C"
        unfolding superpositionI(1-3)
        by (intro pos_superpositionI; (rule superpositionI[unfolded True])?) simp_all

      then show ?thesis ..
    next
      case False

      then have "\<P> = Neg"
        using superpositionI(4)
        by blast

      have "neg_superposition D E C"
        unfolding superpositionI(1-3)
        by (intro neg_superpositionI; (rule superpositionI[unfolded \<open>\<P> = Neg\<close>])?) simp_all

      then show ?thesis ..
    qed
  qed
next
  assume "pos_superposition D E C \<or> neg_superposition D E C"

  then show "superposition D E C"
    using superposition_if_pos_superposition superposition_if_neg_superposition
    by blast
qed

end

end
