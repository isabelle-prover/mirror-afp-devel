theory Superposition_Ground_Degeneration
  imports Untyped_Superposition
begin


section \<open>Superposition on terms without variables\<close>

text \<open>Terms without variables are their own groundings, and their contexts are their own ground
  contexts. Every substitution leaves them unchanged, every unifiable pair of them is equal, and
  its typed IMGU is the identity. So a typed inference is an inference of the ground calculus
  whose premises are welltyped, and conversely. In particular, the ground inferences preserve
  welltypedness.\<close>

locale superposition_ground_degeneration =
  single_sorted_superposition_calculus where
    to_ground = id and from_ground = id and context_to_ground = id and
    context_from_ground = id and apply_ground_context = apply_context and ground_hole = hole and
    compose_ground_context = compose_context
begin

named_notation term_subst: base_subst

text \<open>The ground calculus has the same selection, and its order, the restriction of the term order
  to the ground terms, is the term order.\<close>

sublocale ground: ground_superposition_calculus_select_by where
  less\<^sub>t = "inv_imagep (\<prec>\<^sub>t) id"
  using
    term.order.restriction.wfp term.order.restriction.totalp
    term.order.restriction.less_context_compatible term.order.restriction.subterm_property
  unfolding inv_imagep_id
  by unfold_locales simp_all


subsection \<open>Terms without variables\<close>

sublocale "term": all_ground_typed_substitution where
  subst = base_subst and is_welltyped = term.is_welltyped
  using term.from_is_viewable[unfolded id_apply]
  by unfold_locales simp

sublocale_ext apply_context: vars_operation_all_ground
  via apply_context: grounding_operation, apply_context: vars_operation
  by unfold_locales

sublocale_ext atom: all_ground_substitution_action_lifting
  via atom: substitution_action_lifting
  by unfold_locales

sublocale_ext literal: all_ground_typed_substitution_lifting
  via literal: typed_substitution_lifting
  by unfold_locales

sublocale_ext clause: all_ground_typed_substitution_lifting
  via clause: typed_substitution_lifting
  by unfold_locales


subsection \<open>The rules\<close>

text \<open>Equality resolution and equality factoring keep the environment: their IMGU is the
  identity.\<close>

lemma eq_resolution_iff_ground_eq_resolution:
  "eq_resolution (\<V>, D) (\<V>, C) \<longleftrightarrow> ground.eq_resolution D C \<and> clause.is_welltyped \<V> D"
proof (intro iffI, (elim conjE)?)
  assume "eq_resolution (\<V>, D) (\<V>, C)"

  then show "ground.eq_resolution D C \<and> clause.is_welltyped \<V> D"
  proof (cases rule: eq_resolution.cases)
    case (eq_resolutionI \<mu> t t' l D')

    have t': "t' = t" and \<mu>: "\<mu> = id_subst"
      using eq_resolutionI(1)
      unfolding term.is_typed_imgu_two_iff_all_ground
      by simp_all

    have
      "select_by (\<prec>\<^sub>l) D = {#} \<and> is_maximal l D \<or>
        is_maximal l (select_by (\<prec>\<^sub>l) D)"
      using eq_resolutionI(2, 3)
      unfolding \<mu> literal.subst_id_subst clause.subst_id_subst
      by blast

    then have "ground.eq_resolution D C"
      using eq_resolutionI(5-7)
      unfolding t' \<mu> clause.subst_id_subst inv_imagep_id
      by (rule ground.eq_resolutionI[unfolded inv_imagep_id])

    then show ?thesis
      using eq_resolutionI(4)
      by blast
  qed
next
  assume "ground.eq_resolution D C \<and> clause.is_welltyped \<V> D"

  then have ground: "ground.eq_resolution D C" and D: "clause.is_welltyped \<V> D"
    by simp_all

  from ground show "eq_resolution (\<V>, D) (\<V>, C)"
  proof (cases rule: ground.eq_resolution.cases)
    case ground_eq_resolutionI: (eq_resolutionI L D' t)

    note ground_eq_resolutionI = ground_eq_resolutionI[unfolded inv_imagep_id]

    show ?thesis
    proof (rule eq_resolutionI[where \<mu> = id_subst and t' = t and l = L and D' = D'])

      show "term.is_typed_imgu \<V> id_subst {{t, t}}"
        unfolding term.is_typed_imgu_two_iff_all_ground
        by simp
    next

      show
        "select_by (\<prec>\<^sub>l) D = {#} \<Longrightarrow> is_maximal (L \<cdot>l id_subst) (D \<cdot> id_subst)"
        using ground_eq_resolutionI(1) is_maximal_not_empty[where b = "select_by (\<prec>\<^sub>l) D"]
        unfolding literal.subst_id_subst clause.subst_id_subst
        by blast
    next

      show
        "select_by (\<prec>\<^sub>l) D \<noteq> {#} \<Longrightarrow>
          is_maximal (L \<cdot>l id_subst) (select_by (\<prec>\<^sub>l) D \<cdot> id_subst)"
        using ground_eq_resolutionI(1)
        unfolding literal.subst_id_subst clause.subst_id_subst
        by blast
    next

      show "clause.is_welltyped \<V> D"
        by (rule D)
    next

      show "D = add_mset L D'" and "L = t !\<approx> t"
        by (rule ground_eq_resolutionI(2, 3))+
    next

      show "C = D' \<cdot> id_subst"
        unfolding clause.subst_id_subst
        by (rule ground_eq_resolutionI(4))
    next

      show "\<V> = \<V> \<cdot>\<V> id_subst"
        by (rule term.base.type_subst_env_id_subst[symmetric])
    qed
  qed
qed

lemma eq_factoring_iff_ground_eq_factoring:
  "eq_factoring (\<V>, D) (\<V>, C) \<longleftrightarrow> ground.eq_factoring D C \<and> clause.is_welltyped \<V> D"
proof (rule iffI)
  assume "eq_factoring (\<V>, D) (\<V>, C)"

  then show "ground.eq_factoring D C \<and> clause.is_welltyped \<V> D"
  proof (cases rule: eq_factoring.cases)
    case (eq_factoringI \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 t\<^sub>1' l\<^sub>2 D' t\<^sub>2')

    have t\<^sub>2: "t\<^sub>2 = t\<^sub>1" and \<mu>: "\<mu> = id_subst"
      using eq_factoringI(1)
      unfolding term.is_typed_imgu_two_iff_all_ground
      by simp_all

    have "t\<^sub>1' \<prec>\<^sub>t t\<^sub>1"
      using eq_factoringI(4) term.order.not_less_eq[of t\<^sub>1' t\<^sub>1] term.all_ground
      unfolding \<mu> term.subst_id_subst inv_imagep_id
      by blast

    moreover have "C = add_mset (t\<^sub>1' !\<approx> t\<^sub>2') (add_mset (t\<^sub>1 \<approx> t\<^sub>2') D')"
      using eq_factoringI(9)
      unfolding \<mu> clause.subst_id_subst
      by (simp add: add_mset_commute)

    ultimately have "ground.eq_factoring D C"
      using eq_factoringI(2, 3, 6-8)
      unfolding t\<^sub>2 \<mu> literal.subst_id_subst clause.subst_id_subst inv_imagep_id
      by (intro ground.eq_factoringI[unfolded inv_imagep_id])

    then show ?thesis
      using eq_factoringI(5)
      by blast
  qed
next
  assume "ground.eq_factoring D C \<and> clause.is_welltyped \<V> D"

  then have ground: "ground.eq_factoring D C" and D: "clause.is_welltyped \<V> D"
    by simp_all

  from ground show "eq_factoring (\<V>, D) (\<V>, C)"
  proof (cases rule: ground.eq_factoring.cases)
    case ground_eq_factoringI: (eq_factoringI L\<^sub>1 t' t L\<^sub>2 D' t'')

    note ground_eq_factoringI = ground_eq_factoringI[unfolded inv_imagep_id]

    show ?thesis
    proof (rule eq_factoringI[where \<mu> = id_subst and t\<^sub>1 = t and t\<^sub>2 = t and t\<^sub>1' = t' and
          t\<^sub>2' = t'' and l\<^sub>1 = L\<^sub>1 and l\<^sub>2 = L\<^sub>2 and D' = D'])

      show "term.is_typed_imgu \<V> id_subst {{t, t}}"
        unfolding term.is_typed_imgu_two_iff_all_ground
        by simp
    next

      show "\<not> t \<cdot>b id_subst \<preceq>\<^sub>t t' \<cdot>b id_subst"
        using ground_eq_factoringI(3)
        unfolding term.subst_id_subst
        by order
    next

      show "D = add_mset L\<^sub>1 (add_mset L\<^sub>2 D')" and "L\<^sub>1 = t \<approx> t'" and "L\<^sub>2 = t \<approx> t''"
        by (rule ground_eq_factoringI(4-6))+
    next

      show "C = add_mset (t \<approx> t'') (add_mset (t' !\<approx> t'') D') \<cdot> id_subst"
        using ground_eq_factoringI(7)
        unfolding clause.subst_id_subst
        by (simp add: add_mset_commute)
    next

      show "\<V> = \<V> \<cdot>\<V> id_subst"
        by (rule term.base.type_subst_env_id_subst[symmetric])
    qed (simp_all only: literal.subst_id_subst clause.subst_id_subst ground_eq_factoringI(1, 2) D)
  qed
qed

text \<open>A superposition may give its conclusion any environment: the renamings and the IMGU are the
  identity.\<close>

lemma superposition_iff_ground_superposition:
  "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C) \<longleftrightarrow>
    ground.superposition D E C \<and> clause.is_welltyped \<V>\<^sub>2 D \<and> clause.is_welltyped \<V>\<^sub>1 E"
proof (rule iffI)
  assume "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"

  then show
    "ground.superposition D E C \<and> clause.is_welltyped \<V>\<^sub>2 D \<and> clause.is_welltyped \<V>\<^sub>1 E"
  proof (cases "(\<V>\<^sub>2, D)" "(\<V>\<^sub>1, E)" "(\<V>\<^sub>3, C)" rule: superposition.cases)
    case (superpositionI \<P> t\<^sub>1 \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<mu> t\<^sub>2 l\<^sub>1 l\<^sub>2 c\<^sub>1 t\<^sub>1' t\<^sub>2' E' D')

    have t\<^sub>2: "t\<^sub>2 = t\<^sub>1"
      using superpositionI(6)
      unfolding term.is_typed_imgu_two_iff_all_ground term.subst_ground
      by simp

    have
      "\<P> = Pos \<and> select_by (\<prec>\<^sub>l) E = {#} \<and> is_strictly_maximal l\<^sub>1 E \<or>
        \<P> = Neg \<and> (select_by (\<prec>\<^sub>l) E = {#} \<and> is_maximal l\<^sub>1 E \<or>
          is_maximal l\<^sub>1 (select_by (\<prec>\<^sub>l) E))"
      using superpositionI(1, 8-11)
      unfolding clause.subst_ground
      unfolding literal.subst_ground
      by blast

    moreover have "D \<prec>\<^sub>c E"
      using superpositionI(7) clause.order.not_less_eq[of D E] clause.all_ground
      unfolding clause.subst_ground inv_imagep_id
      by blast

    moreover have "t\<^sub>1' \<prec>\<^sub>t c\<^sub>1\<langle>t\<^sub>1\<rangle>"
      using superpositionI(14) term.order.not_less_eq[of t\<^sub>1' "c\<^sub>1\<langle>t\<^sub>1\<rangle>"] term.all_ground
      unfolding term.subst_ground inv_imagep_id
      by blast

    moreover have "t\<^sub>2' \<prec>\<^sub>t t\<^sub>1"
      using superpositionI(15) term.order.not_less_eq[of t\<^sub>2' t\<^sub>1] term.all_ground
      unfolding t\<^sub>2 term.subst_ground inv_imagep_id
      by blast

    moreover have "C = add_mset (\<P> (Upair c\<^sub>1\<langle>t\<^sub>2'\<rangle> t\<^sub>1')) (E' + D')"
      using superpositionI(26)
      unfolding clause.subst_ground
      unfolding apply_context.left.subst_ground term.subst_ground .

    ultimately have "ground.superposition D E C"
      using superpositionI(1, 12, 13, 22-25)
      unfolding t\<^sub>2 clause.subst_ground
      unfolding literal.subst_ground inv_imagep_id
      by (intro ground.superpositionI[unfolded inv_imagep_id])

    then show ?thesis
      using superpositionI(16, 17)
      by blast
  qed
next
  assume "ground.superposition D E C \<and> clause.is_welltyped \<V>\<^sub>2 D \<and> clause.is_welltyped \<V>\<^sub>1 E"

  then have ground: "ground.superposition D E C" and
    D: "clause.is_welltyped \<V>\<^sub>2 D" and E: "clause.is_welltyped \<V>\<^sub>1 E"
    by simp_all

  from ground show "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
  proof (cases rule: ground.superposition.cases)
    case ground_superpositionI: (superpositionI \<P> L\<^sub>E L\<^sub>D u \<kappa> t t' E' D')

    note ground_superpositionI = ground_superpositionI[unfolded inv_imagep_id]

    show ?thesis
    proof (rule superpositionI[where \<P> = \<P> and t\<^sub>1 = t and t\<^sub>2 = t and \<rho>\<^sub>1 = id_subst and
          \<rho>\<^sub>2 = id_subst and \<mu> = id_subst and \<V>\<^sub>3' = \<V>\<^sub>3 and l\<^sub>1 = L\<^sub>E and l\<^sub>2 = L\<^sub>D and c\<^sub>1 = \<kappa> and
          t\<^sub>1' = u and t\<^sub>2' = t' and E' = E' and D' = D'])

      show "\<P> \<in> {Pos, Neg}"
        by (rule ground_superpositionI(1))
    next

      show "\<not> is_Var t"
        using term.all_ground
        by (simp add: term.base.view_is_ground_eq)
    next

      show "term.is_renaming id_subst" and "term.is_renaming id_subst"
        by (rule term.is_renaming_id_subst)+
    next

      show "clause.vars (E \<cdot> id_subst) \<inter> clause.vars (D \<cdot> id_subst) = {}"
        unfolding clause.vars_ground
        by simp
    next

      show "term.is_typed_imgu \<V>\<^sub>3 id_subst {{t \<cdot>b id_subst, t \<cdot>b id_subst}}"
        unfolding term.subst_ground term.is_typed_imgu_two_iff_all_ground
        by simp
    next

      show "\<not> E \<cdot> id_subst \<odot> id_subst \<preceq>\<^sub>c D \<cdot> id_subst \<odot> id_subst"
        using ground_superpositionI(2)
        unfolding clause.subst_ground
        by order
    next

      show
        "\<P> = Pos \<Longrightarrow> select_by (\<prec>\<^sub>l) E = {#}"
        "\<P> = Pos \<Longrightarrow>
          is_strictly_maximal (L\<^sub>E \<cdot>l id_subst \<odot> id_subst) (E \<cdot> id_subst \<odot> id_subst)"
        "\<P> = Neg \<Longrightarrow> select_by (\<prec>\<^sub>l) E = {#} \<Longrightarrow>
          is_maximal (L\<^sub>E \<cdot>l id_subst \<odot> id_subst) (E \<cdot> id_subst \<odot> id_subst)"
        "\<P> = Neg \<Longrightarrow> select_by (\<prec>\<^sub>l) E \<noteq> {#} \<Longrightarrow>
          is_maximal (L\<^sub>E \<cdot>l id_subst \<odot> id_subst)
            (select_by (\<prec>\<^sub>l) E \<cdot> id_subst \<odot> id_subst)"
        using ground_superpositionI(3) is_maximal_not_empty[where b = "select_by (\<prec>\<^sub>l) E"]
        unfolding clause.subst_ground
        unfolding literal.subst_ground
        by auto
    next

      show "select_by (\<prec>\<^sub>l) D = {#}"
        by (rule ground_superpositionI(4))
    next

      show "is_strictly_maximal (L\<^sub>D \<cdot>l id_subst \<odot> id_subst) (D \<cdot> id_subst \<odot> id_subst)"
        using ground_superpositionI(5)
        unfolding clause.subst_ground
        unfolding literal.subst_ground .
    next

      show "\<not> \<kappa>\<langle>t\<rangle> \<cdot>b id_subst \<odot> id_subst \<preceq>\<^sub>t u \<cdot>b id_subst \<odot> id_subst"
        using ground_superpositionI(6)
        unfolding term.subst_ground
        by order
    next

      show "\<not> t \<cdot>b id_subst \<odot> id_subst \<preceq>\<^sub>t t' \<cdot>b id_subst \<odot> id_subst"
        using ground_superpositionI(7)
        unfolding term.subst_ground
        by order
    next

      show "clause.is_welltyped \<V>\<^sub>1 E" and "clause.is_welltyped \<V>\<^sub>2 D"
        by (rule E D)+
    next

      show
        "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
          \<V>\<^sub>3 (atom.rename id_subst x) = \<V>\<^sub>1 x \<cdot>\<tau>? id_subst"
        "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
          \<V>\<^sub>3 (atom.rename id_subst x) = \<V>\<^sub>2 x \<cdot>\<tau>? id_subst"
        unfolding clause.vars_ground term.base.dependency_closure_empty
        by simp_all
    next

      show "\<V>\<^sub>1 \<turnstile> id_subst : \<V>\<^sub>3 on E"
        and "\<V>\<^sub>2 \<turnstile> id_subst : \<V>\<^sub>3 on D"
        by (rule clause.type_preserving_on_dependencies_ground)+
    next

      show
        "E = add_mset L\<^sub>E E'" "D = add_mset L\<^sub>D D'" "L\<^sub>E = \<P> (Upair \<kappa>\<langle>t\<rangle> u)"
        "L\<^sub>D = t \<approx> t'"
        by (rule ground_superpositionI(8-11))+
    next

      show
        "C = add_mset (\<P> (Upair (\<kappa> \<cdot>t\<^sub>c id_subst)\<langle>t' \<cdot>b id_subst\<rangle> (u \<cdot>b id_subst)))
          (E' \<cdot> id_subst + D' \<cdot> id_subst) \<cdot> id_subst"
        using ground_superpositionI(12)
        unfolding clause.subst_ground
        unfolding apply_context.left.subst_ground term.subst_ground .
    next

      show "\<V>\<^sub>3 = \<V>\<^sub>3 \<cdot>\<V> id_subst"
        by simp
    qed
  qed
qed


subsection \<open>Preservation of welltypedness\<close>

text \<open>The ground inferences preserve welltypedness, because the typed inferences do.\<close>

lemma ground_eq_resolution_preserves_typing:
  assumes "ground.eq_resolution D C" "clause.is_welltyped \<V> D"
  shows "clause.is_welltyped \<V> C"
  using eq_resolution_preserves_typing[of \<V> D \<V> C] assms
  unfolding eq_resolution_iff_ground_eq_resolution
  by blast

lemma ground_eq_factoring_preserves_typing:
  assumes "ground.eq_factoring D C" "clause.is_welltyped \<V> D"
  shows "clause.is_welltyped \<V> C"
  using eq_factoring_preserves_typing[of \<V> D \<V> C] assms
  unfolding eq_factoring_iff_ground_eq_factoring
  by blast

lemma ground_superposition_preserves_typing:
  assumes
    "ground.superposition D E C" "clause.is_welltyped \<V> D" "clause.is_welltyped \<V> E"
  shows "clause.is_welltyped \<V> C"
  using superposition_preserves_typing[of \<V> D \<V> E \<V> C] assms
  unfolding superposition_iff_ground_superposition
  by blast

end


section \<open>Untyped superposition on terms without variables\<close>

text \<open>On untyped terms without variables, the untyped rules are the ground rules.\<close>

locale_ext untyped_superposition_ground_degeneration =
  superposition_ground_degeneration +
  untyped_superposition_calculus
  via single_sorted_superposition_calculus
begin

lemma eq_resolution_degeneration: "untyped_eq_resolution D C \<longleftrightarrow> ground.eq_resolution D C"
  using
    eq_resolution_iff_ground_eq_resolution[of "\<V>!" D C]
    clause_is_welltyped_the_type_env[of D]
  unfolding eq_resolution_the_type_env_iff
  by blast

lemma eq_factoring_degeneration: "untyped_eq_factoring D C \<longleftrightarrow> ground.eq_factoring D C"
  using
    eq_factoring_iff_ground_eq_factoring[of "\<V>!" D C]
    clause_is_welltyped_the_type_env[of D]
  unfolding eq_factoring_the_type_env_iff
  by blast

lemma superposition_degeneration: "untyped_superposition D E C \<longleftrightarrow> ground.superposition D E C"
  using
    superposition_iff_ground_superposition[of "\<V>!" D "\<V>!" E "\<V>!" C]
    clause_is_welltyped_the_type_env[of D] clause_is_welltyped_the_type_env[of E]
  unfolding superposition_the_type_env_iff
  by blast

end

end
