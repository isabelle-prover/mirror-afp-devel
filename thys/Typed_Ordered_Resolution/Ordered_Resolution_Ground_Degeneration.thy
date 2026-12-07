theory Ordered_Resolution_Ground_Degeneration
  imports Untyped_Ordered_Resolution
begin


section \<open>Ordered resolution on terms without variables\<close>

text \<open>Terms without variables are their own groundings. Every substitution leaves them unchanged,
  every unifiable pair of them is equal, and its typed IMGU is the identity. So a typed inference
  is an inference of the ground calculus whose premises are welltyped, and conversely. In
  particular, the ground inferences preserve welltypedness.\<close>

locale ordered_resolution_ground_degeneration =
  single_sorted_ordered_resolution_calculus where to_ground = id and from_ground = id
begin

named_notation term_subst: base_subst

text \<open>The ground calculus has the same order and the same selection.\<close>

sublocale ground: ground_ordered_resolution_calculus_select_by where less\<^sub>t = "(\<prec>\<^sub>t)"
  using term.order.restriction.wfp term.order.restriction.totalp
  unfolding inv_imagep_id
  by unfold_locales simp_all


subsection \<open>Terms without variables\<close>

sublocale "term": all_ground_typed_substitution where
  subst = base_subst and is_welltyped = term.is_welltyped
  using term.from_is_viewable[unfolded id_apply]
  by unfold_locales simp

sublocale_ext literal: all_ground_typed_substitution_lifting
  via literal: typed_substitution_lifting
  by unfold_locales

sublocale_ext clause: all_ground_typed_substitution_lifting
  via clause: typed_substitution_lifting
  by unfold_locales


subsection \<open>The rules\<close>

text \<open>Factoring keeps the environment: its IMGU is the identity.\<close>

lemma factoring_iff_ground_factoring:
  "factoring (\<V>, D) (\<V>, C) \<longleftrightarrow> ground.factoring D C \<and> clause.is_welltyped \<V> D"
proof (rule iffI)
  assume "factoring (\<V>, D) (\<V>, C)"

  then show "ground.factoring D C \<and> clause.is_welltyped \<V> D"
  proof (cases rule: factoring.cases)
    case (factoringI \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 l\<^sub>2 D')

    have t\<^sub>2: "t\<^sub>2 = t\<^sub>1" and \<mu>: "\<mu> = id_subst"
      using factoringI(1)
      unfolding term.is_typed_imgu_two_iff_all_ground
      by simp_all

    have "ground.factoring D C"
      using factoringI(2, 3, 5-8)
      unfolding t\<^sub>2 \<mu> literal.subst_id_subst clause.subst_id_subst
      by (intro ground.factoringI) simp_all

    then show ?thesis
      using factoringI(4)
      by blast
  qed
next
  assume "ground.factoring D C \<and> clause.is_welltyped \<V> D"

  then have ground: "ground.factoring D C" and D: "clause.is_welltyped \<V> D"
    by simp_all

  from ground show "factoring (\<V>, D) (\<V>, C)"
  proof (cases rule: ground.factoring.cases)
    case ground_factoringI: (factoringI L D' t)

    show ?thesis
    proof (rule factoringI[where \<mu> = id_subst and t\<^sub>1 = t and t\<^sub>2 = t and l\<^sub>1 = L and l\<^sub>2 = L and
          D' = D'])

      show "term.is_typed_imgu \<V> id_subst {{t, t}}"
        unfolding term.is_typed_imgu_two_iff_all_ground
        by simp
    next

      show "D = add_mset L (add_mset L D')" and "L = Pos t" and "L = Pos t"
        by (rule ground_factoringI(3, 4, 4))+
    next

      show "C = add_mset L D' \<cdot> id_subst"
        unfolding clause.subst_id_subst
        by (rule ground_factoringI(5))
    next

      show "\<V> = \<V> \<cdot>\<V> id_subst"
        by (rule term.base.type_subst_env_id_subst[symmetric])
    qed (simp_all only: literal.subst_id_subst clause.subst_id_subst ground_factoringI(1, 2) D)
  qed
qed

text \<open>A resolution may give its conclusion any environment: the renamings and the IMGU are the
  identity.\<close>

lemma resolution_iff_ground_resolution:
  "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C) \<longleftrightarrow>
    ground.resolution D E C \<and> clause.is_welltyped \<V>\<^sub>2 D \<and> clause.is_welltyped \<V>\<^sub>1 E"
proof (rule iffI)
  assume "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"

  then show
    "ground.resolution D E C \<and> clause.is_welltyped \<V>\<^sub>2 D \<and> clause.is_welltyped \<V>\<^sub>1 E"
  proof (cases "(\<V>\<^sub>2, D)" "(\<V>\<^sub>1, E)" "(\<V>\<^sub>3, C)" rule: resolution.cases)
    case (resolutionI \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 l\<^sub>2 E' D')

    have t\<^sub>2: "t\<^sub>2 = t\<^sub>1"
      using resolutionI(4)
      unfolding term.is_typed_imgu_two_iff_all_ground term.subst_ground
      by simp

    have
      "select_by (\<prec>\<^sub>l) E = {#} \<and> is_maximal l\<^sub>1 E \<or>
        is_maximal l\<^sub>1 (select_by (\<prec>\<^sub>l) E)"
      using resolutionI(6, 7)
      unfolding clause.subst_ground
      unfolding literal.subst_ground
      by blast

    moreover have "D \<prec>\<^sub>c E"
      using resolutionI(5)
      unfolding clause.subst_ground
      by order

    moreover have "C = E' + D'"
      using resolutionI(20)
      unfolding clause.subst_ground .

    ultimately have "ground.resolution D E C"
      using resolutionI(8, 9, 16-19)
      unfolding t\<^sub>2 clause.subst_ground
      unfolding literal.subst_ground
      by (intro ground.resolutionI)

    then show ?thesis
      using resolutionI(10, 11)
      by blast
  qed
next
  assume "ground.resolution D E C \<and> clause.is_welltyped \<V>\<^sub>2 D \<and> clause.is_welltyped \<V>\<^sub>1 E"

  then have ground: "ground.resolution D E C" and
    D: "clause.is_welltyped \<V>\<^sub>2 D" and E: "clause.is_welltyped \<V>\<^sub>1 E"
    by simp_all

  from ground show "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
  proof (cases rule: ground.resolution.cases)
    case ground_resolutionI: (resolutionI L\<^sub>E L\<^sub>D E' D' t)

    show ?thesis
    proof (rule resolutionI[where t\<^sub>1 = t and t\<^sub>2 = t and \<rho>\<^sub>1 = id_subst and \<rho>\<^sub>2 = id_subst and
          \<mu> = id_subst and \<V>\<^sub>3' = \<V>\<^sub>3 and l\<^sub>1 = L\<^sub>E and l\<^sub>2 = L\<^sub>D and E' = E' and D' = D'])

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
        using ground_resolutionI(1)
        unfolding clause.subst_ground
        by order
    next

      show
        "select_by (\<prec>\<^sub>l) E = {#} \<Longrightarrow>
          is_maximal (L\<^sub>E \<cdot>l id_subst \<odot> id_subst) (E \<cdot> id_subst \<odot> id_subst)"
        "select_by (\<prec>\<^sub>l) E \<noteq> {#} \<Longrightarrow>
          is_maximal (L\<^sub>E \<cdot>l id_subst \<odot> id_subst)
            (select_by (\<prec>\<^sub>l) E \<cdot> id_subst \<odot> id_subst)"
        using ground_resolutionI(2) is_maximal_not_empty[where b = "select_by (\<prec>\<^sub>l) E"]
        unfolding clause.subst_ground
        unfolding literal.subst_ground
        by auto
    next

      show "select_by (\<prec>\<^sub>l) D = {#}"
        by (rule ground_resolutionI(3))
    next

      show "is_strictly_maximal (L\<^sub>D \<cdot>l id_subst \<odot> id_subst) (D \<cdot> id_subst \<odot> id_subst)"
        using ground_resolutionI(4)
        unfolding clause.subst_ground
        unfolding literal.subst_ground .
    next

      show "clause.is_welltyped \<V>\<^sub>1 E" and "clause.is_welltyped \<V>\<^sub>2 D"
        by (rule E D)+
    next

      show
        "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
          \<V>\<^sub>3 (term.rename id_subst x) = \<V>\<^sub>1 x \<cdot>\<tau>? id_subst"
        "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
          \<V>\<^sub>3 (term.rename id_subst x) = \<V>\<^sub>2 x \<cdot>\<tau>? id_subst"
        unfolding clause.vars_ground term.base.dependency_closure_empty
        by simp_all
    next

      show "\<V>\<^sub>1 \<turnstile> id_subst : \<V>\<^sub>3 on E"
        and "\<V>\<^sub>2 \<turnstile> id_subst : \<V>\<^sub>3 on D"
        by (rule clause.type_preserving_on_dependencies_ground)+
    next

      show "E = add_mset L\<^sub>E E'" and "D = add_mset L\<^sub>D D'" and "L\<^sub>E = Neg t" and "L\<^sub>D = Pos t"
        by (rule ground_resolutionI(5-8))+
    next

      show "C = (E' \<cdot> id_subst + D' \<cdot> id_subst) \<cdot> id_subst"
        using ground_resolutionI(9)
        unfolding clause.subst_ground .
    next

      show "\<V>\<^sub>3 = \<V>\<^sub>3 \<cdot>\<V> id_subst"
        by simp
    qed
  qed
qed


subsection \<open>Preservation of welltypedness\<close>

text \<open>The ground inferences preserve welltypedness, because the typed inferences do.\<close>

lemma ground_factoring_preserves_typing:
  assumes "ground.factoring D C" "clause.is_welltyped \<V> D"
  shows "clause.is_welltyped \<V> C"
  using factoring_preserves_typing[of \<V> D \<V> C] assms
  unfolding factoring_iff_ground_factoring
  by blast

lemma ground_resolution_preserves_typing:
  assumes "ground.resolution D E C" "clause.is_welltyped \<V> D" "clause.is_welltyped \<V> E"
  shows "clause.is_welltyped \<V> C"
  using resolution_preserves_typing[of \<V> D \<V> E \<V> C] assms
  unfolding resolution_iff_ground_resolution
  by blast

end


section \<open>Untyped ordered resolution on terms without variables\<close>

text \<open>On untyped terms without variables, the untyped rules are the ground rules.\<close>

locale untyped_ordered_resolution_ground_degeneration =
  ordered_resolution_ground_degeneration +
  untyped_ordered_resolution_calculus where to_ground = id and from_ground = id
begin

lemma factoring_degeneration: "untyped_factoring D C \<longleftrightarrow> ground.factoring D C"
  using
    factoring_iff_ground_factoring[of "\<V>!" D C]
    clause_is_welltyped_the_type_env[of D]
  unfolding factoring_the_type_env_iff
  by blast

lemma resolution_degeneration: "untyped_resolution D E C \<longleftrightarrow> ground.resolution D E C"
  using
    resolution_iff_ground_resolution[of "\<V>!" D "\<V>!" E "\<V>!" C]
    clause_is_welltyped_the_type_env[of D] clause_is_welltyped_the_type_env[of E]
  unfolding resolution_the_type_env_iff
  by blast

end

end
