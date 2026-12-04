theory Ordered_Resolution_Completeness
  imports
    Grounded_Ordered_Resolution
    Ordered_Resolution_Welltypedness_Preservation
    Ground_Ordered_Resolution_Soundness
    Ground_Ordered_Resolution_Completeness
begin


section \<open>Completeness\<close>

context grounded_ordered_resolution_calculus
begin


subsection \<open>Liftings\<close>

lemma factoring_lifting:
  assumes
    ground_factoring: "ground.factoring (clause.to_ground (D \<cdot> \<gamma>)) C\<^sub>G" and
    \<gamma>: "clause.is_typed_ground_instance \<V> D \<gamma>" and
    select: "select\<^sub>G (clause.to_ground (D \<cdot> \<gamma>)) = clause.to_ground (select D \<cdot> \<gamma>)"
  obtains C \<V>' where
    "factoring (\<V>, D) (\<V>', C)"
    "Infer [clause.to_ground (D \<cdot> \<gamma>)] C\<^sub>G \<in> inference_ground_instances (Infer [(\<V>, D)] (\<V>', C))"
  using ground_factoring
proof (cases rule: ground.factoring.cases)
  case ground_factoringI: (factoringI L\<^sub>G D\<^sub>G' t\<^sub>G)

  note D_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>] and
    D_grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>]

  obtain l\<^sub>1 where
    l\<^sub>1_in_D: "l\<^sub>1 \<in># D" and
    l\<^sub>1_\<gamma>: "l\<^sub>1 \<cdot>l \<gamma> = literal.from_ground L\<^sub>G" and
    l\<^sub>1_maximal: "is_maximal (l\<^sub>1 \<cdot>l \<gamma>) (D \<cdot> \<gamma>)"
    using clause.order.obtain_maximal_in_grounding[OF D_grounding ground_factoringI(2)] .

  obtain D'' where D_l\<^sub>1: "D = add_mset l\<^sub>1 D''"
    using multi_member_split[OF l\<^sub>1_in_D]
    by blast

  have "clause.is_ground (D'' \<cdot> \<gamma>)" and "clause.to_ground (D'' \<cdot> \<gamma>) = add_mset L\<^sub>G D\<^sub>G'"
    using D_grounding ground_factoringI(3) l\<^sub>1_\<gamma>
    unfolding D_l\<^sub>1
    by simp_all

  then obtain l\<^sub>2 D' where
    D'': "D'' = add_mset l\<^sub>2 D'" and
    l\<^sub>2_\<gamma>: "l\<^sub>2 \<cdot>l \<gamma> = literal.from_ground L\<^sub>G" and
    D'_\<gamma>: "clause.to_ground (D' \<cdot> \<gamma>) = D\<^sub>G'"
    by (rule clause.obtain_from_to_ground_add_mset)

  have D: "D = add_mset l\<^sub>1 (add_mset l\<^sub>2 D')"
    unfolding D_l\<^sub>1 D'' ..

  obtain t\<^sub>1 where l\<^sub>1: "l\<^sub>1 = Pos t\<^sub>1" and t\<^sub>1_\<gamma>: "t\<^sub>1 \<cdot>t \<gamma> = from_ground t\<^sub>G"
  proof -

    have "l\<^sub>1 \<cdot>l \<gamma> = Pos (from_ground t\<^sub>G)"
      using l\<^sub>1_\<gamma>
      unfolding ground_factoringI(4)
      by simp

    then show thesis
      using that literal.obtain_from_pos_literal_subst
      by metis
  qed

  obtain t\<^sub>2 where l\<^sub>2: "l\<^sub>2 = Pos t\<^sub>2" and t\<^sub>2_\<gamma>: "t\<^sub>2 \<cdot>t \<gamma> = from_ground t\<^sub>G"
  proof -

    have "l\<^sub>2 \<cdot>l \<gamma> = Pos (from_ground t\<^sub>G)"
      using l\<^sub>2_\<gamma>
      unfolding ground_factoringI(4)
      by simp

    then show thesis
      using that literal.obtain_from_pos_literal_subst
      by metis
  qed

  obtain \<mu> where
    \<mu>: "term.is_typed_imgu \<V> \<mu> {{t\<^sub>1, t\<^sub>2}}" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>" and
    range_vars: "term.range_vars \<mu> \<subseteq> term.base.dependency_closure \<V> (clause.vars D)"
  proof (rule term.obtain_absorbed_typed_imgu[OF clause.is_typed_ground_instanceD(3, 4)[OF \<gamma>]])

    show "vars t\<^sub>1 \<union> vars t\<^sub>2 \<subseteq> clause.vars D"
      unfolding D l\<^sub>1 l\<^sub>2
      by auto

    show "term.is_welltyped \<V> t\<^sub>1" "term.is_welltyped \<V> t\<^sub>2"
      using D_welltyped
      unfolding D l\<^sub>1 l\<^sub>2
      by auto

    show "t\<^sub>1 \<cdot>t \<gamma> = t\<^sub>2 \<cdot>t \<gamma>"
      unfolding t\<^sub>1_\<gamma> t\<^sub>2_\<gamma> ..
  qed

  let ?C = "add_mset l\<^sub>1 D'"

  have factoring: "factoring (\<V>, D) (\<V> \<cdot>\<V> \<mu>, ?C \<cdot> \<mu>)"
  proof (rule factoringI[OF \<mu> _ _ D_welltyped D l\<^sub>1 l\<^sub>2 refl refl])

    show "select D = {#}"
      using ground_factoringI(1)
      unfolding select
      by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

    show "is_maximal (l\<^sub>1 \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      using clause.order.is_maximal_subst_if_grounding_is_maximal[OF l\<^sub>1_in_D D_grounding
          l\<^sub>1_maximal \<mu>_\<gamma>] .
  qed

  have C\<^sub>G: "C\<^sub>G = clause.to_ground (?C \<cdot> \<gamma>)"
    using ground_factoringI(5) D'_\<gamma> l\<^sub>1_\<gamma>
    by simp

  have C: "clause.vars ?C \<subseteq> clause.vars D"
    unfolding D
    by auto

  note inference_ground_instance =
    imgu_inference_ground_instance[OF
      \<gamma> \<mu>_\<gamma> range_vars C factoring_preserves_typing[OF factoring]]

  then show thesis
    unfolding C\<^sub>G
    by (rule that[OF factoring, unfolded C\<^sub>G])
qed

lemma resolution_lifting:
  assumes
    ground_resolution:
      "ground.resolution (clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)) (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) C\<^sub>G" and
    \<rho>\<^sub>1: "term.is_renaming \<rho>\<^sub>1" and
    \<rho>\<^sub>2: "term.is_renaming \<rho>\<^sub>2" and
    rename_apart: "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}" and
    E_welltyped: "clause.is_welltyped \<V>\<^sub>1 E" and
    D_welltyped: "clause.is_welltyped \<V>\<^sub>2 D" and
    \<V>\<^sub>1_\<V>\<^sub>3: "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
      \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1" and
    \<V>\<^sub>2_\<V>\<^sub>3: "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
      \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2" and
    \<rho>\<^sub>1_type_preserving: "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E" and
    \<rho>\<^sub>2_type_preserving: "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D" and
    \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2) \<gamma>" and
    select_E: "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) =
      clause.to_ground (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
    select_D: "select\<^sub>G (clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)) = clause.to_ground (select D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
  obtains C \<V>\<^sub>3 where
    "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    "Infer [clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)] C\<^sub>G \<in>
      inference_ground_instances (Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C))"
  using ground_resolution
proof (cases rule: ground.resolution.cases)
  case ground_resolutionI: (resolutionI L\<^sub>E L\<^sub>D E\<^sub>G' D\<^sub>G' t)

  note welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>] and
    grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>]

  have E_grounding: "clause.is_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
    D_grounding: "clause.is_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
    using grounding
    by simp_all

  obtain l\<^sub>2 where
    l\<^sub>2_in_D: "l\<^sub>2 \<in># D" and
    l\<^sub>2_\<gamma>: "l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<cdot>l \<gamma> = literal.from_ground L\<^sub>D" and
    l\<^sub>2_strictly_maximal: "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<cdot>l \<gamma>) (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
    using
      clause.order.obtain_strictly_maximal_in_grounding[of D "\<rho>\<^sub>2 \<odot> \<gamma>",
        unfolded clause.subst_comp_subst literal.subst_comp_subst, OF D_grounding
        ground_resolutionI(4)] .

  obtain D' where D: "D = add_mset l\<^sub>2 D'"
    using multi_member_split[OF l\<^sub>2_in_D]
    by blast

  obtain t\<^sub>2 where l\<^sub>2: "l\<^sub>2 = Pos t\<^sub>2" and t\<^sub>2_\<gamma>: "t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<gamma> = from_ground t"
  proof -

    have "l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<gamma> = Pos (from_ground t)"
      using l\<^sub>2_\<gamma>
      unfolding ground_resolutionI(8) literal.subst_comp_subst
      by simp

    then show thesis
      using that literal.obtain_from_pos_literal_subst
      by metis
  qed

  have select_E_empty: "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) = {#} \<longleftrightarrow> select E = {#}"
    unfolding select_E
    by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

  obtain l\<^sub>1 where
    l\<^sub>1_in_E: "l\<^sub>1 \<in># E" and
    l\<^sub>1_\<gamma>: "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma> = literal.from_ground L\<^sub>E" and
    l\<^sub>1_eligible:
      "select E = {#} \<and> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>) \<or>
        select E \<noteq> {#} \<and> l\<^sub>1 \<in># select E \<and> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
    using ground_resolutionI(2)
  proof (elim disjE conjE)
    assume
      "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) = {#}"
      "ground.is_maximal L\<^sub>E (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>))"

    then show thesis
      using
        that select_E_empty
        clause.order.obtain_maximal_in_grounding[
          of E "\<rho>\<^sub>1 \<odot> \<gamma>", unfolded clause.subst_comp_subst literal.subst_comp_subst, OF E_grounding]
      by blast
  next
    assume L\<^sub>E: "ground.is_maximal L\<^sub>E (select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)))"

    have select_E_not_empty: "select E \<noteq> {#}"
      using ground.is_maximal_not_empty[OF L\<^sub>E] select_E_empty
      by blast

    have select_E_grounding: "clause.is_ground (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
      using select_ground_subst[of E "\<rho>\<^sub>1 \<odot> \<gamma>"] E_grounding
      unfolding clause.subst_comp_subst .

    obtain l where
      l: "l \<in># select E" and
      l_\<gamma>: "l \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma> = literal.from_ground L\<^sub>E" and
      l_maximal: "is_maximal (l \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
      using
        clause.order.obtain_maximal_in_grounding[of "select E" "\<rho>\<^sub>1 \<odot> \<gamma>",
          unfolded clause.subst_comp_subst literal.subst_comp_subst,
          OF select_E_grounding L\<^sub>E[unfolded select_E]] .

    show thesis
      using that[OF mset_subset_eqD[OF select_subset l] l_\<gamma>] select_E_not_empty l l_maximal
      by blast
  qed

  obtain E' where E: "E = add_mset l\<^sub>1 E'"
    using multi_member_split[OF l\<^sub>1_in_E]
    by blast

  obtain t\<^sub>1 where l\<^sub>1: "l\<^sub>1 = Neg t\<^sub>1" and t\<^sub>1_\<gamma>: "t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma> = from_ground t"
  proof -

    have "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<gamma> = Neg (from_ground t)"
      using l\<^sub>1_\<gamma>
      unfolding ground_resolutionI(7) literal.subst_comp_subst
      by simp

    then show thesis
      using that literal.obtain_from_neg_literal_subst
      by metis
  qed

  have \<rho>_\<mu>_\<gamma>: "\<And>\<rho> \<mu>. \<mu> \<odot> \<gamma> = \<gamma> \<Longrightarrow> \<rho> \<odot> \<mu> \<odot> \<gamma> = \<rho> \<odot> \<gamma>"
    by (simp add: term.assoc)

  obtain \<mu> where
    \<mu>: "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>" and
    range_vars: "term.range_vars \<mu> \<subseteq> term.base.dependency_closure \<V>\<^sub>3'
      (clause.vars (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2))"
  proof (rule term.obtain_absorbed_typed_imgu[OF clause.is_typed_ground_instanceD(3, 4)[OF \<gamma>]])

    show "vars (t\<^sub>1 \<cdot>t \<rho>\<^sub>1) \<union> vars (t\<^sub>2 \<cdot>t \<rho>\<^sub>2) \<subseteq> clause.vars (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2)"
      unfolding E D l\<^sub>1 l\<^sub>2
      by auto

    show "term.is_welltyped \<V>\<^sub>3' (t\<^sub>1 \<cdot>t \<rho>\<^sub>1)" "term.is_welltyped \<V>\<^sub>3' (t\<^sub>2 \<cdot>t \<rho>\<^sub>2)"
      using welltyped
      unfolding E D l\<^sub>1 l\<^sub>2
      by auto

    show "t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<cdot>t \<gamma> = t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<cdot>t \<gamma>"
      using t\<^sub>1_\<gamma> t\<^sub>2_\<gamma>
      unfolding term.subst_comp_subst
      by argo
  qed

  note absorbed = clause.subst_comp_subst[symmetric] \<rho>_\<mu>_\<gamma>[OF \<mu>_\<gamma>]

  let ?C = "E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2"

  have resolution: "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3' \<cdot>\<V> \<mu>, ?C \<cdot> \<mu>)"
  proof (rule resolutionI[OF \<rho>\<^sub>1 \<rho>\<^sub>2 rename_apart \<mu> _ _ _ _ _ E_welltyped
    D_welltyped \<V>\<^sub>1_\<V>\<^sub>3 \<V>\<^sub>2_\<V>\<^sub>3
          \<rho>\<^sub>1_type_preserving \<rho>\<^sub>2_type_preserving E D l\<^sub>1 l\<^sub>2 refl refl])

    show "\<not> E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>"
    proof (rule clause.order.ground_less_not_less_eq[of _ \<gamma>])

      show
        "clause.is_ground (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu> \<cdot> \<gamma>)" "clause.is_ground (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<cdot> \<gamma>)"
        "D \<cdot> \<rho>\<^sub>2 \<odot> \<mu> \<cdot> \<gamma> \<prec>\<^sub>c E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<cdot> \<gamma>"
        using D_grounding E_grounding ground_resolutionI(1)
        unfolding absorbed
        by simp_all
    qed

    have l\<^sub>1_in_E_\<rho>\<^sub>1: "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<in># E \<cdot> \<rho>\<^sub>1"
      using l\<^sub>1_in_E clause.subst_in_to_set_subst
      by blast

    show "select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      using
        l\<^sub>1_eligible
        clause.order.is_maximal_subst_if_grounding_is_maximal[OF l\<^sub>1_in_E_\<rho>\<^sub>1 E_grounding _ \<mu>_\<gamma>]
      unfolding clause.subst_comp_subst literal.subst_comp_subst
      by blast

    show "select E \<noteq> {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (select E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
    proof -
      assume "select E \<noteq> {#}"

      then have
        "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<in># select E \<cdot> \<rho>\<^sub>1"
        "is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
        using l\<^sub>1_eligible clause.subst_in_to_set_subst
        by blast+

      then show ?thesis
        using
          clause.order.is_maximal_subst_if_grounding_is_maximal[OF _
            select_ground_subst[of
              E "\<rho>\<^sub>1 \<odot> \<gamma>", unfolded clause.subst_comp_subst, OF E_grounding] _ \<mu>_\<gamma>]
        unfolding clause.subst_comp_subst literal.subst_comp_subst
        by blast
    qed

    show "select D = {#}"
      using ground_resolutionI(3)
      unfolding select_D
      by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

    show "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      using
        clause.order.is_strictly_maximal_subst_if_grounding_is_strictly_maximal[OF
          clause.subst_in_to_set_subst[OF l\<^sub>2_in_D] D_grounding l\<^sub>2_strictly_maximal \<mu>_\<gamma>]
      unfolding clause.subst_comp_subst literal.subst_comp_subst .
  qed

  have E'_\<gamma>: "clause.to_ground (E' \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>) = E\<^sub>G'"
    using ground_resolutionI(5) l\<^sub>1_\<gamma>
    unfolding E
    by simp

  have D'_\<gamma>: "clause.to_ground (D' \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>) = D\<^sub>G'"
    using ground_resolutionI(6) l\<^sub>2_\<gamma>
    unfolding D
    by simp

  have C\<^sub>G: "C\<^sub>G = clause.to_ground (?C \<cdot> \<mu> \<cdot> \<gamma>)"
    using ground_resolutionI(9) E'_\<gamma> D'_\<gamma>
    unfolding clause.subst_comp_subst[symmetric] \<mu>_\<gamma>
    by simp

  have C_vars: "clause.vars ?C \<subseteq> clause.vars (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2)"
    unfolding E D
    by auto

  have C: "clause.is_typed_ground_instance (\<V>\<^sub>3' \<cdot>\<V> \<mu>) (?C \<cdot> \<mu>) \<gamma>"
    using
      clause.is_typed_ground_instance_imgu[OF
        \<gamma> \<mu>_\<gamma> range_vars C_vars resolution_preserves_typing[OF resolution]] .

  show thesis
    using
      that[OF resolution]
      two_premise_inference_ground_instance[OF \<rho>\<^sub>1 \<rho>\<^sub>2 rename_apart D_grounding E_grounding C]
    unfolding C\<^sub>G
    by blast
qed


subsection \<open>Ground instances\<close>

context
  fixes \<iota>\<^sub>G N
  assumes
    subst_stability: "subst_stability_on N" and
    \<iota>\<^sub>G_Inf_from: "\<iota>\<^sub>G \<in> ground.Inf_from_q select\<^sub>G (\<Union> (ground_instances ` N))"
begin

lemma factoring_ground_instance:
  assumes "\<iota>\<^sub>G \<in> ground.factoring_inferences"
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  obtain D\<^sub>G C\<^sub>G where \<iota>\<^sub>G: "\<iota>\<^sub>G = Infer [D\<^sub>G] C\<^sub>G" and factoring: "ground.factoring D\<^sub>G C\<^sub>G"
    using assms
    by blast

  have "D\<^sub>G \<in> \<Union> (ground_instances ` N)"
    using \<iota>\<^sub>G_Inf_from
    unfolding \<iota>\<^sub>G ground.Inf_from_q_def ground.Inf_from_def
    by simp

  then obtain \<V> D \<gamma> where
    D_in_N: "(\<V>, D) \<in> N" and
    D\<^sub>G: "D\<^sub>G = clause.to_ground (D \<cdot> \<gamma>)" and
    select: "select\<^sub>G D\<^sub>G = clause.to_ground (select D \<cdot> \<gamma>)" and
    \<gamma>: "clause.is_typed_ground_instance \<V> D \<gamma>"
    by (rule obtain_premise[OF subst_stability])

  obtain C \<V>' where
    "factoring (\<V>, D) (\<V>', C)"
    "\<iota>\<^sub>G \<in> inference_ground_instances (Infer [(\<V>, D)] (\<V>', C))"
    using factoring_lifting[OF factoring[unfolded D\<^sub>G] \<gamma> select[unfolded D\<^sub>G]]
    unfolding \<iota>\<^sub>G D\<^sub>G .

  then show thesis
    using that[of "Infer [(\<V>, D)] (\<V>', C)"] D_in_N
    unfolding Inf_from_def inferences_def inference_system.Inf_from_def
    by auto
qed

lemma resolution_ground_instance:
  assumes "\<iota>\<^sub>G \<in> ground.resolution_inferences"
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  obtain D\<^sub>G E\<^sub>G C\<^sub>G where
    \<iota>\<^sub>G: "\<iota>\<^sub>G = Infer [D\<^sub>G, E\<^sub>G] C\<^sub>G" and
    ground_resolution: "ground.resolution D\<^sub>G E\<^sub>G C\<^sub>G"
    using assms
    by blast

  have
    E\<^sub>G_in_N: "E\<^sub>G \<in> \<Union> (ground_instances ` N)" and
    D\<^sub>G_in_N: "D\<^sub>G \<in> \<Union> (ground_instances ` N)"
    using \<iota>\<^sub>G_Inf_from
    unfolding \<iota>\<^sub>G ground.Inf_from_q_def ground.Inf_from_def
    by simp_all

  obtain \<V>\<^sub>1 E \<V>\<^sub>2 D \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<gamma> where
    E_in_N: "(\<V>\<^sub>1, E) \<in> N" and
    D_in_N: "(\<V>\<^sub>2, D) \<in> N" and
    E\<^sub>G: "E\<^sub>G = clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
    D\<^sub>G: "D\<^sub>G = clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)" and
    \<rho>\<^sub>1: "term.is_renaming \<rho>\<^sub>1" and
    \<rho>\<^sub>2: "term.is_renaming \<rho>\<^sub>2" and
    rename_apart: "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}" and
    E_welltyped: "clause.is_welltyped \<V>\<^sub>1 E" and
    D_welltyped: "clause.is_welltyped \<V>\<^sub>2 D" and
    \<V>\<^sub>1_\<V>\<^sub>3: "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
      \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1" and
    \<V>\<^sub>2_\<V>\<^sub>3: "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
      \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2" and
    \<rho>\<^sub>1_type_preserving: "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E" and
    \<rho>\<^sub>2_type_preserving: "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D" and
    \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2) \<gamma>" and
    select_E: "select\<^sub>G E\<^sub>G = clause.to_ground (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
    select_D: "select\<^sub>G D\<^sub>G = clause.to_ground (select D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
    using obtain_merged_premises[OF subst_stability E\<^sub>G_in_N D\<^sub>G_in_N] .

  obtain C \<V>\<^sub>3 where
    resolution: "resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)" and
    "\<iota>\<^sub>G \<in> inference_ground_instances (Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C))"
    using
      resolution_lifting[OF ground_resolution[unfolded E\<^sub>G D\<^sub>G] \<rho>\<^sub>1 \<rho>\<^sub>2 rename_apart
        E_welltyped D_welltyped \<V>\<^sub>1_\<V>\<^sub>3 \<V>\<^sub>2_\<V>\<^sub>3 \<rho>\<^sub>1_type_preserving \<rho>\<^sub>2_type_preserving \<gamma>
        select_E[unfolded E\<^sub>G] select_D[unfolded D\<^sub>G]]
    unfolding \<iota>\<^sub>G E\<^sub>G D\<^sub>G .

  then show thesis
    using that[of "Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C)"] E_in_N D_in_N
    unfolding Inf_from_def inferences_def inference_system.Inf_from_def
    by auto
qed

lemma ground_instances:
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  consider
    (resolution) "\<iota>\<^sub>G \<in> ground.resolution_inferences" |
    (factoring) "\<iota>\<^sub>G \<in> ground.factoring_inferences"
    using \<iota>\<^sub>G_Inf_from
    unfolding ground.Inf_from_q_def ground.G_Inf_def inference_system.Inf_from_def
    by fastforce

  then show thesis
    using that resolution_ground_instance factoring_ground_instance
    by cases blast+
qed

end

end

context ordered_resolution_calculus
begin

sublocale_ext complete_typed_clause_calculus_lifting
  via typed_clause_calculus_lifting
proof (unfold_locales; (intro ballI)?)
  fix select\<^sub>G
  assume "select\<^sub>G \<in> select\<^sub>G\<^sub>s"

  then interpret grounded_ordered_resolution_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  show
    "statically_complete_calculus ground.G_Bot ground.G_Inf ground.G_entails ground.GRed_I
      ground.GRed_F"
    by unfold_locales
next
  fix select\<^sub>G N \<iota>\<^sub>G
  assume "is_grounding select\<^sub>G"

  then interpret grounded_ordered_resolution_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales

  assume
    subst_stability: "subst_stability_on N" and
    \<iota>\<^sub>G_Inf_from: "\<iota>\<^sub>G \<in> ground.Inf_from_q select\<^sub>G (\<Union> (ground_instances ` N))" and
    "\<iota>\<^sub>G \<notin> ground.Red_I (\<Union> (ground_instances ` N))"

  show "\<exists>\<iota> \<in> Inf_from N. \<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
    by (rule ground_instances[OF subst_stability \<iota>\<^sub>G_Inf_from]) blast
qed

end

end
