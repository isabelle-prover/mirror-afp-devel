theory Superposition_Completeness
  imports
    Grounded_Superposition
    Superposition_Welltypedness_Preservation
    Ground_Superposition_Soundness
    Ground_Superposition_Completeness
    First_Order_Clause.Nonground_Entailment
begin


section \<open>Completeness\<close>

context grounded_superposition_calculus
begin


subsection \<open>Liftings\<close>

lemma eq_resolution_lifting:
  assumes
    ground_eq_resolution: "ground.eq_resolution (clause.to_ground (D \<cdot> \<gamma>)) C\<^sub>G" and
    \<gamma>: "clause.is_typed_ground_instance \<V> D \<gamma>" and
    select: "select\<^sub>G (clause.to_ground (D \<cdot> \<gamma>)) = clause.to_ground (select D \<cdot> \<gamma>)"
  obtains C \<V>' where
    "eq_resolution (\<V>, D) (\<V>', C)"
    "Infer [clause.to_ground (D \<cdot> \<gamma>)] C\<^sub>G \<in> inference_ground_instances (Infer [(\<V>, D)] (\<V>', C))"
  using ground_eq_resolution
proof (cases rule: ground.eq_resolution.cases)
  case ground_eq_resolutionI: (eq_resolutionI L\<^sub>G D\<^sub>G' t\<^sub>G)

  note D_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>] and
    D_grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>]

  have select_empty: "select\<^sub>G (clause.to_ground (D \<cdot> \<gamma>)) = {#} \<longleftrightarrow> select D = {#}"
    unfolding select
    by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

  obtain l where
    l_\<gamma>: "l \<cdot>l \<gamma> = literal.from_ground L\<^sub>G" and
    l_eligible:
      "select D = {#} \<and> l \<in># D \<and> is_maximal (l \<cdot>l \<gamma>) (D \<cdot> \<gamma>) \<or>
        select D \<noteq> {#} \<and> l \<in># select D \<and> is_maximal (l \<cdot>l \<gamma>) (select D \<cdot> \<gamma>)"
    using ground_eq_resolutionI(1)
  proof (elim disjE conjE)
    assume
      "select\<^sub>G (clause.to_ground (D \<cdot> \<gamma>)) = {#}"
      "ground.is_maximal L\<^sub>G (clause.to_ground (D \<cdot> \<gamma>))"

    then show thesis
      using that clause.order.obtain_maximal_in_grounding[OF D_grounding] select_empty
      by blast
  next
    assume "ground.is_maximal L\<^sub>G (select\<^sub>G (clause.to_ground (D \<cdot> \<gamma>)))"

    moreover then have "select D \<noteq> {#}"
      using ground.is_maximal_not_empty select_empty
      by blast

    ultimately show thesis
      using that clause.order.obtain_maximal_in_grounding[OF select_ground_subst[OF D_grounding]]
      unfolding select
      by blast
  qed

  then have l_in_D: "l \<in># D"
    using select_subset
    by blast

  obtain t t' where l: "l = t !\<approx> t'" and t_\<gamma>: "t \<cdot>t \<gamma> = t' \<cdot>t \<gamma>"
  proof -

    have "l \<cdot>l \<gamma> = from_ground t\<^sub>G !\<approx> from_ground t\<^sub>G"
      using l_\<gamma>
      unfolding ground_eq_resolutionI(3)
      by simp

    then show thesis
      using that obtain_from_neg_literal_subst
      by metis
  qed

  obtain D' where D: "D = add_mset l D'"
    using multi_member_split[OF l_in_D]
    by blast

  obtain \<mu> where
    \<mu>: "term.is_typed_imgu \<V> \<mu> {{t, t'}}" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>" and
    range_vars: "term.range_vars \<mu> \<subseteq> term.base.dependency_closure \<V> (clause.vars D)"
  proof (rule term.obtain_absorbed_typed_imgu[OF
        clause.is_typed_ground_instanceD(3, 4)[OF \<gamma>] _ _ _ t_\<gamma>])

    show "vars t \<union> vars t' \<subseteq> clause.vars D"
      unfolding D l
      by auto

    show "term.is_welltyped \<V> t" "term.is_welltyped \<V> t'"
      using D_welltyped
      unfolding D l
      by auto
  qed

  have eq_resolution: "eq_resolution (\<V>, D) (\<V> \<cdot>\<V> \<mu>, D' \<cdot> \<mu>)"
  proof (rule eq_resolutionI[OF \<mu> _ _ D_welltyped D l refl refl])

    show "select D = {#} \<Longrightarrow> is_maximal (l \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      using l_eligible clause.order.is_maximal_subst_if_grounding_is_maximal[OF _ D_grounding _ \<mu>_\<gamma>]
      by blast

    show "select D \<noteq> {#} \<Longrightarrow> is_maximal (l \<cdot>l \<mu>) (select D \<cdot> \<mu>)"
      using
        l_eligible clause.order.is_maximal_subst_if_grounding_is_maximal[OF _
          select_ground_subst[OF D_grounding] _ \<mu>_\<gamma>]
      by blast
  qed

  have C\<^sub>G: "C\<^sub>G = clause.to_ground (D' \<cdot> \<gamma>)"
    using ground_eq_resolutionI(2, 4) l_\<gamma>
    unfolding D
    by simp

  have D': "clause.vars D' \<subseteq> clause.vars D"
    unfolding D
    by auto

  note inference_ground_instance =
    imgu_inference_ground_instance[OF
      \<gamma> \<mu>_\<gamma> range_vars D' eq_resolution_preserves_typing[OF eq_resolution]]

  then show thesis
    by (rule that[OF eq_resolution, unfolded C\<^sub>G])
qed

lemma eq_factoring_lifting:
  assumes
    ground_eq_factoring: "ground.eq_factoring (clause.to_ground (D \<cdot> \<gamma>)) C\<^sub>G" and
    \<gamma>: "clause.is_typed_ground_instance \<V> D \<gamma>" and
    select: "select\<^sub>G (clause.to_ground (D \<cdot> \<gamma>)) = clause.to_ground (select D \<cdot> \<gamma>)"
  obtains C \<V>' where
    "eq_factoring (\<V>, D) (\<V>', C)"
    "Infer [clause.to_ground (D \<cdot> \<gamma>)] C\<^sub>G \<in> inference_ground_instances (Infer [(\<V>, D)] (\<V>', C))"
  using ground_eq_factoring
proof (cases rule: ground.eq_factoring.cases)
  case ground_eq_factoringI: (eq_factoringI L\<^sub>G\<^sub>1 t\<^sub>G' t\<^sub>G L\<^sub>G\<^sub>2 D\<^sub>G' t\<^sub>G'')

  note D_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>] and
    D_grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>]

  obtain l\<^sub>1 where
    l\<^sub>1_in_D: "l\<^sub>1 \<in># D" and
    l\<^sub>1_\<gamma>: "l\<^sub>1 \<cdot>l \<gamma> = literal.from_ground L\<^sub>G\<^sub>1" and
    l\<^sub>1_maximal: "is_maximal (l\<^sub>1 \<cdot>l \<gamma>) (D \<cdot> \<gamma>)"
    using clause.order.obtain_maximal_in_grounding[OF D_grounding ground_eq_factoringI(2)] .

  obtain D'' where D_l\<^sub>1: "D = add_mset l\<^sub>1 D''"
    using multi_member_split[OF l\<^sub>1_in_D]
    by blast

  have "clause.is_ground (D'' \<cdot> \<gamma>)" and "clause.to_ground (D'' \<cdot> \<gamma>) = add_mset L\<^sub>G\<^sub>2 D\<^sub>G'"
    using D_grounding ground_eq_factoringI(4) l\<^sub>1_\<gamma>
    unfolding D_l\<^sub>1
    by simp_all

  then obtain l\<^sub>2 D' where
    D'': "D'' = add_mset l\<^sub>2 D'" and
    l\<^sub>2_\<gamma>: "l\<^sub>2 \<cdot>l \<gamma> = literal.from_ground L\<^sub>G\<^sub>2" and
    D'_\<gamma>: "clause.to_ground (D' \<cdot> \<gamma>) = D\<^sub>G'"
    by (rule clause.obtain_from_to_ground_add_mset)

  have D: "D = add_mset l\<^sub>1 (add_mset l\<^sub>2 D')"
    unfolding D_l\<^sub>1 D'' ..

  obtain t\<^sub>1 t\<^sub>1' where
    l\<^sub>1: "l\<^sub>1 = t\<^sub>1 \<approx> t\<^sub>1'" and
    t\<^sub>1_\<gamma>: "t\<^sub>1 \<cdot>t \<gamma> = from_ground t\<^sub>G" and
    t\<^sub>1'_\<gamma>: "t\<^sub>1' \<cdot>t \<gamma> = from_ground t\<^sub>G'"
  proof -

    have "l\<^sub>1 \<cdot>l \<gamma> = from_ground t\<^sub>G \<approx> from_ground t\<^sub>G'"
      using l\<^sub>1_\<gamma>
      unfolding ground_eq_factoringI(5)
      by simp

    then show thesis
      using that obtain_from_pos_literal_subst
      by metis
  qed

  obtain t\<^sub>2 t\<^sub>2' where
    l\<^sub>2: "l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2'" and
    t\<^sub>2_\<gamma>: "t\<^sub>2 \<cdot>t \<gamma> = from_ground t\<^sub>G" and
    t\<^sub>2'_\<gamma>: "t\<^sub>2' \<cdot>t \<gamma> = from_ground t\<^sub>G''"
  proof -

    have "l\<^sub>2 \<cdot>l \<gamma> = from_ground t\<^sub>G \<approx> from_ground t\<^sub>G''"
      using l\<^sub>2_\<gamma>
      unfolding ground_eq_factoringI(6)
      by simp

    then show thesis
      using that obtain_from_pos_literal_subst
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

  let ?C = "add_mset (t\<^sub>1 \<approx> t\<^sub>2') (add_mset (t\<^sub>1' !\<approx> t\<^sub>2') D')"

  have eq_factoring: "eq_factoring (\<V>, D) (\<V> \<cdot>\<V> \<mu>, ?C \<cdot> \<mu>)"
  proof (rule eq_factoringI[OF \<mu> _ _ _ D_welltyped D l\<^sub>1 l\<^sub>2 refl refl])

    show "select D = {#}"
      using ground_eq_factoringI(1)
      unfolding select
      by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

    show "is_maximal (l\<^sub>1 \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      using clause.order.is_maximal_subst_if_grounding_is_maximal[OF l\<^sub>1_in_D D_grounding
          l\<^sub>1_maximal \<mu>_\<gamma>] .

    show "\<not> t\<^sub>1 \<cdot>t \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<mu>"
    proof (rule term.order.ground_less_not_less_eq)

      show "is_ground (t\<^sub>1' \<cdot>t \<mu> \<cdot>t \<gamma>)" "is_ground (t\<^sub>1 \<cdot>t \<mu> \<cdot>t \<gamma>)"
        unfolding term.subst_comp_subst[symmetric] \<mu>_\<gamma> t\<^sub>1_\<gamma> t\<^sub>1'_\<gamma>
        by simp_all

      show "t\<^sub>1' \<cdot>t \<mu> \<cdot>t \<gamma> \<prec>\<^sub>t t\<^sub>1 \<cdot>t \<mu> \<cdot>t \<gamma>"
        using ground_eq_factoringI(3)
        unfolding term.subst_comp_subst[symmetric] \<mu>_\<gamma> t\<^sub>1_\<gamma> t\<^sub>1'_\<gamma> term.order.less\<^sub>G_iff .
    qed
  qed

  have C\<^sub>G: "C\<^sub>G = clause.to_ground (?C \<cdot> \<gamma>)"
    using ground_eq_factoringI(7) D'_\<gamma> t\<^sub>1_\<gamma> t\<^sub>1'_\<gamma> t\<^sub>2'_\<gamma>
    by (simp add: add_mset_commute)

  have C: "clause.vars ?C \<subseteq> clause.vars D"
    unfolding D l\<^sub>1 l\<^sub>2
    by auto

  note inference_ground_instance =
    imgu_inference_ground_instance[OF
      \<gamma> \<mu>_\<gamma> range_vars C eq_factoring_preserves_typing[OF eq_factoring]]

  then show thesis
    unfolding C\<^sub>G
    by (rule that[OF eq_factoring, unfolded C\<^sub>G])
qed

lemma superposition_lifting:
  assumes
    ground_superposition:
      "ground.superposition
        (clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)) (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) C\<^sub>G" and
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
    select_E:
      "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) = clause.to_ground (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
    select_D:
      "select\<^sub>G (clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)) = clause.to_ground (select D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)" and
    not_redundant:
      "Infer [clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)] C\<^sub>G \<notin>
        ground.Red_I (ground_instances (\<V>\<^sub>1, E) \<union> ground_instances (\<V>\<^sub>2, D))"
  obtains C \<V>\<^sub>3 where
    "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    "Infer [clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)] C\<^sub>G \<in>
      inference_ground_instances (Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C))"
  using ground_superposition
proof (cases rule: ground.superposition.cases)
  case ground_superpositionI: (superpositionI \<P>\<^sub>G L\<^sub>E L\<^sub>D u \<kappa> t t' E\<^sub>G' D\<^sub>G')

  note welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>] and
    grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>]

  define \<P> :: "'t uprod \<Rightarrow> 't uprod literal" where "\<P> = (if \<P>\<^sub>G = Pos then Pos else Neg)"

  have \<P>: "\<P> \<in> {Pos, Neg}" "\<P> = Pos \<longleftrightarrow> \<P>\<^sub>G = Pos" "\<P> = Neg \<longleftrightarrow> \<P>\<^sub>G = Neg"
    "\<And>a. literal.from_ground (\<P>\<^sub>G a) = \<P> (atom.from_ground a)"
    "\<And>a. literal.to_ground (\<P> a) = \<P>\<^sub>G (atom.to_ground a)"
    "\<P>\<^sub>G = Neg \<longleftrightarrow> \<P>\<^sub>G \<noteq> Pos"
    using ground_superpositionI(1)
    unfolding \<P>_def
    by (auto simp: fun_eq_iff)

  have
    E_grounding: "clause.is_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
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
        ground_superpositionI(5)] .

  obtain D' where D: "D = add_mset l\<^sub>2 D'"
    using multi_member_split[OF l\<^sub>2_in_D]
    by blast

  obtain t\<^sub>2 t\<^sub>2' where
    l\<^sub>2: "l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2'" and
    t\<^sub>2_\<gamma>: "t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<gamma> = from_ground t" and
    t\<^sub>2'_\<gamma>: "t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<gamma> = from_ground t'"
  proof -

    have "l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<gamma> = from_ground t \<approx> from_ground t'"
      using l\<^sub>2_\<gamma>
      unfolding ground_superpositionI(11) literal.subst_comp_subst
      by simp

    then show thesis
      using that obtain_from_pos_literal_subst
      by metis
  qed

  have select_E_empty: "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) = {#} \<longleftrightarrow> select E = {#}"
    unfolding select_E
    by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

  obtain l\<^sub>1 where
    l\<^sub>1_in_E: "l\<^sub>1 \<in># E" and
    l\<^sub>1_\<gamma>: "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma> = literal.from_ground L\<^sub>E" and
    l\<^sub>1_eligible:
      "\<P>\<^sub>G = Pos \<and> select E = {#} \<and> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>) \<or>
        \<P>\<^sub>G = Neg \<and> (select E = {#} \<and> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>) \<or>
          select E \<noteq> {#} \<and> l\<^sub>1 \<in># select E \<and> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>))"
    using ground_superpositionI(3)
  proof (elim disjE conjE)
    assume
      "\<P>\<^sub>G = Pos"
      "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) = {#}"
      "ground.is_strictly_maximal L\<^sub>E (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>))"

    then show thesis
      using
        that select_E_empty
        clause.order.obtain_strictly_maximal_in_grounding[
          of E "\<rho>\<^sub>1 \<odot> \<gamma>", unfolded clause.subst_comp_subst literal.subst_comp_subst, OF E_grounding]
      by blast
  next
    assume
      "\<P>\<^sub>G = Neg"
      "select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)) = {#}"
      "ground.is_maximal L\<^sub>E (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>))"

    then show thesis
      using
        that
        select_E_empty clause.order.obtain_maximal_in_grounding[
          of E "\<rho>\<^sub>1 \<odot> \<gamma>", unfolded clause.subst_comp_subst literal.subst_comp_subst, OF E_grounding]
      by blast
  next
    assume
      \<P>\<^sub>G: "\<P>\<^sub>G = Neg" and
      L\<^sub>E: "ground.is_maximal L\<^sub>E (select\<^sub>G (clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)))"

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
      using that[OF mset_subset_eqD[OF select_subset l] l_\<gamma>] \<P>\<^sub>G select_E_not_empty l l_maximal
      by blast
  qed

  obtain E' where E: "E = add_mset l\<^sub>1 E'"
    using multi_member_split[OF l\<^sub>1_in_E]
    by blast

  obtain c\<^sub>1_t\<^sub>1 t\<^sub>1' where
    l\<^sub>1_c\<^sub>1_t\<^sub>1: "l\<^sub>1 = \<P> (Upair c\<^sub>1_t\<^sub>1 t\<^sub>1')" and
    c\<^sub>1_t\<^sub>1_\<gamma>: "c\<^sub>1_t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma> = from_ground \<kappa>\<langle>t\<rangle>\<^sub>G" and
    t\<^sub>1'_\<gamma>: "t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma> = from_ground u"
  proof -

    have "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<gamma> = \<P> (Upair (from_ground \<kappa>\<langle>t\<rangle>\<^sub>G) (from_ground u))"
      using l\<^sub>1_\<gamma> \<P>(4)
      unfolding ground_superpositionI(10) literal.subst_comp_subst
      by simp

    then show thesis
      using that \<P>(1) obtain_from_pos_literal_subst obtain_from_neg_literal_subst
      by (metis insert_iff singletonD)
  qed

  obtain c\<^sub>1 t\<^sub>1 where
    c\<^sub>1_t\<^sub>1: "c\<^sub>1_t\<^sub>1 = c\<^sub>1\<langle>t\<^sub>1\<rangle>" and
    t\<^sub>1_is_Fun: "\<not> is_Var t\<^sub>1" and
    t\<^sub>1_\<gamma>: "t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma> = from_ground t" and
    c\<^sub>1_\<gamma>: "c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1 \<odot> \<gamma> = context_from_ground \<kappa>"
  proof -

    have c\<^sub>1_t\<^sub>1_grounding: "is_ground (c\<^sub>1_t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma>)"
      using c\<^sub>1_t\<^sub>1_\<gamma>
      by simp

    have "c\<^sub>1_t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma> = (context_from_ground \<kappa>)\<langle>from_ground t\<rangle>"
      using c\<^sub>1_t\<^sub>1_\<gamma>
      by simp

    then consider
      (non_variable) c\<^sub>1 t\<^sub>1 where
        "c\<^sub>1_t\<^sub>1 = c\<^sub>1\<langle>t\<^sub>1\<rangle>" "\<not> is_Var t\<^sub>1" "t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<odot> \<gamma> = from_ground t"
        "c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1 \<odot> \<gamma> = context_from_ground \<kappa>" |
      (variable) x c\<^sub>G' where
        "x \<in> vars c\<^sub>1_t\<^sub>1" "is_viewable (x \<cdot>v id_subst)"
        "to_view (x \<cdot>v \<rho>\<^sub>1 \<odot> \<gamma>) = c\<^sub>G'\<langle>from_ground t\<rangle>"
      using subst_to_context c\<^sub>1_t\<^sub>1_grounding
      by blast

    then show thesis
    proof cases
      case non_variable

      then show thesis
        using that
        by blast
    next
      case (variable x c\<^sub>G')

      text \<open>The ground inference rewrites below the variable \<open>y\<close> of \<open>E \<cdot> \<rho>\<^sub>1\<close>. Rewriting the value
  of \<open>y\<close> instead gives a smaller ground instance of \<open>E\<close> that, with \<open>D\<close>, entails the conclusion. So
  the ground inference is redundant.\<close>

      have exists_nonground: term.exists_nonground
        using variable(1) term.is_ground_imp
        by blast

      have base_exists_nonground: term.base.exists_nonground
        using exists_nonground term.base_exists_nonground_iff_exists_nonground
        by simp

      define y where "y = term.rename \<rho>\<^sub>1 x"

      have y_\<rho>\<^sub>1: "y \<cdot>v id_subst = x \<cdot>v \<rho>\<^sub>1"
        unfolding y_def
        using term.id_subst_rename[OF exists_nonground \<rho>\<^sub>1] .

      have y_\<gamma>: "y \<cdot>v \<gamma> = x \<cdot>v \<rho>\<^sub>1 \<odot> \<gamma>"
        using
          term.base.apply_subst_subst[OF base_exists_nonground, of y \<gamma>]
          term.base.comp_subst_iff[OF base_exists_nonground, of x \<rho>\<^sub>1 \<gamma>]
        unfolding y_\<rho>\<^sub>1
        by argo

      have y_viewable: "is_viewable (y \<cdot>v id_subst)"
        using term.base.is_viewable_subst[OF variable(2), of \<rho>\<^sub>1]
        unfolding y_\<rho>\<^sub>1 term.base.apply_subst_subst[OF base_exists_nonground] .

      have y_in_E: "y \<in> clause.vars (E \<cdot> \<rho>\<^sub>1)"
        using variable(1) term.rename_variables[OF \<rho>\<^sub>1, of c\<^sub>1_t\<^sub>1]
        unfolding E l\<^sub>1_c\<^sub>1_t\<^sub>1 y_def
        by (auto simp: \<P>_simps[OF \<P>(1)])

      have y_\<gamma>_c\<^sub>G': "y \<cdot>v \<gamma> = from_view c\<^sub>G'\<langle>from_ground t\<rangle>"
        using variable(3) term.base.is_viewable_subst[OF y_viewable, of \<gamma>] term.base.view.from_to
        unfolding term.base.apply_subst_subst[OF base_exists_nonground] y_\<gamma>
        by metis

      have c\<^sub>G'_ground: "context_is_ground c\<^sub>G'"
        using term.vars_grounded_if_is_grounding[OF c\<^sub>1_t\<^sub>1_grounding variable(1)]
        unfolding y_\<gamma>[symmetric] y_\<gamma>_c\<^sub>G' term.base.view_is_ground_eq[symmetric]
        by simp

      define t\<^sub>y where "t\<^sub>y = from_view c\<^sub>G'\<langle>from_ground t'\<rangle>"

      define \<gamma>' where "\<gamma>' = \<gamma>\<lbrakk>y := t\<^sub>y\<rbrakk>"

      have valid: "is_valid_update y t\<^sub>y"
        unfolding t\<^sub>y_def
        using term.is_valid_update_from_view_iff[OF exists_nonground] y_viewable
        by simp

      have t\<^sub>y_ground: "base_is_ground t\<^sub>y"
        unfolding t\<^sub>y_def term.base.view_is_ground_eq[symmetric]
        using c\<^sub>G'_ground
        by simp

      have E_\<gamma>'_grounding: "clause.is_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>')"
        unfolding \<gamma>'_def
        using valid t\<^sub>y_ground E_grounding
        by simp

      let ?E\<^sub>G' = "clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>')"

      have "?E\<^sub>G' \<in> ground_instances (\<V>\<^sub>1, E)"
      proof -

        have E_\<rho>\<^sub>1_welltyped: "clause.is_welltyped \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1)"
          using welltyped
          by simp

        have "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1) \<gamma>"
          using clause.is_typed_ground_instance_subset[OF E_\<rho>\<^sub>1_welltyped _ \<gamma>]
          by fastforce

        note \<gamma>_E = clause.is_typed_ground_instanceD[OF this]

        obtain \<tau>\<^sub>t where t: "\<V>\<^sub>3' \<turnstile> from_ground t : \<tau>\<^sub>t" and t': "\<V>\<^sub>3' \<turnstile> from_ground t' : \<tau>\<^sub>t"
          using clause.is_welltyped_ground_instance[OF \<gamma>] t\<^sub>2_\<gamma> t\<^sub>2'_\<gamma>
          unfolding D l\<^sub>2 term.subst_comp_subst
          by auto

        have y_dependency: "y \<in> term.base.dependency_closure \<V>\<^sub>3' (clause.vars (E \<cdot> \<rho>\<^sub>1))"
          using term.base.subset_dependency_closure y_in_E
          by blast

        have c\<^sub>G': "\<V>\<^sub>3' \<turnstile> c\<^sub>G'\<langle>from_ground t\<rangle> : \<tau> \<cdot>\<tau> \<gamma>"
          if "base_welltyped \<V>\<^sub>3' (y \<cdot>v id_subst) \<tau>" for \<tau>
          using \<gamma>_E(4)[rule_format, OF y_dependency that]
          unfolding y_\<gamma>_c\<^sub>G' term.base_welltyped_from_view .

        have c\<^sub>G'_t': "\<And>\<tau>. base_welltyped \<V>\<^sub>3' (y \<cdot>v id_subst) \<tau> \<Longrightarrow>
          \<V>\<^sub>3' \<turnstile> c\<^sub>G'\<langle>from_ground t'\<rangle> : \<tau> \<cdot>\<tau> \<gamma>"
          using term.welltyped_context_compatible[OF t t' c\<^sub>G'] .

        have \<gamma>'_type_preserving: "term.base.type_preserving_within
          (term.base.dependency_closure \<V>\<^sub>3' (clause.vars (E \<cdot> \<rho>\<^sub>1))) \<V>\<^sub>3' \<gamma>'"
          unfolding \<gamma>'_def t\<^sub>y_def
          using
            term.type_preserving_on_subst_update[OF exists_nonground y_viewable \<gamma>_E(4) c\<^sub>G'_t'] .

        have E_\<rho>\<^sub>1_\<gamma>': "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1) \<gamma>'"
          using
            clause.is_typed_ground_instanceI[OF
              E_\<rho>\<^sub>1_welltyped E_\<gamma>'_grounding \<gamma>_E(3) \<gamma>'_type_preserving] .

        show ?thesis
          using
            ground_instancesI[OF
              clause.is_typed_ground_instance_subst[OF E_welltyped \<rho>\<^sub>1_type_preserving E_\<rho>\<^sub>1_\<gamma>']]
          unfolding clause.subst_comp_subst .
      qed

      moreover have "?E\<^sub>G' \<prec>\<^sub>c\<^sub>G clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
      proof -

        have "to_view t\<^sub>y \<prec>\<^sub>t to_view (y \<cdot>v \<gamma>)"
          unfolding t\<^sub>y_def y_\<gamma>_c\<^sub>G'
          using term.order.less_context_compatible[OF _ _ c\<^sub>G'_ground] ground_superpositionI(7)
          unfolding term.order.less\<^sub>G_iff
          by simp

        then have "E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>' \<prec>\<^sub>c E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>"
          unfolding \<gamma>'_def
          using clause.order.subst_update_stability[OF valid t\<^sub>y_ground _ E_grounding y_in_E]
            term.base.view.from_is_viewable y_\<gamma>_c\<^sub>G'
          unfolding t\<^sub>y_def
          by presburger

        then show ?thesis
          using E_\<gamma>'_grounding E_grounding clause.order.to_ground_less\<^sub>G
          by blast
      qed

      moreover have "ground.G_entails {?E\<^sub>G', clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)} {C\<^sub>G}"
        unfolding ground.G_entails_def
      proof (intro allI impI)
        fix I
        assume
          refl: "refl I" and trans: "trans I" and sym: "sym I" and
          compatible: "ground.compatible_with_context I" and
          entails: "upair ` I \<TTurnstile>s {?E\<^sub>G', clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)}"

        interpret clause_entailment where I = I
          by unfold_locales (rule trans sym compatible)+

        show "upair ` I \<TTurnstile>s {C\<^sub>G}"
        proof (cases "(t, t') \<in> I")
          case False

          then show ?thesis
            using entails ground_superpositionI(9, 11, 12)
            by (auto dest: symD[OF sym])
        next
          case True

          have "base_congruence (y \<cdot>v \<gamma>) t\<^sub>y"
            unfolding y_\<gamma>_c\<^sub>G' t\<^sub>y_def
            using
              ground.compatible_with_contextD[OF compatible True] c\<^sub>G'_ground
              term.base.view.from_is_viewable
            by auto

          then have "upair ` I \<TTurnstile> clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
            using
              clause.symmetric_congruence[OF valid t\<^sub>y_ground _ _ E_grounding] entails
              term.vars_grounded_if_is_grounding[OF c\<^sub>1_t\<^sub>1_grounding variable(1)]
            unfolding \<gamma>'_def y_\<gamma>
            by simp

          then show ?thesis
            using
              ground.soundness_ground_superposition[OF ground_superposition] entails
              refl trans sym compatible
            unfolding ground.G_entails_def
            by auto
        qed
      qed

      ultimately have
        "ground.redundant_infer (ground_instances (\<V>\<^sub>1, E) \<union> ground_instances (\<V>\<^sub>2, D))
          (Infer [clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)] C\<^sub>G)"
        by (intro ground.redundant_infer_singleton bexI[of _ ?E\<^sub>G']) auto

      then show thesis
        using not_redundant ground_superposition
        unfolding ground.Red_I_def ground.G_Inf_def
        by blast
    qed
  qed

  note l\<^sub>1 = l\<^sub>1_c\<^sub>1_t\<^sub>1[unfolded c\<^sub>1_t\<^sub>1]

  have \<rho>_\<mu>_\<gamma>: "\<And>\<rho> \<mu>. \<mu> \<odot> \<gamma> = \<gamma> \<Longrightarrow> \<rho> \<odot> \<mu> \<odot> \<gamma> = \<rho> \<odot> \<gamma>"
    by (simp add: term.assoc)

  obtain \<mu> where
    \<mu>: "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>" and
    range_vars:
      "term.range_vars \<mu> \<subseteq> term.base.dependency_closure \<V>\<^sub>3' (clause.vars (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2))"
  proof (rule term.obtain_absorbed_typed_imgu[OF clause.is_typed_ground_instanceD(3, 4)[OF \<gamma>]])

    show "vars (t\<^sub>1 \<cdot>t \<rho>\<^sub>1) \<union> vars (t\<^sub>2 \<cdot>t \<rho>\<^sub>2) \<subseteq> clause.vars (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2)"
      unfolding E D l\<^sub>1 l\<^sub>2
      by (auto simp: \<P>_simps[OF \<P>(1)])

    have "term.is_welltyped \<V>\<^sub>3' (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>1 \<cdot>t \<rho>\<^sub>1\<rangle>"
      using welltyped
      unfolding E l\<^sub>1
      by (auto simp: \<P>_simps[OF \<P>(1)] \<P>_is_welltyped[OF \<P>(1)])

    then show "term.is_welltyped \<V>\<^sub>3' (t\<^sub>1 \<cdot>t \<rho>\<^sub>1)"
      using term.welltyped_subterm
      by blast

    show "term.is_welltyped \<V>\<^sub>3' (t\<^sub>2 \<cdot>t \<rho>\<^sub>2)"
      using welltyped
      unfolding D l\<^sub>2
      by auto

    show "t\<^sub>1 \<cdot>t \<rho>\<^sub>1 \<cdot>t \<gamma> = t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<cdot>t \<gamma>"
      using t\<^sub>1_\<gamma> t\<^sub>2_\<gamma>
      unfolding term.subst_comp_subst
      by argo
  qed

  note absorbed = term.subst_comp_subst[symmetric] clause.subst_comp_subst[symmetric] \<rho>_\<mu>_\<gamma>[OF \<mu>_\<gamma>]

  let ?C = "add_mset (\<P> (Upair (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2\<rangle> (t\<^sub>1' \<cdot>t \<rho>\<^sub>1))) (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2)"

  have superposition: "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3' \<cdot>\<V> \<mu>, ?C \<cdot> \<mu>)"
  proof (rule superpositionI[OF \<P>(1) t\<^sub>1_is_Fun \<rho>\<^sub>1 \<rho>\<^sub>2 rename_apart \<mu>
           _ _ _ _ _ _ _ _ _ E_welltyped D_welltyped \<V>\<^sub>1_\<V>\<^sub>3 \<V>\<^sub>2_\<V>\<^sub>3 \<rho>\<^sub>1_type_preserving
           \<rho>\<^sub>2_type_preserving E D l\<^sub>1 l\<^sub>2 refl refl])

    show "\<not> E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>"
    proof (rule clause.order.ground_less_not_less_eq[of _ \<gamma>])

      show
        "clause.is_ground (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu> \<cdot> \<gamma>)" "clause.is_ground (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<cdot> \<gamma>)"
        "D \<cdot> \<rho>\<^sub>2 \<odot> \<mu> \<cdot> \<gamma> \<prec>\<^sub>c E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<cdot> \<gamma>"
        using D_grounding E_grounding ground_superpositionI(2)
        unfolding absorbed
        by simp_all
    qed

    show "\<P> = Pos \<Longrightarrow> select E = {#}"
      using l\<^sub>1_eligible \<P>(2, 6)
      by blast

    have l\<^sub>1_in_E_\<rho>\<^sub>1: "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<in># E \<cdot> \<rho>\<^sub>1"
      using l\<^sub>1_in_E clause.subst_in_to_set_subst
      by blast

    show "\<P> = Pos \<Longrightarrow> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      using
          l\<^sub>1_eligible \<P>(2, 6)
          clause.order.is_strictly_maximal_subst_if_grounding_is_strictly_maximal[OF
            l\<^sub>1_in_E_\<rho>\<^sub>1 E_grounding _ \<mu>_\<gamma>]
      unfolding clause.subst_comp_subst literal.subst_comp_subst
      by blast

    show "\<P> = Neg \<Longrightarrow> select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      using
        l\<^sub>1_eligible \<P>(3)
        clause.order.is_maximal_subst_if_grounding_is_maximal[OF l\<^sub>1_in_E_\<rho>\<^sub>1 E_grounding _ \<mu>_\<gamma>]
      unfolding clause.subst_comp_subst literal.subst_comp_subst
      by blast

    show
      "\<P> = Neg \<Longrightarrow> select E \<noteq> {#} \<Longrightarrow>
        is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (select E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
    proof -
      assume "\<P> = Neg" "select E \<noteq> {#}"

      then have
        "l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<in># select E \<cdot> \<rho>\<^sub>1"
        "is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<cdot>l \<gamma>) (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
        using l\<^sub>1_eligible \<P>(3) clause.subst_in_to_set_subst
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
      using ground_superpositionI(4)
      unfolding select_D
      by (simp only: clause.to_ground_empty' clause.magma_subst_empty(2))

    show "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      using
        clause.order.is_strictly_maximal_subst_if_grounding_is_strictly_maximal[OF
          clause.subst_in_to_set_subst[OF l\<^sub>2_in_D] D_grounding l\<^sub>2_strictly_maximal \<mu>_\<gamma>]
      unfolding clause.subst_comp_subst literal.subst_comp_subst .

    show "\<not> c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu>"
    proof (rule term.order.ground_less_not_less_eq[of _ \<gamma>])

      show
        "is_ground (t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<cdot>t \<gamma>)" "is_ground (c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<cdot>t \<gamma>)"
        "t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<cdot>t \<gamma> \<prec>\<^sub>t c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<cdot>t \<gamma>"
        using ground_superpositionI(6)
        unfolding absorbed t\<^sub>1'_\<gamma> c\<^sub>1_t\<^sub>1_\<gamma>[unfolded c\<^sub>1_t\<^sub>1] term.order.less\<^sub>G_iff
        by simp_all
    qed

    show "\<not> t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu>"
    proof (rule term.order.ground_less_not_less_eq[of _ \<gamma>])

      show
        "is_ground (t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<cdot>t \<gamma>)" "is_ground (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<cdot>t \<gamma>)"
        "t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<cdot>t \<gamma> \<prec>\<^sub>t t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<cdot>t \<gamma>"
        using ground_superpositionI(7)
        unfolding absorbed t\<^sub>2'_\<gamma> t\<^sub>2_\<gamma> term.order.less\<^sub>G_iff
        by simp_all
    qed
  qed

  have E'_\<gamma>: "clause.to_ground (E' \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>) = E\<^sub>G'"
    using ground_superpositionI(8) l\<^sub>1_\<gamma>
    unfolding E
    by simp

  have D'_\<gamma>: "clause.to_ground (D' \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>) = D\<^sub>G'"
    using ground_superpositionI(9) l\<^sub>2_\<gamma>
    unfolding D
    by simp

  have C\<^sub>G: "C\<^sub>G = clause.to_ground (?C \<cdot> \<mu> \<cdot> \<gamma>)"
    using ground_superpositionI(12) \<P>(5) E'_\<gamma> D'_\<gamma> c\<^sub>1_\<gamma> t\<^sub>2'_\<gamma> t\<^sub>1'_\<gamma>
    unfolding clause.subst_comp_subst[symmetric] \<mu>_\<gamma>
    by (auto simp: \<P>_simps[OF \<P>(1)])

  have C_vars: "clause.vars ?C \<subseteq> clause.vars (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2)"
    unfolding E D l\<^sub>1 l\<^sub>2
    by (auto simp: \<P>_simps[OF \<P>(1)])

  have C: "clause.is_typed_ground_instance (\<V>\<^sub>3' \<cdot>\<V> \<mu>) (?C \<cdot> \<mu>) \<gamma>"
    using
      clause.is_typed_ground_instance_imgu[OF
        \<gamma> \<mu>_\<gamma> range_vars C_vars superposition_preserves_typing[OF superposition]] .

  show thesis
    using
      that[OF superposition]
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

lemma eq_resolution_ground_instance:
  assumes "\<iota>\<^sub>G \<in> ground.eq_resolution_inferences"
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  obtain D\<^sub>G C\<^sub>G where
    \<iota>\<^sub>G: "\<iota>\<^sub>G = Infer [D\<^sub>G] C\<^sub>G" and
    eq_resolution: "ground.eq_resolution D\<^sub>G C\<^sub>G"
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
    "eq_resolution (\<V>, D) (\<V>', C)"
    "\<iota>\<^sub>G \<in> inference_ground_instances (Infer [(\<V>, D)] (\<V>', C))"
    using eq_resolution_lifting[OF eq_resolution[unfolded D\<^sub>G] \<gamma> select[unfolded D\<^sub>G]]
    unfolding \<iota>\<^sub>G D\<^sub>G .

  then show thesis
    using that[of "Infer [(\<V>, D)] (\<V>', C)"] D_in_N
    unfolding Inf_from_def inferences_def inference_system.Inf_from_def
    by auto
qed

lemma eq_factoring_ground_instance:
  assumes "\<iota>\<^sub>G \<in> ground.eq_factoring_inferences"
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  obtain D\<^sub>G C\<^sub>G where \<iota>\<^sub>G: "\<iota>\<^sub>G = Infer [D\<^sub>G] C\<^sub>G" and eq_factoring: "ground.eq_factoring D\<^sub>G C\<^sub>G"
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
    "eq_factoring (\<V>, D) (\<V>', C)"
    "\<iota>\<^sub>G \<in> inference_ground_instances (Infer [(\<V>, D)] (\<V>', C))"
    using eq_factoring_lifting[OF eq_factoring[unfolded D\<^sub>G] \<gamma> select[unfolded D\<^sub>G]]
    unfolding \<iota>\<^sub>G D\<^sub>G .

  then show thesis
    using that[of "Infer [(\<V>, D)] (\<V>', C)"] D_in_N
    unfolding Inf_from_def inferences_def inference_system.Inf_from_def
    by auto
qed

lemma superposition_ground_instance:
  assumes
    superposition: "\<iota>\<^sub>G \<in> ground.superposition_inferences" and
    not_redundant: "\<iota>\<^sub>G \<notin> ground.Red_I (\<Union> (ground_instances ` N))"
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  obtain D\<^sub>G E\<^sub>G C\<^sub>G where
    \<iota>\<^sub>G: "\<iota>\<^sub>G = Infer [D\<^sub>G, E\<^sub>G] C\<^sub>G" and
    ground_superposition: "ground.superposition D\<^sub>G E\<^sub>G C\<^sub>G"
    using superposition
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

  have "ground_instances (\<V>\<^sub>1, E) \<union> ground_instances (\<V>\<^sub>2, D) \<subseteq> \<Union> (ground_instances ` N)"
    using E_in_N D_in_N
    by force

  then have not_redundant':
    "Infer [clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)] C\<^sub>G \<notin>
      ground.Red_I (ground_instances (\<V>\<^sub>1, E) \<union> ground_instances (\<V>\<^sub>2, D))"
    using not_redundant ground.Red_I_of_subset
    unfolding \<iota>\<^sub>G E\<^sub>G D\<^sub>G
    by blast

  obtain C \<V>\<^sub>3 where
    superposition: "superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)" and
    "\<iota>\<^sub>G \<in> inference_ground_instances (Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C))"
    using
      superposition_lifting[OF ground_superposition[unfolded E\<^sub>G D\<^sub>G] \<rho>\<^sub>1 \<rho>\<^sub>2 rename_apart
        E_welltyped D_welltyped \<V>\<^sub>1_\<V>\<^sub>3 \<V>\<^sub>2_\<V>\<^sub>3 \<rho>\<^sub>1_type_preserving \<rho>\<^sub>2_type_preserving \<gamma>
        select_E[unfolded E\<^sub>G] select_D[unfolded D\<^sub>G] not_redundant']
    unfolding \<iota>\<^sub>G E\<^sub>G D\<^sub>G .

  then show thesis
    using that[of "Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C)"] E_in_N D_in_N
    unfolding Inf_from_def inferences_def inference_system.Inf_from_def
    by auto
qed

lemma ground_instances:
  assumes not_redundant: "\<iota>\<^sub>G \<notin> ground.Red_I (\<Union> (ground_instances ` N))"
  obtains \<iota> where "\<iota> \<in> Inf_from N" and "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
proof -

  consider
    (superposition) "\<iota>\<^sub>G \<in> ground.superposition_inferences" |
    (eq_resolution) "\<iota>\<^sub>G \<in> ground.eq_resolution_inferences" |
    (eq_factoring) "\<iota>\<^sub>G \<in> ground.eq_factoring_inferences"
    using \<iota>\<^sub>G_Inf_from
    unfolding ground.Inf_from_q_def ground.G_Inf_def inference_system.Inf_from_def
    by fastforce

  then show thesis
    using
      that superposition_ground_instance not_redundant eq_resolution_ground_instance
      eq_factoring_ground_instance
    by cases blast+
qed

end

end

context superposition_calculus
begin

sublocale_ext complete_typed_clause_calculus_lifting
  via typed_clause_calculus_lifting
proof (unfold_locales; (intro ballI)?)
  fix select\<^sub>G
  assume "select\<^sub>G \<in> select\<^sub>G\<^sub>s"

  then interpret grounded_superposition_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  show
    "statically_complete_calculus ground.G_Bot ground.G_Inf ground.G_entails ground.GRed_I
      ground.GRed_F"
    by unfold_locales
next
  fix select\<^sub>G N \<iota>\<^sub>G
  assume "is_grounding select\<^sub>G"

  then interpret grounded_superposition_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales

  assume
    subst_stability: "subst_stability_on N" and
    \<iota>\<^sub>G_Inf_from: "\<iota>\<^sub>G \<in> ground.Inf_from_q select\<^sub>G (\<Union> (ground_instances ` N))" and
    not_redundant: "\<iota>\<^sub>G \<notin> ground.Red_I (\<Union> (ground_instances ` N))"

  show "\<exists>\<iota> \<in> Inf_from N. \<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
    by (rule ground_instances[OF subst_stability \<iota>\<^sub>G_Inf_from not_redundant]) blast
qed

end

end
