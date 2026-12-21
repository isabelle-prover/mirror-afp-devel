theory Typed_Clause_Subsumption
  imports
    First_Order_Clause.Grounded_Typed_Clause_Calculus
    Saturation_Steps
begin


section \<open>Subsumption of typed clauses\<close>

text \<open>A typed clause is redundant if a clause of the set subsumes it: an instance of that clause,
  under a substitution that preserves the types of its variables, is contained in the clause. If
  the instance is the whole clause, the tiebreakers have to order the two clauses. The ground
  criterion has to admit ground subsumption: a ground clause is redundant if a strict
  sub-multiset of it is in the set.\<close>

locale subsuming_typed_clause_calculus_lifting =
  typed_clause_calculus_lifting where sub_is_welltyped = sub_is_welltyped
  for sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" +
  assumes ground_subsumption: "\<And>N D C. D \<in> N \<Longrightarrow> D \<subset># C \<Longrightarrow> C \<in> GRed_F N"
begin

text \<open>The first clause subsumes the second. As a simplification rule, the subsuming clause is the
  side premise, the subsumed clause is removed and no clause is added.\<close>

inductive subsumption ::
  "('a, 'v, 'ty) typed_clause set \<Rightarrow> ('a, 'v, 'ty) typed_clause \<Rightarrow> ('a, 'v, 'ty) typed_clause set \<Rightarrow>
    bool" where
  subsumptionI:
    "subsumption {(\<V>\<^sub>D, D)} (\<V>\<^sub>C, C) {}"
    if
      "clause.is_welltyped \<V>\<^sub>D D"
      "\<V>\<^sub>D \<turnstile> \<sigma> : \<V>\<^sub>C on D"
      "D \<cdot> \<sigma> \<subseteq># C"
      "D \<cdot> \<sigma> = C \<Longrightarrow> \<forall>C\<^sub>G \<in> ground_instances (\<V>\<^sub>C, C). tiebreakers C\<^sub>G D C"

sublocale_ext subsumption: simplification_rule where rule = subsumption
  via calculus
proof unfold_locales
  fix Ds C' Cs
  assume "subsumption Ds C' Cs"

  then show "C' \<in> Red_F_\<G> (Ds \<union> Cs)"
  proof (cases rule: subsumption.cases)
    case (subsumptionI \<V>\<^sub>D D \<sigma> \<V>\<^sub>C C)

    have D_in: "(\<V>\<^sub>D, D) \<in> Ds \<union> Cs"
      using subsumptionI(1)
      by blast

    show ?thesis
      unfolding redundant_iff subsumptionI(2)
    proof (intro ballI)
      fix C\<^sub>G
      assume C\<^sub>G_in: "C\<^sub>G \<in> ground_instances (\<V>\<^sub>C, C)"

      then obtain \<gamma> where
        \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>C C \<gamma>" and
        C\<^sub>G: "C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>)"
        unfolding ground_instances_Pair
        by blast

      have "clause.is_typed_ground_instance \<V>\<^sub>D D (\<sigma> \<odot> \<gamma>)"
        using
          clause.is_typed_ground_instance_subst[OF subsumptionI(4, 5)]
          clause.is_typed_ground_instance_subset[OF _ _ \<gamma>]
          clause.submset_vars_subset[OF subsumptionI(6)]
          clause.is_welltyped_subst_stability[OF subsumptionI(5, 4)]
        by fast

      then have D\<^sub>G_in: "clause.to_ground (D \<cdot> \<sigma> \<odot> \<gamma>) \<in> ground_instances (\<V>\<^sub>D, D)"
        by blast

      show
        "C\<^sub>G \<in> GRed_F (\<Union> (ground_instances ` (Ds \<union> Cs))) \<or>
          (\<exists>E \<in> Ds \<union> Cs. typed_tiebreakers C\<^sub>G E (\<V>\<^sub>C, C) \<and> C\<^sub>G \<in> ground_instances E)"
      proof (cases "D \<cdot> \<sigma> = C")
        case True

        have "C\<^sub>G \<in> ground_instances (\<V>\<^sub>D, D)"
          using D\<^sub>G_in
          unfolding C\<^sub>G True[symmetric] clause.subst_comp_subst
          by blast

        moreover have "typed_tiebreakers C\<^sub>G (\<V>\<^sub>D, D) (\<V>\<^sub>C, C)"
          using subsumptionI(7)[OF True] C\<^sub>G_in
          by simp

        ultimately show ?thesis
          using D_in
          by blast
      next
        case False

        then have "D \<cdot> \<sigma> \<subset># C"
          using subsumptionI(6)
          by simp

        then have "D \<cdot> \<sigma> \<cdot> \<gamma> \<subset># C \<cdot> \<gamma>"
          unfolding clause.to_mset_map
          by (meson image_mset_subset_mono)

        then have "clause.to_ground (D \<cdot> \<sigma> \<odot> \<gamma>) \<subset># C\<^sub>G"
          unfolding C\<^sub>G clause.subst_comp_subst clause.to_ground_eq
          by (meson image_mset_subset_mono)

        moreover have "clause.to_ground (D \<cdot> \<sigma> \<odot> \<gamma>) \<in> \<Union> (ground_instances ` (Ds \<union> Cs))"
          using D_in D\<^sub>G_in
          by blast

        ultimately have "C\<^sub>G \<in> GRed_F (\<Union> (ground_instances ` (Ds \<union> Cs)))"
          using ground_subsumption
          by meson

        then show ?thesis
          by blast
      qed
    qed
  qed
next
  fix Ds C Cs
  assume "subsumption Ds C Cs"

  then show "entails_\<G> (insert C Ds) Cs"
    using subset_entailed
    by (cases rule: subsumption.cases) simp
qed

text \<open>An instance of a clause that is a proper part of another clause subsumes it; the tiebreakers
  play no role.\<close>

lemma subsumption_if_strict_instance:
  assumes
    D: "clause.is_welltyped \<V>\<^sub>D D" and
    \<sigma>: "\<V>\<^sub>D \<turnstile> \<sigma> : \<V>\<^sub>C on D" and
    D_\<sigma>: "D \<cdot> \<sigma> \<subset># C"
  shows "subsumption {(\<V>\<^sub>D, D)} (\<V>\<^sub>C, C) {}"
proof (rule subsumptionI[OF D \<sigma>])

  show "D \<cdot> \<sigma> \<subseteq># C"
    using D_\<sigma>
    by force

  show "\<forall>C\<^sub>G \<in> ground_instances (\<V>\<^sub>C, C). tiebreakers C\<^sub>G D C" if "D \<cdot> \<sigma> = C"
    using that D_\<sigma>
    by blast
qed

text \<open>With the strict generalization of clauses as tiebreaker, an instance of a clause that is all
  of another clause subsumes it, unless the other clause also generalizes the first, that is,
  unless the two are variants.\<close>

lemma subsumption_if_strictly_generalizes:
  assumes
    tiebreakers: "\<And>C\<^sub>G. tiebreakers C\<^sub>G = clause.strictly_generalizes" and
    D: "clause.is_welltyped \<V>\<^sub>D D" and
    \<sigma>: "\<V>\<^sub>D \<turnstile> \<sigma> : \<V>\<^sub>C on D" and
    D_\<sigma>: "D \<cdot> \<sigma> \<subseteq># C" and
    not_generalizes: "D \<cdot> \<sigma> = C \<Longrightarrow> \<not> clause.generalizes C D"
  shows "subsumption {(\<V>\<^sub>D, D)} (\<V>\<^sub>C, C) {}"
proof (rule subsumptionI[OF D \<sigma> D_\<sigma>])
  assume D_\<sigma>_C: "D \<cdot> \<sigma> = C"

  have "clause.strictly_generalizes D C"
    using not_generalizes[OF D_\<sigma>_C] D_\<sigma>_C
    unfolding clause.strictly_generalizes_def clause.generalizes_def
    by blast

  then show "\<forall>C\<^sub>G \<in> ground_instances (\<V>\<^sub>C, C). tiebreakers C\<^sub>G D C"
    using tiebreakers
    by force
qed

end

text \<open>Subsumption resolution removes a literal from a clause if an instance of a side clause has
  the atom of the literal with the opposite polarity and the rest of the instance is contained in
  the rest of the clause. The matcher types the side clause in the environment of the clause. The
  ground entailment has to admit ground subsumption resolution: two ground clauses with an atom of
  opposite polarities entail the rest of the second if it contains the rest of the first.\<close>

locale subsumption_resolving_typed_clause_calculus_lifting =
  subsuming_typed_clause_calculus_lifting where sub_is_welltyped = sub_is_welltyped
  for sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" +
  assumes ground_subsumption_resolution:
    "\<And>\<P> \<P>' D' C' a. {\<P>, \<P>'} = {Pos, Neg} \<Longrightarrow> D' \<subseteq># C' \<Longrightarrow>
      G_entails {add_mset (\<P> a) D', add_mset (\<P>' a) C'} {C'}"
begin

inductive subsumption_resolution ::
  "('a, 'v, 'ty) typed_clause set \<Rightarrow> ('a, 'v, 'ty) typed_clause \<Rightarrow> ('a, 'v, 'ty) typed_clause set \<Rightarrow>
    bool" where
  subsumption_resolutionI:
    "D = add_mset (\<P> a) D' \<Longrightarrow>
      C = add_mset (\<P>' (sub_subst a \<sigma>)) C' \<Longrightarrow>
      subsumption_resolution {(\<V>\<^sub>D, D)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C, C')}"
    if
      "{\<P>, \<P>'} = {Pos, Neg}"
      "clause.is_welltyped \<V>\<^sub>D D"
      "\<V>\<^sub>D \<turnstile> \<sigma> : \<V>\<^sub>C on D"
      "D' \<cdot> \<sigma> \<subseteq># C'"

text \<open>The result is a strict sub-multiset of the clause in the same environment. So it subsumes
  the clause, with the identity as matcher.\<close>

sublocale_ext subsumption_resolution: simplification_rule where rule = subsumption_resolution
  via calculus
proof unfold_locales
  fix Ds E Cs
  assume "subsumption_resolution Ds E Cs"

  then show "E \<in> Red_F_\<G> (Ds \<union> Cs)"
  proof (cases rule: subsumption_resolution.cases)
    case (subsumption_resolutionI \<P> \<P>' \<V>\<^sub>D D \<sigma> \<V>\<^sub>C D' C' a C)

    show ?thesis
    proof (cases "clause.is_welltyped \<V>\<^sub>C C")
      case True

      have "subsumption {(\<V>\<^sub>C, C')} (\<V>\<^sub>C, C) {}"
      proof (rule subsumptionI[where \<sigma> = id_subst])

        show C': "clause.is_welltyped \<V>\<^sub>C C'"
          using True
          unfolding subsumption_resolutionI(9)
          by simp

        show "\<V>\<^sub>C \<turnstile> id_subst : \<V>\<^sub>C on C'"
          using clause.is_welltyped_imp_welltyped_env_on[OF C']
          by simp

        show "C' \<cdot> id_subst \<subseteq># C"
          unfolding subsumption_resolutionI(9)
          by simp

        show "\<forall>C\<^sub>G \<in> ground_instances (\<V>\<^sub>C, C). tiebreakers C\<^sub>G C' C" if "C' \<cdot> id_subst = C"
          using that
          unfolding subsumption_resolutionI(9)
          by simp
      qed

      then have "(\<V>\<^sub>C, C) \<in> Red_F_\<G> ({(\<V>\<^sub>C, C')} \<union> {})"
        by (rule subsumption.rule_redundant)

      then show ?thesis
        using Red_F_of_subset[of "{(\<V>\<^sub>C, C')}" "Ds \<union> Cs"]
        unfolding subsumption_resolutionI(1-3)
        by auto
    next
      case False

      then show ?thesis
        using clause.is_typed_ground_instanceD(1)
        unfolding subsumption_resolutionI(2) redundant_iff ground_instances_Pair
        by blast
    qed
  qed
next
  fix Ds E Cs
  assume "subsumption_resolution Ds E Cs"

  then show "entails_\<G> (insert E Ds) Cs"
  proof (cases rule: subsumption_resolution.cases)
    case (subsumption_resolutionI \<P> \<P>' \<V>\<^sub>D D \<sigma> \<V>\<^sub>C D' C' a C)

    obtain select\<^sub>G where select\<^sub>G: "select\<^sub>G \<in> select\<^sub>G\<^sub>s"
      using Q_nonempty
      by blast

    interpret ground: calculus "{{#}}" "G_Inf select\<^sub>G" G_entails "GRed_I select\<^sub>G" GRed_F
      using ground_calculus select\<^sub>G
      by blast

    obtain \<P>\<^sub>G \<P>'\<^sub>G where
      \<P>\<^sub>G: "{\<P>\<^sub>G, \<P>'\<^sub>G} = {Pos, Neg}" and
      \<P>_to_ground: "\<And>a. literal.to_ground (\<P> a) = \<P>\<^sub>G (sub_to_ground a)" and
      \<P>'_to_ground: "\<And>a. literal.to_ground (\<P>' a) = \<P>'\<^sub>G (sub_to_ground a)"
      using subsumption_resolutionI(4)
      by (force simp: doubleton_eq_iff)

    have \<P>: "\<P> \<in> {Pos, Neg}" "\<P>' \<in> {Pos, Neg}"
      using subsumption_resolutionI(4)
      by auto

    have D_\<sigma>: "clause.is_welltyped \<V>\<^sub>C (D \<cdot> \<sigma>)"
      using clause.is_welltyped_subst_stability[OF subsumption_resolutionI(6, 5)] .

    have ground_entails:
      "\<exists>N\<^sub>G \<subseteq> \<Union> (ground_instances ` {(\<V>\<^sub>D, D), (\<V>\<^sub>C, C)}).
        G_entails N\<^sub>G {clause.to_ground (C' \<cdot> \<gamma>)}"
      if \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>C C' \<gamma>" for \<gamma>
    proof -

      have C: "clause.is_welltyped \<V>\<^sub>C C"
        using D_\<sigma> clause.is_typed_ground_instanceD(1)[OF \<gamma>] \<P>
        unfolding subsumption_resolutionI(8, 9)
        by (simp add: \<P>_simps \<P>_is_welltyped)

      obtain \<gamma>' where
        \<gamma>': "clause.is_typed_ground_instance \<V>\<^sub>C C \<gamma>'" and
        C'_\<gamma>': "C' \<cdot> \<gamma>' = C' \<cdot> \<gamma>"
        using clause.obtain_typed_ground_instance_extension[OF \<gamma> C] .

      have "clause.vars (D \<cdot> \<sigma>) \<subseteq> clause.vars C"
        using clause.submset_vars_subset[OF subsumption_resolutionI(7)] \<P>
        unfolding subsumption_resolutionI(8, 9)
        by (auto simp: \<P>_simps)

      then have \<gamma>\<^sub>D: "clause.is_typed_ground_instance \<V>\<^sub>D D (\<sigma> \<odot> \<gamma>')"
        using
          clause.is_typed_ground_instance_subst[OF subsumption_resolutionI(5, 6)]
          clause.is_typed_ground_instance_subset[OF D_\<sigma> _ \<gamma>']
        by fast

      have D'_C': "clause.to_ground (D' \<cdot> \<sigma> \<cdot> \<gamma>') \<subseteq># clause.to_ground (C' \<cdot> \<gamma>')"
        using subsumption_resolutionI(7)
        unfolding clause.to_ground_eq clause.to_mset_map
        by (meson image_mset_subseteq_mono)

      have
        "{clause.to_ground (D \<cdot> \<sigma> \<odot> \<gamma>'), clause.to_ground (C \<cdot> \<gamma>')} \<subseteq>
          \<Union> (ground_instances ` {(\<V>\<^sub>D, D), (\<V>\<^sub>C, C)})"
        using ground_instancesI[OF \<gamma>\<^sub>D] ground_instancesI[OF \<gamma>']
        by blast

      moreover have
        "G_entails
          {clause.to_ground (D \<cdot> \<sigma> \<odot> \<gamma>'), clause.to_ground (C \<cdot> \<gamma>')}
          {clause.to_ground (C' \<cdot> \<gamma>)}"
        using
          \<P> ground_subsumption_resolution[OF \<P>\<^sub>G D'_C',
            of "sub_to_ground (sub_subst (sub_subst a \<sigma>) \<gamma>')"]
        unfolding subsumption_resolutionI(8, 9) C'_\<gamma>'[symmetric] clause.subst_comp_subst
        by (simp add: \<P>_simps \<P>_to_ground \<P>'_to_ground)

      ultimately show ?thesis
        by blast
    qed

    have
      "G_entails
        (\<Union> (ground_instances ` {(\<V>\<^sub>D, D), (\<V>\<^sub>C, C)})) (\<Union> (ground_instances ` {(\<V>\<^sub>C, C')}))"
    proof (rule ground.all_formulas_entailed, intro ballI)
      fix C\<^sub>G
      assume "C\<^sub>G \<in> \<Union> (ground_instances ` {(\<V>\<^sub>C, C')})"

      then obtain \<gamma> where
        \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>C C' \<gamma>" and
        C\<^sub>G: "C\<^sub>G = clause.to_ground (C' \<cdot> \<gamma>)"
        unfolding ground_instances_def
        by auto

      obtain N\<^sub>G where
        "N\<^sub>G \<subseteq> \<Union> (ground_instances ` {(\<V>\<^sub>D, D), (\<V>\<^sub>C, C)})"
        "G_entails N\<^sub>G {C\<^sub>G}"
        using ground_entails[OF \<gamma>]
        unfolding C\<^sub>G
        by blast

      then show "G_entails (\<Union> (ground_instances ` {(\<V>\<^sub>D, D), (\<V>\<^sub>C, C)})) {C\<^sub>G}"
        using ground.subset_entailed ground.entails_trans
        by blast
    qed

    then show ?thesis
      unfolding subsumption_resolutionI(1-3) entails_def
        insert_commute[of "(\<V>\<^sub>C, C)" "(\<V>\<^sub>D, D)" "{}"]
      by blast
  qed
qed

end

text \<open>Duplicate literal deletion removes one of two equal literals of a clause. The ground
  entailment has to admit it: a ground clause entails the clause without a duplicate literal.\<close>

locale duplicate_deleting_typed_clause_calculus_lifting =
  subsuming_typed_clause_calculus_lifting where sub_is_welltyped = sub_is_welltyped
  for sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" +
  assumes ground_duplicate_literal:
    "\<And>l C. G_entails {add_mset l (add_mset l C)} {add_mset l C}"
begin

inductive duplicate_literal_deletion ::
  "('a, 'v, 'ty) typed_clause set \<Rightarrow> ('a, 'v, 'ty) typed_clause \<Rightarrow> ('a, 'v, 'ty) typed_clause set \<Rightarrow>
    bool" where
  duplicate_literal_deletionI:
    "C = add_mset l (add_mset l C') \<Longrightarrow>
      duplicate_literal_deletion {} (\<V>, C) {(\<V>, add_mset l C')}"

text \<open>The result subsumes the clause, as for subsumption resolution.\<close>

sublocale_ext duplicate_literal_deletion: simplification_rule where
  rule = duplicate_literal_deletion
  via calculus
proof unfold_locales
  fix Ds E Cs
  assume "duplicate_literal_deletion Ds E Cs"

  then show "E \<in> Red_F_\<G> (Ds \<union> Cs)"
  proof (cases rule: duplicate_literal_deletion.cases)
    case (duplicate_literal_deletionI C l C' \<V>)

    show ?thesis
    proof (cases "clause.is_welltyped \<V> C")
      case True

      have "subsumption {(\<V>, add_mset l C')} (\<V>, C) {}"
      proof (rule subsumption_if_strict_instance[where \<sigma> = id_subst])

        show C': "clause.is_welltyped \<V> (add_mset l C')"
          using True
          unfolding duplicate_literal_deletionI(4)
          by force

        show "\<V> \<turnstile> id_subst : \<V> on add_mset l C'"
          using clause.is_welltyped_imp_welltyped_env_on[OF C']
          by fastforce

        show "add_mset l C' \<cdot> id_subst \<subset># C"
          unfolding duplicate_literal_deletionI(4)
          by fastforce
      qed

      then have "(\<V>, C) \<in> Red_F_\<G> ({(\<V>, add_mset l C')} \<union> {})"
        by (rule subsumption.rule_redundant)

      then show ?thesis
        unfolding duplicate_literal_deletionI(1-3)
        by simp
    next
      case False

      then show ?thesis
        using clause.is_typed_ground_instanceD(1)
        unfolding duplicate_literal_deletionI(2) redundant_iff ground_instances_Pair
        by force
    qed
  qed
next
  fix Ds E Cs
  assume "duplicate_literal_deletion Ds E Cs"

  then show "entails_\<G> (insert E Ds) Cs"
  proof (cases rule: duplicate_literal_deletion.cases)
    case (duplicate_literal_deletionI C l C' \<V>)

    obtain select\<^sub>G where select\<^sub>G: "select\<^sub>G \<in> select\<^sub>G\<^sub>s"
      using Q_nonempty
      by blast

    interpret ground: calculus "{{#}}" "G_Inf select\<^sub>G" G_entails "GRed_I select\<^sub>G" GRed_F
      using ground_calculus select\<^sub>G
      by blast

    have "G_entails (\<Union> (ground_instances ` {(\<V>, C)})) (\<Union> (ground_instances ` {(\<V>, add_mset l C')}))"
    proof (rule ground.all_formulas_entailed, intro ballI)
      fix C\<^sub>G
      assume "C\<^sub>G \<in> \<Union> (ground_instances ` {(\<V>, add_mset l C')})"

      then obtain \<gamma> where
        \<gamma>: "clause.is_typed_ground_instance \<V> (add_mset l C') \<gamma>" and
        C\<^sub>G: "C\<^sub>G = clause.to_ground (add_mset l C' \<cdot> \<gamma>)"
        unfolding ground_instances_def
        by auto

      have C: "clause.is_welltyped \<V> C"
        using clause.is_typed_ground_instanceD(1)[OF \<gamma>]
        unfolding duplicate_literal_deletionI(4)
        by auto

      obtain \<gamma>' where
        \<gamma>': "clause.is_typed_ground_instance \<V> C \<gamma>'" and
        C'_\<gamma>': "add_mset l C' \<cdot> \<gamma>' = add_mset l C' \<cdot> \<gamma>"
        using clause.obtain_typed_ground_instance_extension[OF \<gamma> C] .

      have "clause.to_ground (C \<cdot> \<gamma>') \<in> \<Union> (ground_instances ` {(\<V>, C)})"
        using ground_instancesI[OF \<gamma>']
        by blast

      then have "G_entails (\<Union> (ground_instances ` {(\<V>, C)})) {clause.to_ground (C \<cdot> \<gamma>')}"
        using ground.subset_entailed
        by force

      moreover have "G_entails {clause.to_ground (C \<cdot> \<gamma>')} {C\<^sub>G}"
        using ground_duplicate_literal
        unfolding C\<^sub>G C'_\<gamma>'[symmetric] duplicate_literal_deletionI(4)
        by simp

      ultimately show "G_entails (\<Union> (ground_instances ` {(\<V>, C)})) {C\<^sub>G}"
        by (rule ground.entails_trans)
    qed

    then show ?thesis
      unfolding duplicate_literal_deletionI(1-3) entails_def
      by force
  qed
qed

end

end
