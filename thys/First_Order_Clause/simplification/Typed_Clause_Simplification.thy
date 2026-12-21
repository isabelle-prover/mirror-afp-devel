theory Typed_Clause_Simplification
  imports
    Typed_Clause_Subsumption
    Typed_Clause_Validity
    First_Order_Clause.Clause_Structures
begin


section \<open>Simplification of typed clauses\<close>

text \<open>A calculus on typed clauses whose ground criterion admits both ground subsumption and the
  deletion of valid ground clauses.\<close>

locale simplifying_typed_clause_calculus_lifting =
  subsuming_typed_clause_calculus_lifting +
  tautology_deleting_typed_clause_calculus_lifting

text \<open>Such a calculus on typed equational clauses whose ground entailment is the entailment by
  congruences on the ground terms admits ground subsumption resolution
  (\<^locale>\<open>subsumption_resolving_typed_clause_calculus_lifting\<close>), deletes clauses with
  complementary literals (\<^locale>\<open>complementary_deleting_typed_clause_calculus_lifting\<close>) and
  deletes duplicate literals (\<^locale>\<open>duplicate_deleting_typed_clause_calculus_lifting\<close>).\<close>

locale_ext simplifying_equational_clause_calculus =
  clause_structures where
    subst = subst and to_ground = to_ground and type_vars = type_vars and
    apply_ground_context = apply_ground_context +
  simplifying_typed_clause_calculus_lifting where
    G_entails = "ground_congruence_entailment.G_entails apply_ground_context"
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    type_vars :: "'ty \<Rightarrow> 'v set" and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G"
  via groundable_typed_clause
begin

sublocale_ext subsumption_resolving_typed_clause_calculus_lifting
  via subsuming_typed_clause_calculus_lifting
  by unfold_locales (fact subsumption_resolution_entails)

sublocale_ext complementary_deleting_typed_clause_calculus_lifting
  via tautology_deleting_typed_clause_calculus_lifting
proof unfold_locales
  fix a and C :: "'t\<^sub>G clause"
  assume complementary: "Pos a \<in># C" "Neg a \<in># C"

  obtain s t where a: "a = Upair s t"
    using uprod_exhaust
    by blast

  show "G_entails {} {C}"
    using valid_if_complementary complementary
    unfolding a
    by blast
qed

sublocale_ext duplicate_deleting_typed_clause_calculus_lifting
  via subsuming_typed_clause_calculus_lifting
  by unfold_locales (fact duplicate_literal_deletion_entails)

text \<open>A clause with a reflexive literal is redundant: every ground instance has a reflexive
  literal.\<close>

lemma redundant_if_reflexive:
  assumes "t \<approx> t \<in># C"
  shows "(\<V>, C) \<in> Red_F_\<G> N"
proof (rule redundant_if_ground_instances_valid)
  fix C\<^sub>G
  assume "C\<^sub>G \<in> ground_instances (\<V>, C)"

  then obtain \<gamma> where C\<^sub>G: "C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>)"
    unfolding ground_instances_Pair
    by blast

  have "literal.to_ground ((t \<approx> t) \<cdot>l \<gamma>) \<in># clause.to_ground (C \<cdot> \<gamma>)"
    using clause.subst_in_to_set_subst[OF assms]
    unfolding clause.to_ground_eq
    by blast

  then show "G_entails {} {C\<^sub>G}"
    using valid_if_reflexive
    unfolding C\<^sub>G
    by simp
qed

text \<open>A clause is a tautology if it has a reflexive literal or an atom that occurs both positive
  and negative. As a simplification rule, a tautology is removed without side premises and no
  clause is added.\<close>

inductive tautology ::
  "('t, 'v, 'ty) typed_clause set \<Rightarrow> ('t, 'v, 'ty) typed_clause \<Rightarrow> ('t, 'v, 'ty) typed_clause set \<Rightarrow>
    bool" where
  reflexive: "t \<approx> t \<in># C \<Longrightarrow> tautology {} (\<V>, C) {}"
| complementary: "s \<approx> t \<in># C \<Longrightarrow> s !\<approx> t \<in># C \<Longrightarrow> tautology {} (\<V>, C) {}"

sublocale_ext tautology: simplification_rule where rule = tautology
  via calculus
proof unfold_locales
  fix Ds E Cs
  assume "tautology Ds E Cs"

  then show "E \<in> Red_F_\<G> (Ds \<union> Cs)"
  proof cases
    case (reflexive t C \<V>)

    show ?thesis
      unfolding reflexive(2)
      using reflexive(4)
      by (rule redundant_if_reflexive)
  next
    case (complementary s t C \<V>)

    show ?thesis
      unfolding complementary(2)
      using complementary(4, 5)
      by (rule redundant_if_complementary)
  qed
next
  fix Ds E Cs
  assume "tautology Ds E Cs"

  then show "entails_\<G> (insert E Ds) Cs"
    using subset_entailed
    by cases simp_all
qed

text \<open>Reflexive literal deletion removes a literal \<open>t !\<approx> t\<close> from a well-typed clause. No congruence
  makes the literal true, and the result is a strict sub-multiset of the clause in the same
  environment, so it subsumes the clause with the identity as matcher. The clause has to be
  well-typed: otherwise it has no ground instance and does not entail the result.\<close>

inductive reflexive_literal_deletion ::
  "('t, 'v, 'ty) typed_clause set \<Rightarrow> ('t, 'v, 'ty) typed_clause \<Rightarrow> ('t, 'v, 'ty) typed_clause set \<Rightarrow>
    bool" where
  reflexive_literal_deletionI:
    "C = add_mset (t !\<approx> t) C' \<Longrightarrow> clause.is_welltyped \<V> C \<Longrightarrow>
      reflexive_literal_deletion {} (\<V>, C) {(\<V>, C')}"

sublocale_ext reflexive_literal_deletion: simplification_rule where
  rule = reflexive_literal_deletion
  via calculus
proof unfold_locales
  fix Ds E Cs
  assume "reflexive_literal_deletion Ds E Cs"

  then show "E \<in> Red_F_\<G> (Ds \<union> Cs)"
  proof (cases rule: reflexive_literal_deletion.cases)
    case (reflexive_literal_deletionI C t C' \<V>)

    have "subsumption {(\<V>, C')} (\<V>, C) {}"
    proof (rule subsumption_if_strict_instance[where \<sigma> = id_subst])

      show C': "clause.is_welltyped \<V> C'"
        using reflexive_literal_deletionI(5)
        unfolding reflexive_literal_deletionI(4)
        by force

      show "\<V> \<turnstile> id_subst : \<V> on C'"
        using clause.is_welltyped_imp_welltyped_env_on[OF C']
        by fastforce

      show "C' \<cdot> id_subst \<subset># C"
        unfolding reflexive_literal_deletionI(4)
        by simp
    qed

    then have "(\<V>, C) \<in> Red_F_\<G> ({(\<V>, C')} \<union> {})"
      by (rule subsumption.rule_redundant)

    then show ?thesis
      unfolding reflexive_literal_deletionI(1-3)
      by simp
  qed
next
  fix Ds E Cs
  assume "reflexive_literal_deletion Ds E Cs"

  then show "entails_\<G> (insert E Ds) Cs"
  proof (cases rule: reflexive_literal_deletion.cases)
    case (reflexive_literal_deletionI C t C' \<V>)

    obtain select\<^sub>G where select\<^sub>G: "select\<^sub>G \<in> select\<^sub>G\<^sub>s"
      using Q_nonempty
      by blast

    interpret ground: calculus "{{#}}" "G_Inf select\<^sub>G" G_entails "GRed_I select\<^sub>G" GRed_F
      using ground_calculus select\<^sub>G
      by blast

    have "G_entails (\<Union> (ground_instances ` {(\<V>, C)})) (\<Union> (ground_instances ` {(\<V>, C')}))"
    proof (rule ground.all_formulas_entailed, intro ballI)
      fix C\<^sub>G
      assume "C\<^sub>G \<in> \<Union> (ground_instances ` {(\<V>, C')})"

      then obtain \<gamma> where
        \<gamma>: "clause.is_typed_ground_instance \<V> C' \<gamma>" and
        C\<^sub>G: "C\<^sub>G = clause.to_ground (C' \<cdot> \<gamma>)"
        unfolding ground_instances_def
        by auto

      obtain \<gamma>' where
        \<gamma>': "clause.is_typed_ground_instance \<V> C \<gamma>'" and
        C'_\<gamma>': "C' \<cdot> \<gamma>' = C' \<cdot> \<gamma>"
        using clause.obtain_typed_ground_instance_extension[OF \<gamma> reflexive_literal_deletionI(5)] .

      have "clause.to_ground (C \<cdot> \<gamma>') \<in> \<Union> (ground_instances ` {(\<V>, C)})"
        using ground_instancesI[OF \<gamma>']
        by blast

      then have "G_entails (\<Union> (ground_instances ` {(\<V>, C)})) {clause.to_ground (C \<cdot> \<gamma>')}"
        using ground.subset_entailed
        by force

      moreover have "G_entails {clause.to_ground (C \<cdot> \<gamma>')} {C\<^sub>G}"
        using reflexive_literal_deletion_entails
        unfolding C\<^sub>G C'_\<gamma>'[symmetric] reflexive_literal_deletionI(4)
        by auto

      ultimately show "G_entails (\<Union> (ground_instances ` {(\<V>, C)})) {C\<^sub>G}"
        by (rule ground.entails_trans)
    qed

    then show ?thesis
      unfolding reflexive_literal_deletionI(1-3) entails_def
      by force
  qed
qed

end

end
