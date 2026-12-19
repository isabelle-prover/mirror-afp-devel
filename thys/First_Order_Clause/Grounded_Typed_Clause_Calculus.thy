theory Grounded_Typed_Clause_Calculus
  imports
    Groundable_Typed_Clause
    Typed_Tiebreakers
    Saturation_Framework.Lifting_to_Non_Ground_Calculi
begin


section \<open>Grounded calculi on typed clauses\<close>

text \<open>A calculus on typed clauses whose ground instances are inferences of a ground calculus, for
  a grounding of the selection function. The ground calculus lifts to the typed clauses with the
  tiebreakers, and premises entail a conclusion if ground instances of the premises entail the
  ground instances of the conclusion.\<close>

locale grounded_typed_clause_calculus =
  groundable_typed_clause where
    sub_is_welltyped = sub_is_welltyped and sub_to_ground = sub_to_ground +
  grounded_selection_function where
    sub_subst = sub_subst and sub_to_ground = sub_to_ground and
    is_ground_instance = clause.is_typed_ground_instance +
  tiebreakers tiebreakers +
  ground: calculus where
    Bot = "{{#}}" and Inf = G_Inf and entails = G_entails and Red_I = GRed_I and Red_F = GRed_F
  for
    sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" and
    sub_to_ground :: "'a \<Rightarrow> 'a\<^sub>G" and
    inferences :: "('a, 'v, 'ty) typed_clause inference set" and
    tiebreakers :: "('a\<^sub>G, 'a) tiebreakers" and
    G_Inf :: "'a\<^sub>G clause inference set" and
    G_entails :: "'a\<^sub>G clause set \<Rightarrow> 'a\<^sub>G clause set \<Rightarrow> bool" and
    GRed_I :: "'a\<^sub>G clause set \<Rightarrow> 'a\<^sub>G clause inference set" and
    GRed_F :: "'a\<^sub>G clause set \<Rightarrow> 'a\<^sub>G clause set"
begin

sublocale lifting: tiebreaker_lifting
  "\<bottom>\<^sub>F"
  inferences
  "{{#}}"
  G_entails
  G_Inf
  GRed_I
  GRed_F
  ground_instances
  "\<lambda>\<iota>. Some (inference_ground_instances \<iota> \<inter> G_Inf)"
  typed_tiebreakers
proof (unfold_locales; (intro impI typed_tiebreakers.wfp typed_tiebreakers.transp)?)

  show "\<bottom>\<^sub>F \<noteq> {}"
    by blast
next
  fix B
  assume "B \<in> \<bottom>\<^sub>F"

  then show "ground_instances B \<noteq> {}" and "ground_instances B \<subseteq> {{#}}"
    unfolding ground_instances_def
    by auto
next
  fix C
  assume "ground_instances C \<inter> {{#}} \<noteq> {}"

  then show "C \<in> \<bottom>\<^sub>F"
    unfolding ground_instances_def
    by (cases C) auto
next
  fix \<iota>

  show
    "the (Some (inference_ground_instances \<iota> \<inter> G_Inf)) \<subseteq>
      GRed_I (ground_instances (concl_of \<iota>))"
    using concl_of_inference_ground_instance ground.Red_I_of_Inf_to_N
    by auto
qed

named_notation entails_F: lifting.entails_\<G>


subsection \<open>Entailment\<close>

text \<open>Premises entail a conclusion if every ground instance of the conclusion is entailed by ground
  instances of the premises.\<close>

lemma entails_if_ground_instances_entail:
  assumes
    "\<And>\<gamma>. clause.is_typed_ground_instance \<V> C \<gamma> \<Longrightarrow>
      \<exists>N\<^sub>G \<subseteq> \<Union> (ground_instances ` N). G_entails N\<^sub>G {clause.to_ground (C \<cdot> \<gamma>)}"
  shows "N \<TTurnstile>\<^sub>F {(\<V>, C)}"
proof (rule ground.all_formulas_entailed, intro ballI)
  fix C\<^sub>G
  assume "C\<^sub>G \<in> \<Union> (ground_instances ` {(\<V>, C)})"

  then obtain \<gamma> where
    \<gamma>: "clause.is_typed_ground_instance \<V> C \<gamma>" and
    C\<^sub>G: "C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>)"
    unfolding ground_instances_def
    by auto

  obtain N\<^sub>G where "N\<^sub>G \<subseteq> \<Union> (ground_instances ` N)" "G_entails N\<^sub>G {C\<^sub>G}"
    using assms[OF \<gamma>]
    unfolding C\<^sub>G
    by blast

  then show "G_entails (\<Union> (ground_instances ` N)) {C\<^sub>G}"
    using ground.subset_entailed ground.entails_trans
    by blast
qed

text \<open>A conclusion \<open>C\<close> of a premise \<open>D\<close> with a substitution \<open>\<mu>\<close> that preserves the types of the
  clauses whose variables are welltyped, e.g.\ a typed IMGU, follows if each ground instance of
  \<open>D \<cdot> \<mu>\<close> entails the corresponding ground instance of \<open>C\<close>.\<close>

lemma entails_if_ground_instance_entails:
  assumes
    \<mu>: "\<And>C. base.welltyped_env_on (clause.vars C) \<V> \<Longrightarrow>
      \<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on C" and
    D: "clause.is_welltyped \<V> D" and
    entails: "\<And>\<gamma>. G_entails {clause.to_ground (D \<cdot> \<mu> \<cdot> \<gamma>)} {clause.to_ground (C \<cdot> \<gamma>)}"
  shows "{(\<V>, D)} \<TTurnstile>\<^sub>F {(\<V> \<cdot>\<V> \<mu>, C)}"
proof (rule entails_if_ground_instances_entail)
  fix \<gamma>
  assume \<gamma>: "clause.is_typed_ground_instance (\<V> \<cdot>\<V> \<mu>) C \<gamma>"

  have \<mu>_D: "\<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on D"
    using \<mu>[OF clause.is_welltyped_imp_welltyped_env_on[OF D]] .

  obtain \<gamma>' where
    \<gamma>': "clause.is_typed_ground_instance (\<V> \<cdot>\<V> \<mu>) (D \<cdot> \<mu>) \<gamma>'" and
    C_\<gamma>': "C \<cdot> \<gamma>' = C \<cdot> \<gamma>"
    using
      clause.obtain_typed_ground_instance_extension[OF \<gamma>
        clause.is_welltyped_subst_stability[OF \<mu>_D D]] .

  have "clause.to_ground (D \<cdot> \<mu> \<cdot> \<gamma>') \<in> ground_instances (\<V>, D)"
    using ground_instancesI[OF clause.is_typed_ground_instance_subst[OF D \<mu>_D \<gamma>']]
    by simp

  then show
    "\<exists>N\<^sub>G \<subseteq> \<Union> (ground_instances ` {(\<V>, D)}).
      G_entails N\<^sub>G {clause.to_ground (C \<cdot> \<gamma>)}"
    by (intro exI[of _ "{clause.to_ground (D \<cdot> \<mu> \<cdot> \<gamma>')}"] conjI entails[of \<gamma>', unfolded C_\<gamma>'])
      simp
qed

text \<open>Similarly for two premises that are renamed into the environment of \<open>\<mu>\<close>.\<close>

lemma entails_if_renamed_ground_instances_entail:
  assumes
    \<mu>: "\<And>C. base.welltyped_env_on (clause.vars C) \<V> \<Longrightarrow>
      \<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on C" and
    E: "clause.is_welltyped \<V>\<^sub>1 E" and
    D: "clause.is_welltyped \<V>\<^sub>2 D" and
    \<rho>\<^sub>1: "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V> on E" and
    \<rho>\<^sub>2: "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V> on D" and
    entails:
      "\<And>\<gamma>. G_entails
        {clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu> \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu> \<cdot> \<gamma>)}
        {clause.to_ground (C \<cdot> \<gamma>)}"
  shows "{(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)} \<TTurnstile>\<^sub>F {(\<V> \<cdot>\<V> \<mu>, C)}"
proof (rule entails_if_ground_instances_entail)
  fix \<gamma>
  assume \<gamma>: "clause.is_typed_ground_instance (\<V> \<cdot>\<V> \<mu>) C \<gamma>"

  define P where "P = E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2"

  have P: "clause.is_welltyped \<V> P"
    using
      clause.is_welltyped_subst_stability[OF \<rho>\<^sub>1 E]
      clause.is_welltyped_subst_stability[OF \<rho>\<^sub>2 D]
    unfolding P_def
    by simp

  have \<mu>_P: "\<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on P"
    using \<mu>[OF clause.is_welltyped_imp_welltyped_env_on[OF P]] .

  obtain \<gamma>' where
    \<gamma>': "clause.is_typed_ground_instance (\<V> \<cdot>\<V> \<mu>) (P \<cdot> \<mu>) \<gamma>'" and
    C_\<gamma>': "C \<cdot> \<gamma>' = C \<cdot> \<gamma>"
    using
      clause.obtain_typed_ground_instance_extension[OF \<gamma>
        clause.is_welltyped_subst_stability[OF \<mu>_P P]] .

  have P_\<gamma>': "clause.is_typed_ground_instance \<V> P (\<mu> \<odot> \<gamma>')"
    using clause.is_typed_ground_instance_subst[OF P \<mu>_P \<gamma>'] .

  have "clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu> \<cdot> \<gamma>') \<in> ground_instances (\<V>\<^sub>1, E)"
    using
      ground_instancesI[OF clause.is_typed_ground_instance_subst[OF E \<rho>\<^sub>1
          clause.is_typed_ground_instance_subset[OF
            clause.is_welltyped_subst_stability[OF \<rho>\<^sub>1 E] _ P_\<gamma>']]]
    unfolding P_def
    by simp

  moreover have "clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu> \<cdot> \<gamma>') \<in> ground_instances (\<V>\<^sub>2, D)"
    using
      ground_instancesI[OF clause.is_typed_ground_instance_subst[OF D \<rho>\<^sub>2
          clause.is_typed_ground_instance_subset[OF
            clause.is_welltyped_subst_stability[OF \<rho>\<^sub>2 D] _ P_\<gamma>']]]
    unfolding P_def
    by simp

  ultimately show
    "\<exists>N\<^sub>G \<subseteq> \<Union> (ground_instances ` {(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)}).
      G_entails N\<^sub>G {clause.to_ground (C \<cdot> \<gamma>)}"
    by
      (intro exI[of _ "{clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu> \<cdot> \<gamma>'), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu> \<cdot> \<gamma>')}"]
        conjI entails[of \<gamma>', unfolded C_\<gamma>'])
      simp
qed


subsection \<open>Premises of ground instances\<close>

text \<open>If the grounding of the selection function is stable on \<open>N\<close>, every ground instance of a
  clause of \<open>N\<close> comes from a clause of \<open>N\<close> whose selection is grounded to the ground selection.\<close>

lemma obtain_premise:
  assumes "subst_stability_on N" "C\<^sub>G \<in> \<Union> (ground_instances ` N)"
  obtains \<V> C \<gamma> where
    "(\<V>, C) \<in> N"
    "C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>)"
    "select\<^sub>G C\<^sub>G = clause.to_ground (select C \<cdot> \<gamma>)"
    "clause.is_typed_ground_instance \<V> C \<gamma>"
proof -

  obtain \<V> C \<gamma> where
    "(\<V>, C) \<in> N"
    "C \<cdot> \<gamma> = clause.from_ground C\<^sub>G"
    "select\<^sub>G C\<^sub>G = clause.to_ground (select C \<cdot> \<gamma>)"
    "clause.is_typed_ground_instance \<V> C \<gamma>"
    using assms(1)[rule_format, OF assms(2)]
    by blast

  then show thesis
    using that clause.ground.to_from[of C\<^sub>G]
    by metis
qed

text \<open>Two ground instances of clauses of \<open>N\<close> are one ground instance of the two clauses renamed
  apart, again with selections grounded to the ground selection.\<close>

lemma obtain_merged_premises:
  assumes
    subst_stability: "subst_stability_on N" and
    E\<^sub>G_in_N: "E\<^sub>G \<in> \<Union> (ground_instances ` N)" and
    D\<^sub>G_in_N: "D\<^sub>G \<in> \<Union> (ground_instances ` N)"
  obtains \<V>\<^sub>1 E \<V>\<^sub>2 D \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<gamma> where
    "(\<V>\<^sub>1, E) \<in> N"
    "(\<V>\<^sub>2, D) \<in> N"
    "E\<^sub>G = clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
    "D\<^sub>G = clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
    "base.is_renaming \<rho>\<^sub>1"
    "base.is_renaming \<rho>\<^sub>2"
    "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
    "clause.is_welltyped \<V>\<^sub>1 E"
    "clause.is_welltyped \<V>\<^sub>2 D"
    "\<forall>x \<in> base.dependency_closure \<V>\<^sub>1 (clause.vars E).
      \<V>\<^sub>3' (base.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
    "\<forall>x \<in> base.dependency_closure \<V>\<^sub>2 (clause.vars D).
      \<V>\<^sub>3' (base.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
    "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
    "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"
    "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2) \<gamma>"
    "select\<^sub>G E\<^sub>G = clause.to_ground (select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)"
    "select\<^sub>G D\<^sub>G = clause.to_ground (select D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
proof -

  obtain \<V>\<^sub>1 E \<gamma>\<^sub>1 where
    E_in_N: "(\<V>\<^sub>1, E) \<in> N" and
    E\<^sub>G: "E\<^sub>G = clause.to_ground (E \<cdot> \<gamma>\<^sub>1)" and
    select_E: "select\<^sub>G E\<^sub>G = clause.to_ground (select E \<cdot> \<gamma>\<^sub>1)" and
    \<gamma>\<^sub>1: "clause.is_typed_ground_instance \<V>\<^sub>1 E \<gamma>\<^sub>1"
    using obtain_premise[OF subst_stability E\<^sub>G_in_N] .

  obtain \<V>\<^sub>2 D \<gamma>\<^sub>2 where
    D_in_N: "(\<V>\<^sub>2, D) \<in> N" and
    D\<^sub>G: "D\<^sub>G = clause.to_ground (D \<cdot> \<gamma>\<^sub>2)" and
    select_D: "select\<^sub>G D\<^sub>G = clause.to_ground (select D \<cdot> \<gamma>\<^sub>2)" and
    \<gamma>\<^sub>2: "clause.is_typed_ground_instance \<V>\<^sub>2 D \<gamma>\<^sub>2"
    using obtain_premise[OF subst_stability D\<^sub>G_in_N] .

  obtain \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<gamma> where
    renamings:
      "base.is_renaming \<rho>\<^sub>1"
      "base.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}" and
    environments:
      "\<forall>x \<in> base.dependency_closure \<V>\<^sub>1 (clause.vars E).
        \<V>\<^sub>3' (base.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
      "\<forall>x \<in> base.dependency_closure \<V>\<^sub>2 (clause.vars D).
        \<V>\<^sub>3' (base.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
      "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
      "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D" and
    \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2) \<gamma>" and
    \<gamma>\<^sub>1_\<gamma>: "\<forall>x \<in> clause.vars E. x \<cdot>v \<rho>\<^sub>1 \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>1" and
    \<gamma>\<^sub>2_\<gamma>: "\<forall>x \<in> clause.vars D. x \<cdot>v \<rho>\<^sub>2 \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>2"
    using obtain_merged_ground_instance[OF \<gamma>\<^sub>1 \<gamma>\<^sub>2] .

  have E_\<gamma>: "E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma> = E \<cdot> \<gamma>\<^sub>1" and select_E_\<gamma>: "select E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma> = select E \<cdot> \<gamma>\<^sub>1"
    using clause.subst_eq[of _ "\<rho>\<^sub>1 \<odot> \<gamma>" \<gamma>\<^sub>1] \<gamma>\<^sub>1_\<gamma> select_vars_subset[of E]
    unfolding clause.subst_comp_subst
    by blast+

  have D_\<gamma>: "D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma> = D \<cdot> \<gamma>\<^sub>2" and select_D_\<gamma>: "select D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma> = select D \<cdot> \<gamma>\<^sub>2"
    using clause.subst_eq[of _ "\<rho>\<^sub>2 \<odot> \<gamma>" \<gamma>\<^sub>2] \<gamma>\<^sub>2_\<gamma> select_vars_subset[of D]
    unfolding clause.subst_comp_subst
    by blast+

  show thesis
    by
      (rule that[OF E_in_N D_in_N E\<^sub>G[folded E_\<gamma>] D\<^sub>G[folded D_\<gamma>] renamings
          clause.is_typed_ground_instanceD(1)[OF \<gamma>\<^sub>1] clause.is_typed_ground_instanceD(1)[OF \<gamma>\<^sub>2]
          environments \<gamma> select_E[folded select_E_\<gamma>] select_D[folded select_D_\<gamma>]])
qed

end


section \<open>Liftings with all groundings of the selection function\<close>

text \<open>If the ground calculus is a calculus for every grounding of the selection function, the
  calculus on typed clauses lifts with the intersection of the liftings for all groundings.\<close>

locale typed_clause_calculus_lifting =
  groundable_typed_clause where
    sub_is_welltyped = sub_is_welltyped and sub_to_ground = sub_to_ground +
  nonground_selection_function where sub_subst = sub_subst and sub_to_ground = sub_to_ground +
  tiebreakers tiebreakers
  for
    sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" and
    sub_to_ground :: "'a \<Rightarrow> 'a\<^sub>G" and
    inferences :: "('a, 'v, 'ty) typed_clause inference set" and
    tiebreakers :: "('a\<^sub>G, 'a) tiebreakers" and
    G_Inf :: "'a\<^sub>G select \<Rightarrow> 'a\<^sub>G clause inference set" and
    G_entails :: "'a\<^sub>G clause set \<Rightarrow> 'a\<^sub>G clause set \<Rightarrow> bool" and
    GRed_I :: "'a\<^sub>G select \<Rightarrow> 'a\<^sub>G clause set \<Rightarrow> 'a\<^sub>G clause inference set" and
    GRed_F :: "'a\<^sub>G clause set \<Rightarrow> 'a\<^sub>G clause set" +
  assumes ground_calculus:
    "\<forall>select\<^sub>G \<in> select\<^sub>G\<^sub>s. calculus {{#}} (G_Inf select\<^sub>G) G_entails (GRed_I select\<^sub>G) GRed_F"
begin

sublocale lifting_intersection
  inferences
  "{{#}}"
  select\<^sub>G\<^sub>s
  G_Inf
  "\<lambda>_. G_entails"
  GRed_I
  "\<lambda>_. GRed_F"
  "\<bottom>\<^sub>F"
  "\<lambda>_. ground_instances"
  "\<lambda>select\<^sub>G \<iota>. Some (inference_ground_instances \<iota> \<inter> G_Inf select\<^sub>G)"
  typed_tiebreakers
proof (unfold_locales; (intro ballI)?)

  show "select\<^sub>G\<^sub>s \<noteq> {}"
    using select\<^sub>G_simple
    unfolding select\<^sub>G\<^sub>s_def
    by blast
next
  fix select\<^sub>G
  assume select\<^sub>G: "select\<^sub>G \<in> select\<^sub>G\<^sub>s"

  interpret ground: calculus "{{#}}" "G_Inf select\<^sub>G" G_entails "GRed_I select\<^sub>G" GRed_F
    using ground_calculus select\<^sub>G
    by blast

  interpret grounded_typed_clause_calculus where
    select\<^sub>G = select\<^sub>G and G_Inf = "G_Inf select\<^sub>G" and GRed_I = "GRed_I select\<^sub>G"
    using select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  show "consequence_relation {{#}} G_entails"
    by unfold_locales

  show
    "tiebreaker_lifting \<bottom>\<^sub>F inferences {{#}} G_entails (G_Inf select\<^sub>G) (GRed_I select\<^sub>G) GRed_F
      ground_instances (\<lambda>\<iota>. Some (inference_ground_instances \<iota> \<inter> G_Inf select\<^sub>G))
      typed_tiebreakers"
    by unfold_locales
qed

lemma redundant_iff:
  "C \<in> Red_F_\<G> N \<longleftrightarrow>
    (\<forall>C\<^sub>G \<in> ground_instances C.
      C\<^sub>G \<in> GRed_F (\<Union> (ground_instances ` N)) \<or>
      (\<exists>E \<in> N. typed_tiebreakers C\<^sub>G E C \<and> C\<^sub>G \<in> ground_instances E))"
  using Q_nonempty
  unfolding Red_F_\<G>_def Red_F_\<G>_q_def
  by blast

end

text \<open>The lifted calculus is statically complete if the ground calculi are and if every ground
  inference that is not redundant, from ground instances of clauses on which the grounding of the
  selection function is stable, is a ground instance of an inference from the clauses.\<close>

locale complete_typed_clause_calculus_lifting =
  typed_clause_calculus_lifting +
  assumes
    ground_complete:
      "\<forall>select\<^sub>G \<in> select\<^sub>G\<^sub>s.
        statically_complete_calculus {{#}} (G_Inf select\<^sub>G) G_entails (GRed_I select\<^sub>G) GRed_F" and
    ground_inference_lifting:
      "\<And>select\<^sub>G N \<iota>\<^sub>G. is_grounding select\<^sub>G \<Longrightarrow>
        select_subst_stability_on select select\<^sub>G N \<Longrightarrow>
        \<iota>\<^sub>G \<in> ground.Inf_from_q select\<^sub>G (\<Union> (ground_instances ` N)) \<Longrightarrow>
        \<iota>\<^sub>G \<notin> GRed_I select\<^sub>G (\<Union> (ground_instances ` N)) \<Longrightarrow>
        \<exists>\<iota> \<in> Inf_from N. \<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
begin

lemma overapproximation:
  obtains select\<^sub>G where
    "ground_Inf_overapproximated select\<^sub>G premises"
    "is_grounding select\<^sub>G"
proof -

  obtain select\<^sub>G where
    subst_stability: "select_subst_stability_on select select\<^sub>G premises" and
    select\<^sub>G: "is_grounding select\<^sub>G"
    using obtain_subst_stable_on_select_grounding
    by blast

  show thesis
  proof (rule that[OF _ select\<^sub>G])

    show "ground_Inf_overapproximated select\<^sub>G premises"
    proof (rule subsetI)
      fix \<iota>\<^sub>G
      assume \<iota>\<^sub>G_Inf_from: "\<iota>\<^sub>G \<in> ground.Inf_from_q select\<^sub>G (\<Union> (ground_instances ` premises))"

      have "\<iota>\<^sub>G \<in> G_Inf select\<^sub>G"
        using \<iota>\<^sub>G_Inf_from
        unfolding ground.Inf_from_q_def inference_system.Inf_from_def
        by simp

      then show
        "\<iota>\<^sub>G \<in> {\<iota>.
          \<exists>\<iota>' \<in> Inf_from premises. Some (inference_ground_instances \<iota>' \<inter> G_Inf select\<^sub>G) \<noteq> None \<and>
          \<iota> \<in> the (Some (inference_ground_instances \<iota>' \<inter> G_Inf select\<^sub>G))} \<union>
            GRed_I select\<^sub>G (\<Union> (ground_instances ` premises))"
        using ground_inference_lifting[OF select\<^sub>G subst_stability \<iota>\<^sub>G_Inf_from]
        by auto
    qed
  qed
qed

sublocale statically_complete_calculus "\<bottom>\<^sub>F" inferences entails_\<G> Red_I_\<G> Red_F_\<G>
proof (unfold static_empty_ord_inter_equiv_static_inter,
        rule stat_ref_comp_to_non_ground_fam_inter[OF ground_complete])
  fix N

  obtain select\<^sub>G where
    "ground_Inf_overapproximated select\<^sub>G N" "is_grounding select\<^sub>G"
    by (rule overapproximation)

  then show "\<exists>select\<^sub>G \<in> select\<^sub>G\<^sub>s. ground_Inf_overapproximated select\<^sub>G N"
    unfolding select\<^sub>G\<^sub>s_def
    by blast
qed

end

end
