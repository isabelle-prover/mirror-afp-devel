theory Groundable_Typed_Clause
  imports
    Typed_Clause
    Grounded_Selection_Function
    Nonground_Inference
begin


section \<open>Typed clauses with ground instances\<close>

text \<open>Typed clauses over any atoms whose base has inhabited types, renamings apart, merged
  groundings and transported environments. A ground instance of a typed clause is given by a
  grounding that preserves the types of its variables and their dependencies. Ground instances of
  two clauses merge into one ground instance of the clauses renamed apart, and the ground
  instances of an inference ground its renamed premises and its conclusion.\<close>

locale groundable_typed_clause =
  typed_clause where sub_is_welltyped = sub_is_welltyped +
  clause_grounding_lifting +
  base: typed_environment_transport where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  base: witnessed_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  base: typed_merged_grounding where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  base: valid_renamed_updates where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground +
  base: typed_renaming_apart where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  clause: typed_ground_instances where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground and
    is_welltyped = clause.is_welltyped +
  clause: renaming_variables where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground +
  clause: typed_subst_stability where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground and
    is_welltyped = clause.is_welltyped +
  clause: replaceable_\<V> where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground and
    is_welltyped = clause.is_welltyped
  for sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool"
begin

named_notation type_preserving_on_dependencies: clause.type_preserving_on_dependencies

text \<open>The typed clauses without literals.\<close>

abbreviation bottom\<^sub>F :: "('a, 'v, 'ty) typed_clause set" (\<open>\<bottom>\<^sub>F\<close>) where
  "bottom\<^sub>F \<equiv> {(\<V>, {#}) | \<V>. True}"


subsection \<open>Merged ground instances\<close>

text \<open>Ground instances of two typed clauses are one ground instance of the clauses renamed apart,
  in an environment that the renamings transport the environments of the clauses to.\<close>

lemma obtain_merged_ground_instance:
  assumes
    \<gamma>\<^sub>1: "clause.is_typed_ground_instance \<V>\<^sub>1 E \<gamma>\<^sub>1" and
    \<gamma>\<^sub>2: "clause.is_typed_ground_instance \<V>\<^sub>2 D \<gamma>\<^sub>2"
  obtains \<rho>\<^sub>1 \<rho>\<^sub>2 \<V>\<^sub>3' \<gamma> where
    "base.is_renaming \<rho>\<^sub>1"
    "base.is_renaming \<rho>\<^sub>2"
    "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
    "\<forall>x \<in> base.dependency_closure \<V>\<^sub>1 (clause.vars E).
      \<V>\<^sub>3' (base.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1" and
    "\<forall>x \<in> base.dependency_closure \<V>\<^sub>2 (clause.vars D).
      \<V>\<^sub>3' (base.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2" and
    "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
    "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"
    "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> \<rho>\<^sub>1 + D \<cdot> \<rho>\<^sub>2) \<gamma>"
    "\<forall>x \<in> clause.vars E. x \<cdot>v \<rho>\<^sub>1 \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>1"
    "\<forall>x \<in> clause.vars D. x \<cdot>v \<rho>\<^sub>2 \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>2"
proof (cases clause.exists_nonground)
  case False

  then have E: "clause.vars E = {}" and D: "clause.vars D = {}"
    using clause.is_ground_imp
    by blast+

  note
    E_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>\<^sub>1] and
    D_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>\<^sub>2]

  have D_welltyped_\<V>\<^sub>1: "clause.is_welltyped \<V>\<^sub>1 D"
    using clause.is_welltyped_replace_\<V>[OF _ D_welltyped]
    unfolding D
    by simp

  show thesis
  proof (rule that[of id_subst id_subst \<V>\<^sub>1 \<gamma>\<^sub>1])

    show "clause.is_typed_ground_instance \<V>\<^sub>1 (E \<cdot> id_subst + D \<cdot> id_subst) \<gamma>\<^sub>1"
      using E_welltyped D_welltyped_\<V>\<^sub>1 False E D
      by simp
  qed (simp_all add: E D)
next
  case exists_nonground: True

  have base_exists_nonground: base.exists_nonground
    using exists_nonground
    unfolding clause.base_exists_nonground_iff_exists_nonground .

  note
    E_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>\<^sub>1] and
    E_grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>\<^sub>1] and
    E_env = clause.is_typed_ground_instanceD(3)[OF \<gamma>\<^sub>1] and
    \<gamma>\<^sub>1_type_preserving = clause.is_typed_ground_instanceD(4)[OF \<gamma>\<^sub>1] and
    D_welltyped = clause.is_typed_ground_instanceD(1)[OF \<gamma>\<^sub>2] and
    D_grounding = clause.is_typed_ground_instanceD(2)[OF \<gamma>\<^sub>2] and
    D_env = clause.is_typed_ground_instanceD(3)[OF \<gamma>\<^sub>2] and
    \<gamma>\<^sub>2_type_preserving = clause.is_typed_ground_instanceD(4)[OF \<gamma>\<^sub>2]

  let ?V = "base.dependency_closure \<V>\<^sub>1 (clause.vars E)"
  let ?W = "base.dependency_closure \<V>\<^sub>2 (clause.vars D)"

  obtain \<rho> \<V>\<^sub>3' where
    \<rho>: "base.renames_apart \<rho> ?V ?W" and
    \<V>\<^sub>1_\<V>\<^sub>3: "\<forall>x \<in> ?V. \<V>\<^sub>3' x = \<V>\<^sub>1 x" and
    \<V>\<^sub>2_\<V>\<^sub>3: "\<forall>x \<in> ?W. \<V>\<^sub>3' (base.rename \<rho> x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>"
    using
      base.obtain_typed_renaming_apart[OF base_exists_nonground
        base.finite_dependency_closure[OF clause.finite_vars]
        base.finite_dependency_closure[OF clause.finite_vars]] .

  have \<rho>_renaming: "base.is_renaming \<rho>"
    using \<rho>
    unfolding base.renames_apart_def
    by blast

  obtain \<gamma> where
    \<gamma>\<^sub>1_\<gamma>: "\<forall>x \<in> ?V. x \<cdot>v \<gamma> = x \<cdot>v \<gamma>\<^sub>1" and
    \<gamma>\<^sub>2_\<gamma>: "\<forall>x \<in> ?W. x \<cdot>v \<rho> \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>2" and
    \<gamma>_V: "base.type_preserving_within ?V \<V>\<^sub>1 \<gamma>" and
    \<gamma>_W: "base.type_preserving_within ?W \<V>\<^sub>2 (\<rho> \<odot> \<gamma>)"
    using
      base.obtain_type_preserving_merged_grounding[OF base_exists_nonground
        clause.finite_vars \<rho> \<gamma>\<^sub>1_type_preserving \<gamma>\<^sub>2_type_preserving]
      base.is_valid_update_rename[OF base_exists_nonground \<rho>_renaming]
    by blast

  have rename_id_subst: "base.rename id_subst x = x" for x
    using
      injD[OF base.inj_id_subst[OF base_exists_nonground]
        base.id_subst_rename[OF base_exists_nonground base.is_renaming_id_subst, of x]] .

  have \<V>\<^sub>1_\<V>\<^sub>3': "\<forall>x \<in> ?V. \<V>\<^sub>3' (base.rename id_subst x) = \<V>\<^sub>1 x \<cdot>\<tau>? id_subst"
    using \<V>\<^sub>1_\<V>\<^sub>3
    unfolding rename_id_subst
    by simp

  have E_type_preserving: "\<V>\<^sub>1 \<turnstile> id_subst : \<V>\<^sub>3' on E"
    using
      E_env base.type_preserving_on_rename[OF base_exists_nonground
        base.is_renaming_id_subst E_env \<V>\<^sub>1_\<V>\<^sub>3']
    by (rule conjI)

  have D_type_preserving: "\<V>\<^sub>2 \<turnstile> \<rho> : \<V>\<^sub>3' on D"
    using
      D_env base.type_preserving_on_rename[OF base_exists_nonground \<rho>_renaming D_env \<V>\<^sub>2_\<V>\<^sub>3]
    by (rule conjI)

  have E_\<gamma>: "\<forall>x \<in> clause.vars E. x \<cdot>v id_subst \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>1"
    using \<gamma>\<^sub>1_\<gamma> base.subset_dependency_closure
    by auto

  have D_\<gamma>: "\<forall>x \<in> clause.vars D. x \<cdot>v \<rho> \<odot> \<gamma> = x \<cdot>v \<gamma>\<^sub>2"
    using \<gamma>\<^sub>2_\<gamma> base.subset_dependency_closure
    by blast

  have welltyped: "clause.is_welltyped \<V>\<^sub>3' (E \<cdot> id_subst + D \<cdot> \<rho>)"
    using
      clause.is_welltyped_replace_\<V>[OF _ E_welltyped, of \<V>\<^sub>3'] \<V>\<^sub>1_\<V>\<^sub>3
      clause.is_welltyped_subst_stability[OF D_type_preserving D_welltyped]
    by auto

  have grounding: "clause.is_ground ((E \<cdot> id_subst + D \<cdot> \<rho>) \<cdot> \<gamma>)"
    using
      E_grounding D_grounding clause.subst_eq[of E \<gamma> \<gamma>\<^sub>1] clause.subst_eq[of D "\<rho> \<odot> \<gamma>" \<gamma>\<^sub>2]
      E_\<gamma> D_\<gamma>
    by simp

  have
    "base.type_preserving_within
      (base.dependency_closure \<V>\<^sub>3' (clause.vars E \<union> base.rename \<rho> ` clause.vars D)) \<V>\<^sub>3' \<gamma>"
  proof (rule base.type_preserving_on_merged_environment[OF base_exists_nonground \<rho>_renaming
          E_env D_env \<V>\<^sub>1_\<V>\<^sub>3 \<V>\<^sub>2_\<V>\<^sub>3 _ \<gamma>_V _ \<gamma>_W])

    show "\<forall>x \<in> ?V. base_is_ground (x \<cdot>v \<gamma>)"
      using
        base.dependency_closure_grounded[OF _ \<gamma>\<^sub>1_type_preserving] \<gamma>\<^sub>1_\<gamma>
        clause.vars_grounded_if_is_grounding[OF E_grounding]
      by simp

    show "\<forall>x \<in> ?W. base_is_ground (x \<cdot>v \<rho> \<odot> \<gamma>)"
      using
        base.dependency_closure_grounded[OF _ \<gamma>\<^sub>2_type_preserving] \<gamma>\<^sub>2_\<gamma>
        clause.vars_grounded_if_is_grounding[OF D_grounding]
      by simp
  qed

  then have type_preserving:
    "base.type_preserving_within
      (base.dependency_closure \<V>\<^sub>3' (clause.vars (E \<cdot> id_subst + D \<cdot> \<rho>))) \<V>\<^sub>3' \<gamma>"
    using clause.rename_variables[OF \<rho>_renaming]
    by simp

  have "\<forall>y \<in> clause.vars D. base.rename \<rho> y \<notin> clause.vars E"
    using \<rho> base_exists_nonground base.subset_dependency_closure
    unfolding base.renames_apart_def
    by blast

  then have rename_apart: "clause.vars (E \<cdot> id_subst) \<inter> clause.vars (D \<cdot> \<rho>) = {}"
    unfolding clause.rename_variables[OF \<rho>_renaming]
    by auto

  have \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>3' (E \<cdot> id_subst + D \<cdot> \<rho>) \<gamma>"
    using
      clause.is_typed_ground_instanceI[OF welltyped grounding
        clause.is_welltyped_imp_welltyped_env_on[OF welltyped] type_preserving] .

  show thesis
    using
      that[OF base.is_renaming_id_subst \<rho>_renaming rename_apart \<V>\<^sub>1_\<V>\<^sub>3' \<V>\<^sub>2_\<V>\<^sub>3
        E_type_preserving D_type_preserving \<gamma> E_\<gamma> D_\<gamma>] .
qed


subsection \<open>Ground instances of inferences\<close>

text \<open>The ground instances of a typed clause are given by groundings that preserve the types of
  its variables and their dependencies.\<close>

sublocale groundable_nonground_clause where is_ground_instance = clause.is_typed_ground_instance
  by unfold_locales simp

sublocale inference_grounding_lifting
  by unfold_locales

text \<open>The premises of an inference are renamed apart before they are grounded. Their environments
  are not needed for that.\<close>

abbreviation renamed_apart_premises ::
  "('a, 'v, 'ty) typed_clause list \<Rightarrow> 'a clause list \<Rightarrow> bool" where
  "renamed_apart_premises Ps Ps' \<equiv>
    case Ps of
      [(_, D)] \<Rightarrow> Ps' = [D]
    | [(_, D), (_, E)] \<Rightarrow> \<exists>\<rho>\<^sub>1 \<rho>\<^sub>2.
        base.is_renaming \<rho>\<^sub>1 \<and> base.is_renaming \<rho>\<^sub>2 \<and>
        clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {} \<and>
        Ps' = [D \<cdot> \<rho>\<^sub>2, E \<cdot> \<rho>\<^sub>1]
    | _ \<Rightarrow> False"

text \<open>A ground instance of an inference grounds its renamed premises and its conclusion with one
  grounding. The grounding gives a ground instance of the typed conclusion.\<close>

abbreviation is_inference_ground_instance where
  "is_inference_ground_instance \<iota> \<iota>\<^sub>G \<gamma> \<equiv>
    case concl_of \<iota> of (\<V>, C) \<Rightarrow> \<exists>Ps.
      renamed_apart_premises (prems_of \<iota>) Ps \<and>
      inference.is_ground (Infer Ps C \<cdot>\<iota> \<gamma>) \<and>
      \<iota>\<^sub>G = inference.to_ground (Infer Ps C \<cdot>\<iota> \<gamma>) \<and>
      clause.is_typed_ground_instance \<V> C \<gamma>"

definition inference_ground_instances where
  "inference_ground_instances \<iota> = {\<iota>\<^sub>G | \<iota>\<^sub>G \<gamma>. is_inference_ground_instance \<iota> \<iota>\<^sub>G \<gamma>}"

lemma one_premise_inference_ground_instance:
  assumes "clause.is_ground (D \<cdot> \<gamma>)" "clause.is_typed_ground_instance \<V> C \<gamma>"
  shows
    "Infer [clause.to_ground (D \<cdot> \<gamma>)] (clause.to_ground (C \<cdot> \<gamma>)) \<in>
      inference_ground_instances (Infer [(\<V>', D)] (\<V>, C))"
  unfolding inference_ground_instances_def mem_Collect_eq
  using assms
  by auto

text \<open>A conclusion obtained by a typed IMGU that absorbs the grounding of the premise is a typed
  ground instance if its variables are variables of the premise.\<close>

lemma imgu_inference_ground_instance:
  assumes
    \<gamma>: "clause.is_typed_ground_instance \<V> D \<gamma>" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>" and
    range_vars: "clause.range_vars \<mu> \<subseteq> base.dependency_closure \<V> (clause.vars D)" and
    C: "clause.vars C \<subseteq> clause.vars D" and
    C_\<mu>: "clause.is_welltyped (\<V> \<cdot>\<V> \<mu>) (C \<cdot> \<mu>)"
  shows
    "Infer [clause.to_ground (D \<cdot> \<gamma>)] (clause.to_ground (C \<cdot> \<gamma>)) \<in>
      inference_ground_instances (Infer [(\<V>, D)] (\<V> \<cdot>\<V> \<mu>, C \<cdot> \<mu>))"
  using
    one_premise_inference_ground_instance[OF clause.is_typed_ground_instanceD(2)[OF \<gamma>]
      clause.is_typed_ground_instance_imgu[OF \<gamma> \<mu>_\<gamma> range_vars C C_\<mu>]]
  unfolding clause.subst_comp_subst[symmetric] \<mu>_\<gamma> .

lemma inference_ground_instanceI:
  assumes
    "renamed_apart_premises Ps Ps'"
    "inference.is_ground (Infer Ps' C \<cdot>\<iota> \<gamma>)"
    "clause.is_typed_ground_instance \<V> C \<gamma>"
  shows "inference.to_ground (Infer Ps' C \<cdot>\<iota> \<gamma>) \<in> inference_ground_instances (Infer Ps (\<V>, C))"
  unfolding inference_ground_instances_def
  using assms
  by auto

lemma two_premise_inference_ground_instance:
  assumes
    "base.is_renaming \<rho>\<^sub>1"
    "base.is_renaming \<rho>\<^sub>2"
    "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
    "clause.is_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>)"
    "clause.is_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)" and
    C: "clause.is_typed_ground_instance \<V>\<^sub>3 C \<gamma>"
  shows
    "Infer [clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<gamma>)]
      (clause.to_ground (C \<cdot> \<gamma>)) \<in>
      inference_ground_instances (Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C))"
proof -

  have "renamed_apart_premises [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] [D \<cdot> \<rho>\<^sub>2, E \<cdot> \<rho>\<^sub>1]"
    using assms(1-3)
    by auto

  moreover have "inference.is_ground (Infer [D \<cdot> \<rho>\<^sub>2, E \<cdot> \<rho>\<^sub>1] C \<cdot>\<iota> \<gamma>)"
    using assms(4, 5) clause.is_typed_ground_instanceD(2)[OF C]
    by simp

  ultimately have
    "inference.to_ground (Infer [D \<cdot> \<rho>\<^sub>2, E \<cdot> \<rho>\<^sub>1] C \<cdot>\<iota> \<gamma>) \<in>
      inference_ground_instances (Infer [(\<V>\<^sub>2, D), (\<V>\<^sub>1, E)] (\<V>\<^sub>3, C))"
    by (rule inference_ground_instanceI[OF _ _ C])

  then show ?thesis
    by simp
qed

lemma concl_of_inference_ground_instance:
  assumes "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"
  shows "concl_of \<iota>\<^sub>G \<in> ground_instances (concl_of \<iota>)"
proof -

  obtain \<V> C where C: "concl_of \<iota> = (\<V>, C)"
    by fastforce

  show ?thesis
    using assms
    unfolding inference_ground_instances_def ground_instances_def C
    by auto
qed

text \<open>The ground instances of an inference do not depend on the environments of its premises.
  An environment of the conclusion with at least the ground instances of the given one gives at
  least the same ground instances of the inference.\<close>

lemma inference_ground_instances_subset:
  assumes
    "\<And>\<V> C \<gamma>. concl_of \<iota> = (\<V>, C) \<Longrightarrow>
      clause.is_typed_ground_instance \<V> C \<gamma> \<Longrightarrow> clause.is_typed_ground_instance \<V>' C \<gamma>"
  shows
    "inference_ground_instances \<iota> \<subseteq> inference_ground_instances (map_inference (Pair \<V>' \<circ> snd) \<iota>)"
proof (rule subsetI)
  fix \<iota>\<^sub>G
  assume "\<iota>\<^sub>G \<in> inference_ground_instances \<iota>"

  then obtain \<gamma> where \<iota>\<^sub>G_\<gamma>: "is_inference_ground_instance \<iota> \<iota>\<^sub>G \<gamma>"
    unfolding inference_ground_instances_def mem_Collect_eq
    by (elim exE conjE) (simp only:)

  obtain \<V> C where concl: "concl_of \<iota> = (\<V>, C)"
    by (cases "concl_of \<iota>")

  from \<iota>\<^sub>G_\<gamma> obtain Ps where
    renamed: "renamed_apart_premises (prems_of \<iota>) Ps" and
    ground: "inference.is_ground (Infer Ps C \<cdot>\<iota> \<gamma>)" and
    \<iota>\<^sub>G: "\<iota>\<^sub>G = inference.to_ground (Infer Ps C \<cdot>\<iota> \<gamma>)" and
    C_\<gamma>: "clause.is_typed_ground_instance \<V> C \<gamma>"
    unfolding concl prod.case
    by blast

  have renamed': "renamed_apart_premises (map (Pair \<V>' \<circ> snd) (prems_of \<iota>)) Ps"
  proof (cases "prems_of \<iota>" rule: remdups_adj.cases)
    case 1

    then show ?thesis
      using renamed
      by simp
  next
    case (2 P)

    then show ?thesis
      using renamed
      by (cases P) simp
  next
    case (3 P P' Ps')

    then show ?thesis
      using renamed
      by (cases P; cases P'; cases Ps') auto
  qed

  have concl': "concl_of (map_inference (Pair \<V>' \<circ> snd) \<iota>) = (\<V>', C)"
    using concl
    by (simp add: inference.map_sel)

  have prems': "prems_of (map_inference (Pair \<V>' \<circ> snd) \<iota>) = map (Pair \<V>' \<circ> snd) (prems_of \<iota>)"
    by (simp add: inference.map_sel)

  have C_\<gamma>': "clause.is_typed_ground_instance \<V>' C \<gamma>"
    using assms[OF concl C_\<gamma>] .

  show "\<iota>\<^sub>G \<in> inference_ground_instances (map_inference (Pair \<V>' \<circ> snd) \<iota>)"
    using renamed' ground \<iota>\<^sub>G C_\<gamma>'
    unfolding inference_ground_instances_def mem_Collect_eq concl' prems' prod.case
    by blast
qed

end

end
