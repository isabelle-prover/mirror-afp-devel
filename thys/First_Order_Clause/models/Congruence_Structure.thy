theory Congruence_Structure
  imports
    Structure_Congruence
    Congruence_Classes
begin


section \<open>From congruences to structures\<close>

text \<open>The models of a set of typed clauses correspond to the congruences on the ground terms that
  entail its ground instances. The kernel of a model is such a congruence, for every carrier type
  (\<^locale>\<open>structure_congruence\<close>). Conversely, a congruence on the ground terms gives the
  structure of its classes (\<^locale>\<open>congruence_classes\<close>), which needs that the views of the
  variables are viewable in every expression that contains them. For the clauses of
  \<^locale>\<open>clause_structures\<close>, it is a structure of the clauses that satisfies every clause
  whose ground instances the congruence entails.\<close>

locale congruence_structure =
  clause_structures where subst = subst and apply_ground_context = apply_ground_context +
  congruence_classes where subst = subst and apply_ground_context = apply_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G"
begin

sublocale "class": structure_congruence where
  eval = class_eval and is_valid_value = class_is_valid_value and has_type = class_has_type
  by unfold_locales

text \<open>The typed representatives of a typed valuation of a clause give a ground instance of it.\<close>

lemma obtain_typed_ground_instance:
  assumes
    C: "clause.is_welltyped \<V> C" and
    env: "term.base.welltyped_env_on (clause.vars C) \<V>" and
    \<alpha>: "class.typed_valuation_on (term.base.dependency_closure \<V> (clause.vars C)) \<V> \<alpha>"
  obtains \<gamma> where
    "\<And>x. x \<in> clause.vars C \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x"
    "clause.is_typed_ground_instance \<V> C \<gamma>"
proof (cases term.exists_nonground)
  case False

  then have "clause.vars C = {}"
    using clause.is_ground_imp
    unfolding term.base_exists_nonground_iff_exists_nonground[symmetric]
      clause.base_exists_nonground_iff_exists_nonground
    by blast

  then show ?thesis
    using that C env clause.vars_grounded_iff_is_grounding[of C id_subst]
    by auto
next
  case exists_nonground: True

  obtain \<gamma> where
    \<gamma>: "\<And>x. x \<in> term.base.dependency_closure \<V> (clause.vars C) \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x" and
    type_preserving:
      "term.base.type_preserving_within (term.base.dependency_closure \<V> (clause.vars C)) \<V> \<gamma>"
    using obtain_typed_representatives[OF exists_nonground clause.finite_vars \<alpha>]
    by blast

  have vars_C: "clause.vars C \<subseteq> term.base.dependency_closure \<V> (clause.vars C)"
    by (rule term.base.subset_dependency_closure)

  have "clause.is_ground (C \<cdot> \<gamma>)"
    using
      \<gamma> vars_C valid_class_member(1)[OF exists_nonground] \<alpha>
      clause.vars_grounded_iff_is_grounding
    unfolding class.typed_valuation_on_def
    by blast

  then show ?thesis
    using that \<gamma> vars_C C env type_preserving
    by blast
qed

text \<open>The class structure satisfies every clause whose ground instances the relation entails: a
  typed valuation has typed representatives, and they give a ground instance. The values of the
  sides of a literal are the classes of the sides of the ground literal.\<close>

theorem class_structure_models:
  assumes
    refl: "refl I" and
    entails: "upair ` I \<TTurnstile>s \<Union> (ground_instances ` N)"
  shows "class.models N"
  unfolding class.models_def
proof (intro ballI)
  fix \<C>
  assume \<C>: "\<C> \<in> N"

  obtain \<V> C where \<C>_def: "\<C> = (\<V>, C)"
    by fastforce

  show "class.satisfies \<C>"
    unfolding \<C>_def class.satisfies_Pair
  proof (intro impI allI)
    fix \<alpha>
    assume
      C: "clause.is_welltyped \<V> C" and
      \<V>: "term.base.welltyped_env_on (clause.vars C) \<V>" and
      \<alpha>: "class.typed_valuation_on (term.base.dependency_closure \<V> (clause.vars C)) \<V> \<alpha>"

    obtain \<gamma> where
      \<gamma>: "\<And>x. x \<in> clause.vars C \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x" and
      ground_instance: "clause.is_typed_ground_instance \<V> C \<gamma>"
      using obtain_typed_ground_instance[OF C \<V> \<alpha>]
      by blast

    note C_\<gamma>_ground = clause.is_typed_ground_instanceD(2)[OF ground_instance]

    have "clause.to_ground (C \<cdot> \<gamma>) \<in> ground_instances (\<V>, C)"
      using ground_instance
      unfolding ground_instances_def
      by auto

    then have "upair ` I \<TTurnstile> clause.to_ground (C \<cdot> \<gamma>)"
      using entails \<C>
      unfolding \<C>_def true_clss_def
      by blast

    then have "class.true_under (\<lambda>x. class_eval (x \<cdot>v \<gamma>) \<alpha>) C"
      using class.kernel_entails_subst_iff[OF C_\<gamma>_ground]
      unfolding class_kernel[OF refl]
      by blast

    moreover have "class_eval (x \<cdot>v \<gamma>) \<alpha> = \<alpha> x" if x: "x \<in> clause.vars C" for x
    proof -

      obtain u where "\<alpha> x = class_of u"
        using x \<alpha> term.base.subset_dependency_closure
        unfolding class.typed_valuation_on_def class_is_valid_value_def
        by blast

      then show ?thesis
        using \<gamma>[OF x] class_eval_ground class_of_eq_if_in in_class_of_iff
        by simp
    qed

    ultimately show "class.true_under \<alpha> C"
      using class.true_under_cong[of C \<alpha> "\<lambda>x. class_eval (x \<cdot>v \<gamma>) \<alpha>"]
      by blast
  qed
qed

end

end
