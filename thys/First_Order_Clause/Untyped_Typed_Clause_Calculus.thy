theory Untyped_Typed_Clause_Calculus
  imports
    Grounded_Typed_Clause_Calculus
    Untyped_Calculus
    Abstract_Substitution.Single_Type_Substitution
begin


section \<open>Typed clauses of a single type\<close>

locale single_typed_clause =
  groundable_typed_clause where sub_is_welltyped = sub_is_welltyped +
  base: base_single_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped
  for sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" +
  assumes sub_is_welltyped_the_type_env: "\<And>a. sub_is_welltyped base.the_type_env a"
begin

named_notation the_type_env: base.the_type_env

lemma clause_is_welltyped_the_type_env [simp]: "clause.is_welltyped \<V>! C"
  unfolding clause.is_welltyped_def literal.is_welltyped_def
  using sub_is_welltyped_the_type_env
  by simp

lemma clause_type_preserving_on_dependencies_the_type_env [simp]:
  "\<V>! \<turnstile> \<sigma> : \<V>! on C"
  by (simp add: base.welltyped_env_on_the_type base.type_preserving_on_the_type_env)

lemma inference_ground_instances_subset_the_type_env:
  "inference_ground_instances \<iota> \<subseteq>
    inference_ground_instances (map_inference (Pair \<V>!) (remove_types \<iota>))"
proof -

  have "inference_ground_instances \<iota> \<subseteq> inference_ground_instances (map_inference (Pair \<V>! \<circ> snd) \<iota>)"
  proof (rule inference_ground_instances_subset)
    fix \<V> C \<gamma>
    assume "clause.is_typed_ground_instance \<V> C \<gamma>"

    then show "clause.is_typed_ground_instance \<V>! C \<gamma>"
      using clause_is_welltyped_the_type_env clause_type_preserving_on_dependencies_the_type_env
      by blast
  qed

  then show ?thesis
    by (simp add: inference.map_comp)
qed

end


section \<open>Untyped calculi of typed clause calculi\<close>

locale untyped_typed_clause_calculus =
  single_typed_clause where sub_is_welltyped = sub_is_welltyped +
  complete_typed_clause_calculus_lifting where sub_is_welltyped = sub_is_welltyped +
  untyped: untyped_inference_system where
    typed_inferences = inferences and \<V> = base.the_type_env and inferences = untyped_inferences
  for
    sub_is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'a \<Rightarrow> bool" and
    untyped_inferences +
  assumes inferences_sound:
    "\<And>\<iota>. \<iota> \<in> inferences \<Longrightarrow> entails_\<G> (set (prems_of \<iota>)) {concl_of \<iota>}"
begin

sublocale sound_inference_system inferences "\<bottom>\<^sub>F" entails_\<G>
  using inferences_sound
  by unfold_locales

sublocale_ext untyped: untyped_complete_calculus where
  \<V> = "\<V>!" and bottom = "{{#}}" and inferences = untyped_inferences
  via calculus \<mapsto> typed: calculus
proof unfold_locales

  show "\<exists>C. (\<V>!, C) \<in> \<bottom>\<^sub>F"
    by blast
next
  fix \<iota> N
  assume
    \<iota>: "\<iota> \<in> inferences" and
    "set (prems_of \<iota>) \<subseteq> range (Pair \<V>!)"
    "remove_types \<iota> \<in> {\<iota>. map_inference (Pair \<V>!) \<iota> \<in> Red_I_\<G> (Pair \<V>! ` N)}"

  then have Red_I: "map_inference (Pair \<V>!) (remove_types \<iota>) \<in> Red_I_\<G> (Pair \<V>! ` N)"
    by (simp only: mem_Collect_eq)

  show "\<iota> \<in> Red_I_\<G> (Pair \<V>! ` N)"
    unfolding Red_I_\<G>_def
  proof (rule INT_I)
    fix select\<^sub>G
    assume "select\<^sub>G \<in> select\<^sub>G\<^sub>s"

    then have
      "map_inference (Pair \<V>!) (remove_types \<iota>) \<in>
        Red_I_\<G>_q select\<^sub>G (Pair \<V>! ` N)"
      using Red_I
      unfolding Red_I_\<G>_def
      by blast

    then show "\<iota> \<in> Red_I_\<G>_q select\<^sub>G (Pair \<V>! ` N)"
      using \<iota> inference_ground_instances_subset_the_type_env[of \<iota>]
      unfolding Red_I_\<G>_q_def option.sel mem_Collect_eq
      by blast
  qed
next

  show "{{#}} \<equiv> {C. (\<V>!, C) \<in> \<bottom>\<^sub>F}"
    by (rule eq_reflection) blast
qed

sublocale_ext untyped: untyped_sound_inference_system
  via untyped: untyped_consequence_relation, untyped: untyped_inference_system
  by unfold_locales

end

end
