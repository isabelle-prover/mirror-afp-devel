theory Ordered_Resolution_Soundness
  imports
    Grounded_Ordered_Resolution
    Ground_Ordered_Resolution_Soundness
begin


section \<open>Soundness\<close>

context grounded_ordered_resolution_calculus
begin

named_notation entails_F: lifting.entails_\<G>

lemma factoring_sound:
  assumes "factoring D C"
  shows "{D} \<TTurnstile>\<^sub>F {C}"
  using assms
proof (cases rule: factoring.cases)
  case (factoringI \<V>' \<mu> t\<^sub>1 t\<^sub>2 D l\<^sub>1 l\<^sub>2 D' C \<V>)

  show ?thesis
    unfolding factoringI(1, 2, 11)
  proof (rule entails_if_ground_instance_entails[OF
        is_typed_imgu_type_preserving_on_clause[OF factoringI(3)] factoringI(6)])
    fix \<gamma>

    show "ground.G_entails {clause.to_ground (D \<cdot> \<mu> \<cdot> \<gamma>)} {clause.to_ground (C \<cdot> \<gamma>)}"
      using ground.factoring_entails term.is_typed_imgu_unifies_pair[OF factoringI(3)]
      unfolding factoringI(7-10)
      by simp
  qed
qed

lemma resolution_sound:
  assumes "resolution D E C"
  shows "{D, E} \<TTurnstile>\<^sub>F {C}"
  using assms
proof (cases rule: resolution.cases)
  case (resolutionI \<rho>\<^sub>1 \<rho>\<^sub>2 E D \<V>\<^sub>3' \<mu> t\<^sub>1 t\<^sub>2 l\<^sub>1 l\<^sub>2 \<V>\<^sub>1 \<V>\<^sub>2 E' D' C \<V>\<^sub>3)

  show ?thesis
    unfolding resolutionI(1-3, 24)
  proof (rule entails_if_renamed_ground_instances_entail[OF
        is_typed_imgu_type_preserving_on_clause[OF resolutionI(7)] resolutionI(13, 14, 17, 18)])
    fix \<gamma>

    show
      "ground.G_entails
        {clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu> \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu> \<cdot> \<gamma>)}
        {clause.to_ground (C \<cdot> \<gamma>)}"
      using ground.resolution_entails term.is_typed_imgu_unifies_pair[OF resolutionI(7)]
      unfolding resolutionI(19-23)
      by simp
  qed
qed

sublocale sound_inference_system inferences "\<bottom>\<^sub>F" "(\<TTurnstile>\<^sub>F)"
proof unfold_locales
  fix \<iota>
  assume "\<iota> \<in> inferences"

  then show "set (prems_of \<iota>) \<TTurnstile>\<^sub>F {concl_of \<iota>}"
    using factoring_sound resolution_sound
    unfolding inferences_def
    by auto
qed

end

sublocale ordered_resolution_calculus \<subseteq> sound_inference_system inferences "\<bottom>\<^sub>F" entails_\<G>
proof unfold_locales

  obtain select\<^sub>G where "select\<^sub>G \<in> select\<^sub>G\<^sub>s"
    using Q_nonempty
    by blast

  then interpret grounded_ordered_resolution_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  fix \<iota>
  assume "\<iota> \<in> inferences"

  then show "entails_\<G> (set (prems_of \<iota>)) {concl_of \<iota>}"
    unfolding entails_def
    using sound
    by blast
qed

end
