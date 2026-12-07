theory Superposition_Soundness
  imports
    Grounded_Superposition
    Ground_Superposition_Soundness
begin


section \<open>Soundness\<close>

context grounded_superposition_calculus
begin

named_notation entails_F: lifting.entails_\<G>

lemma eq_resolution_sound:
  assumes "eq_resolution D C"
  shows "{D} \<TTurnstile>\<^sub>F {C}"
  using assms
proof (cases rule: eq_resolution.cases)
  case (eq_resolutionI \<V>' \<mu> t t' D l D' C \<V>)

  show ?thesis
    unfolding eq_resolutionI(1, 2, 10)
  proof (rule entails_if_ground_instance_entails[OF
        is_typed_imgu_type_preserving_on_clause[OF eq_resolutionI(3)] eq_resolutionI(6)])
    fix \<gamma>

    show "ground.G_entails {clause.to_ground (D \<cdot> \<mu> \<cdot> \<gamma>)} {clause.to_ground (C \<cdot> \<gamma>)}"
      using ground.eq_resolution_entails term.is_typed_imgu_unifies_pair[OF eq_resolutionI(3)]
      unfolding eq_resolutionI(7-9)
      by simp
  qed
qed

lemma eq_factoring_sound:
  assumes "eq_factoring D C"
  shows "{D} \<TTurnstile>\<^sub>F {C}"
  using assms
proof (cases rule: eq_factoring.cases)
  case (eq_factoringI \<V>' \<mu> t\<^sub>1 t\<^sub>2 D l\<^sub>1 t\<^sub>1' l\<^sub>2 D' t\<^sub>2' C \<V>)

  show ?thesis
    unfolding eq_factoringI(1, 2, 12)
  proof (rule entails_if_ground_instance_entails[OF
        is_typed_imgu_type_preserving_on_clause[OF eq_factoringI(3)] eq_factoringI(7)])
    fix \<gamma>

    show "ground.G_entails {clause.to_ground (D \<cdot> \<mu> \<cdot> \<gamma>)} {clause.to_ground (C \<cdot> \<gamma>)}"
      using ground.eq_factoring_entails term.is_typed_imgu_unifies_pair[OF eq_factoringI(3)]
      unfolding eq_factoringI(8-11)
      by (simp add: add_mset_commute)
  qed
qed

lemma superposition_sound:
  assumes "superposition D E C"
  shows "{D, E} \<TTurnstile>\<^sub>F {C}"
  using assms
proof (cases rule: superposition.cases)
  case (superpositionI \<P> t\<^sub>1 \<rho>\<^sub>1 \<rho>\<^sub>2 E D \<V>\<^sub>3' \<mu> t\<^sub>2 l\<^sub>1 l\<^sub>2 c\<^sub>1 t\<^sub>1' t\<^sub>2' \<V>\<^sub>1 \<V>\<^sub>2 E' D' C \<V>\<^sub>3)

  show ?thesis
    unfolding superpositionI(1-3, 30)
  proof (rule entails_if_renamed_ground_instances_entail[OF
        is_typed_imgu_type_preserving_on_clause[OF superpositionI(9)]
        superpositionI(19, 20, 23, 24)])
    fix \<gamma>

    from superpositionI(4) consider "\<P> = Pos" | "\<P> = Neg"
      by blast

    then show
      "ground.G_entails
        {clause.to_ground (D \<cdot> \<rho>\<^sub>2 \<cdot> \<mu> \<cdot> \<gamma>), clause.to_ground (E \<cdot> \<rho>\<^sub>1 \<cdot> \<mu> \<cdot> \<gamma>)}
        {clause.to_ground (C \<cdot> \<gamma>)}"
      using ground.superposition_entails term.is_typed_imgu_unifies_pair[OF superpositionI(9)]
      unfolding superpositionI(25-29)
      by cases simp_all
  qed
qed

sublocale sound_inference_system inferences "\<bottom>\<^sub>F" "(\<TTurnstile>\<^sub>F)"
proof unfold_locales
  fix \<iota>
  assume "\<iota> \<in> inferences"

  then show "set (prems_of \<iota>) \<TTurnstile>\<^sub>F {concl_of \<iota>}"
    using eq_factoring_sound eq_resolution_sound superposition_sound
    unfolding inferences_def
    by auto
qed

end

sublocale superposition_calculus \<subseteq> sound_inference_system inferences "\<bottom>\<^sub>F" entails_\<G>
proof unfold_locales

  obtain select\<^sub>G where "select\<^sub>G \<in> select\<^sub>G\<^sub>s"
    using Q_nonempty
    by blast

  then interpret grounded_superposition_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  fix \<iota>
  assume "\<iota> \<in> inferences"

  then show "entails_\<G> (set (prems_of \<iota>)) {concl_of \<iota>}"
    unfolding entails_def
    using sound
    by blast
qed

end
