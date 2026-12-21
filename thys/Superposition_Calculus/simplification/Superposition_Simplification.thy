theory Superposition_Simplification
  imports
    Superposition_Calculus.Superposition_Soundness
    Superposition_Calculus.Superposition_Completeness
    Superposition_Demodulation
    Superposition_Subsumption
begin


section \<open>Saturation with simplification\<close>

text \<open>A saturation step adds the conclusion of an inference or applies a simplification rule: it
  deletes a subsumed clause, a tautology or a duplicate or reflexive negative literal, rewrites a
  clause by demodulation, or shortens a clause by subsumption resolution. Each rule is a
  simplification rule, so their union is one too, and the calculus with these steps is sound and
  dynamically complete (\<^locale>\<open>simplifying_saturation_steps\<close>).\<close>

context superposition_calculus
begin

definition simplification where
  "simplification =
    subsumption \<squnion> subsumption_resolution \<squnion> duplicate_literal_deletion \<squnion> tautology \<squnion>
    reflexive_literal_deletion \<squnion> demodulation"

sublocale_ext simplifying_saturation_steps where simplify = simplification
  via dynamically_complete_calculus, sound_inference_system
proof unfold_locales
  fix D C Cs
  assume "simplification D C Cs"

  then show "C \<in> Red_F (D \<union> Cs)"
    unfolding simplification_def sup_apply sup_bool_def
    using
      subsumption.rule_redundant subsumption_resolution.rule_redundant
      duplicate_literal_deletion.rule_redundant tautology.rule_redundant
      reflexive_literal_deletion.rule_redundant demodulation.rule_redundant
    by blast
next
  fix D C Cs
  assume "simplification D C Cs"

  then show "entails_\<G> (insert C D) Cs"
    unfolding simplification_def sup_apply sup_bool_def
    using
      subsumption.rule_sound subsumption_resolution.rule_sound
      duplicate_literal_deletion.rule_sound tautology.rule_sound
      reflexive_literal_deletion.rule_sound demodulation.rule_sound
    by blast
qed

end

end
