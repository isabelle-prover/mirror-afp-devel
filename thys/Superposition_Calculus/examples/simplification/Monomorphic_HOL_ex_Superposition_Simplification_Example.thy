theory Monomorphic_HOL_ex_Superposition_Simplification_Example
  imports
    Superposition_Calculus_Instances.Monomorphic_HOL_ex_Superposition
    Superposition_Calculus_Simplification.Superposition_Simplification
    Sorted_Free_Term_Examples.Monomorphic_HOL_ex_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Simplification on monomorphic binary trees\<close>

text \<open>The calculus of \<open>Monomorphic_HOL_ex_Superposition_Example\<close>, interpreted again as explained in
  \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation example: trm_superposition_clause where
  base_welltyped = "trm.welltyped (simple_sig from_nat)" and
  welltyped = "trm.view_welltyped (simple_sig from_nat)"
  by unfold_locales

interpretation example: trm_superposition_calculus where
  base_welltyped = "trm.welltyped (simple_sig from_nat)" and
  welltyped = "trm.view_welltyped (simple_sig from_nat)" and
  less\<^sub>t = example.trm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

text \<open>The simplification rules and the derivations with them, as in
  \<open>Monomorphic_Superposition_Simplification_Example\<close>.\<close>

thm
  example.subsumption.rule_redundant
  example.subsumption_if_strictly_generalizes
  example.demodulation.rule_redundant
  example.demodulation.rule_sound
  example.tautology.rule_redundant
  example.subsumption_resolution.rule_redundant
  example.subsumption_resolution.rule_sound
  example.duplicate_literal_deletion.rule_redundant
  example.duplicate_literal_deletion.rule_sound
  example.reflexive_literal_deletion.rule_redundant
  example.reflexive_literal_deletion.rule_sound
  example.saturation_steps_sound
  example.saturation_steps_complete

end
