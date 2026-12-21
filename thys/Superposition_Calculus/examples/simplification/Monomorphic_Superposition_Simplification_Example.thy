theory Monomorphic_Superposition_Simplification_Example
  imports
    Superposition_Calculus_Instances.Monomorphic_Superposition
    Superposition_Calculus_Simplification.Superposition_Simplification
    Sorted_Free_Term_Examples.Monomorphic_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Simplification on monomorphic first-order terms\<close>

text \<open>The calculus of \<open>Monomorphic_Superposition_Example\<close>, interpreted again as explained there.\<close>

interpretation example: term_superposition_clause where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped
  by unfold_locales

interpretation example: term_superposition_calculus where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped and
  less\<^sub>t = example.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

text \<open>Subsumption, demodulation, tautology deletion, subsumption resolution, duplicate literal
  deletion and reflexive literal deletion are simplification rules: each makes the clause that it
  removes redundant, given its side premises and the clauses that it adds, and the added clauses
  follow from the side premises and the removed clause. Derivations that add conclusions of
  inferences and apply these rules are sound, and the fair ones are refutationally complete.\<close>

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
