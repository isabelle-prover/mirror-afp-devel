theory Polymorphic_Superposition_Example
  imports
    Superposition_Calculus_Instances.Polymorphic_Superposition
    Sorted_Free_Term_Examples.Polymorphic_Nonground_Term_Type_System_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Superposition on polymorphic terms\<close>

text \<open>The calculus for the polymorphic lists of integers, with the Knuth--Bendix order of the
  example and the selection of a maximal negative literal. The clauses come first: they register
  the strict generalization of the example's clauses as a tiebreaker, under the name the calculus
  uses.\<close>

interpretation example: pterm_superposition_clause where
  base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped
  by unfold_locales

text \<open>The parameters are supplied as in \<open>Monomorphic_Superposition_Example\<close>; the base typing
  covers types and terms, the view typing the terms of the clauses.\<close>

interpretation example: pterm_superposition_calculus where
  base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped and
  less\<^sub>t = example.pterm.view_less and
  select_by = select_max and tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The ground calculus, with the Knuth--Bendix order of the example on the ground terms.\<close>

interpretation ground_example: pgterm_ground_superposition_calculus where
  less\<^sub>t = example.pgterm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
