theory Polymorphic_Ordered_Resolution_Example
  imports
    Typed_Ordered_Resolution_Instances.Polymorphic_Ordered_Resolution
    Sorted_Free_Term_Examples.Polymorphic_Nonground_Term_Type_System_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Ordered resolution on polymorphic terms\<close>

text \<open>The calculus for the polymorphic lists of integers, with the Knuth--Bendix order of the
  example and the selection of a maximal negative literal. The clauses come first: they register
  the strict generalization of the example's clauses as a tiebreaker, under the name the calculus
  uses.\<close>

interpretation example: pterm_ordered_resolution_clause where
  base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped
  by unfold_locales

text \<open>The parameters are supplied as in \<open>Monomorphic_Ordered_Resolution_Example\<close>; the base
  typing covers types and terms, the view typing the terms of the clauses.\<close>

interpretation example: pterm_ordered_resolution_calculus where
  base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped and
  less\<^sub>t = example.pterm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The ground calculus, with the Knuth--Bendix order of the example on the ground terms.\<close>

interpretation ground_example: ground_ordered_resolution_calculus_select_by where
  less\<^sub>t = example.pgterm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
