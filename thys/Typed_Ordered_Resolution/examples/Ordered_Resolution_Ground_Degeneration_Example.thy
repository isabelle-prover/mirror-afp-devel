theory Ordered_Resolution_Ground_Degeneration_Example
  imports
    Typed_Ordered_Resolution_Instances.Ordered_Resolution_Ground_Term_Degeneration
    Sorted_Free_Term_Instances.Untyped_Term
    Sorted_Free_Term_Examples.Monomorphic_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Ordered resolution on untyped ground first-order terms\<close>

text \<open>The untyped calculus on the ground terms of the symbols of the monomorphic example, with the
  Knuth--Bendix order of the example and the selection of a maximal negative literal. The clauses
  come first: they register the strict generalization of the clauses as a tiebreaker, under the
  name the calculus uses.\<close>

interpretation untyped_ground_example: gterm_ordered_resolution_clause where
  base_welltyped = "untyped.gterm.welltyped :: _ \<Rightarrow> example_symbol gterm \<Rightarrow> _" and
  welltyped = untyped.gterm.view_welltyped
  by unfold_locales

text \<open>The parameters are supplied as in \<open>Monomorphic_Ordered_Resolution_Example\<close>, with the ground
  terms as the terms of the calculus, typed as in \<^theory>\<open>Sorted_Free_Term_Instances.Untyped_Term\<close>.\<close>

interpretation untyped_ground_example: gterm_untyped_ordered_resolution_ground_degeneration where
  base_welltyped = untyped.gterm.welltyped and
  welltyped = untyped.gterm.view_welltyped and the_type = "Inl ()" and
  less\<^sub>t = example.gterm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. untyped_ground_example.clause.strictly_generalizes"
  by unfold_locales

text \<open>On ground terms, the untyped rules are the rules of the ground calculus, and the ground
  rules preserve welltypedness.\<close>

thm
  untyped_ground_example.factoring_degeneration
  untyped_ground_example.resolution_degeneration

thm
  untyped_ground_example.ground_factoring_preserves_typing
  untyped_ground_example.ground_resolution_preserves_typing

end
