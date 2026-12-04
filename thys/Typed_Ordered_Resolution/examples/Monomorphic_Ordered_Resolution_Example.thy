theory Monomorphic_Ordered_Resolution_Example
  imports
    Typed_Ordered_Resolution_Instances.Monomorphic_Ordered_Resolution
    Sorted_Free_Term_Examples.Monomorphic_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Ordered resolution on monomorphic first-order terms\<close>

text \<open>The calculus for the example signature, with the Knuth--Bendix order of the example and the
  selection of a maximal negative literal. The clauses come first: they register the strict
  generalization of the example's clauses as a tiebreaker, under the name the calculus uses.\<close>

interpretation example: term_ordered_resolution_clause where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped
  by unfold_locales

text \<open>@{locale term_ordered_resolution_calculus} fixes the substitution and grounding of the terms.
  An interpretation supplies the typings of the base and of its view, a term order, a selection
  function and tiebreakers; the registrations of the term example, of \<open>select_max\<close> and of the
  clauses discharge all goals.\<close>

interpretation example: term_ordered_resolution_calculus where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped and
  less\<^sub>t = example.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

text \<open>The calculus of the instance is sound and refutationally complete, statically and
  dynamically.\<close>

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The ground calculus, with the Knuth--Bendix order of the example on the ground terms. It
  takes only a term order and a selection function.\<close>

interpretation ground_example: ground_ordered_resolution_calculus_select_by where
  less\<^sub>t = example.gterm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
