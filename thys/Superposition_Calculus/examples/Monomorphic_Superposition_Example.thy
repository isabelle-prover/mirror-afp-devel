theory Monomorphic_Superposition_Example
  imports
    Superposition_Calculus_Instances.Monomorphic_Superposition
    Sorted_Free_Term_Examples.Monomorphic_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
    Fresh_Identifiers.Fresh_Nat
begin


section \<open>Superposition on monomorphic first-order terms\<close>

text \<open>The calculus for the example signature, with the Knuth--Bendix order of the example and the
  selection of a maximal negative literal. The clauses come first: they register the strict
  generalization of the example's clauses as a tiebreaker, under the name the calculus uses.\<close>

interpretation example: term_superposition_clause where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped
  by unfold_locales

text \<open>@{locale term_superposition_calculus} fixes the substitution, grounding and contexts of the
  terms. An interpretation supplies the typings of the base and of its view, a term order, a
  selection function and tiebreakers; the registrations of the term example, of \<open>select_max\<close>
  and of the clauses discharge all goals.\<close>

interpretation example: term_superposition_calculus where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped and
  less\<^sub>t = example.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

text \<open>The calculus of the instance is sound and refutationally complete, statically and
  dynamically.\<close>

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The examples of simplification and of models interpret the calculus again, with the same
  parameters. A sublocale reaches only the interpretations made in theories that import it, so the
  simplification rules and the models of the calculus reach only an interpretation made where they
  are loaded.\<close>

text \<open>The ground calculus, with the Knuth--Bendix order of the example on the ground terms. It
  takes only a term order and a selection function. Its goals follow from the calculus above,
  which holds for every type of variables with infinitely many elements; the natural numbers are
  one (\<open>Fresh_Nat\<close>).\<close>

interpretation ground_example: gterm_ground_superposition_calculus where
  less\<^sub>t = example.gterm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
