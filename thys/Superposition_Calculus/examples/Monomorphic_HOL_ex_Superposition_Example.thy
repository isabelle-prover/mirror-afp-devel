theory Monomorphic_HOL_ex_Superposition_Example
  imports
    Superposition_Calculus_Instances.Monomorphic_HOL_ex_Superposition
    Sorted_Free_Term_Examples.Monomorphic_HOL_ex_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Superposition on monomorphic binary trees\<close>

text \<open>The calculus for the simple types, with the Knuth--Bendix order of the example and the
  selection of a maximal negative literal. The clauses come first: they register the strict
  generalization of the example's clauses as a tiebreaker, under the name the calculus uses.\<close>

interpretation example: trm_superposition_clause where
  base_welltyped = example.trm.welltyped and
  welltyped = example.trm.view_welltyped
  by unfold_locales

text \<open>The parameters are supplied as in \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation example: trm_superposition_calculus where
  base_welltyped = example.trm.welltyped and
  welltyped = example.trm.view_welltyped and
  less\<^sub>t = example.trm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The ground calculus, with the Knuth--Bendix order of the example on the ground trees.\<close>

interpretation ground_example: gtrm_ground_superposition_calculus where
  less\<^sub>t = example.gtrm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
