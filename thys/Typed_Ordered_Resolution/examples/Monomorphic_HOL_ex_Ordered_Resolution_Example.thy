theory Monomorphic_HOL_ex_Ordered_Resolution_Example
  imports
    Typed_Ordered_Resolution_Instances.Monomorphic_HOL_ex_Ordered_Resolution
    Sorted_Free_Term_Examples.Monomorphic_HOL_ex_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Ordered resolution on monomorphic binary trees\<close>

text \<open>The calculus for the simple types, with the Knuth--Bendix order of the example and the
  selection of a maximal negative literal. The clauses come first: they register the strict
  generalization of the example's clauses as a tiebreaker, under the name the calculus uses.\<close>

interpretation example: trm_ordered_resolution_clause where
  base_welltyped = example.trm.welltyped and
  welltyped = example.trm.view_welltyped
  by unfold_locales

text \<open>The parameters are supplied as in \<open>Monomorphic_Ordered_Resolution_Example\<close>.\<close>

interpretation example: trm_ordered_resolution_calculus where
  base_welltyped = example.trm.welltyped and
  welltyped = example.trm.view_welltyped and
  less\<^sub>t = example.trm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The ground calculus, with the Knuth--Bendix order of the example on the ground trees.\<close>

interpretation ground_example: ground_ordered_resolution_calculus_select_by where
  less\<^sub>t = example.gtrm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
