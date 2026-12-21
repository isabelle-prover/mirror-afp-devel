theory Monomorphic_HOL_ex_Superposition_Example
  imports
    Superposition_Calculus_Instances.Monomorphic_HOL_ex_Superposition
    Sorted_Free_Term_Examples.Monomorphic_HOL_ex_Nonground_Term_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Superposition on monomorphic binary trees\<close>

text \<open>The calculus for the simple types, set up as in \<open>Monomorphic_Superposition_Example\<close>. The
  typing of the binary trees is registered for every signature
  (\<^theory>\<open>Sorted_Free_Term_Instances.Monomorphic_HOL_ex_Nonground_Term\<close>), so the typings below take the
  signature of the example as their argument.\<close>

interpretation example: trm_superposition_clause where
  base_welltyped = "trm.welltyped (simple_sig from_nat)" and
  welltyped = "trm.view_welltyped (simple_sig from_nat)"
  by unfold_locales

text \<open>The parameters are supplied as in \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation example: trm_superposition_calculus where
  base_welltyped = "trm.welltyped (simple_sig from_nat)" and
  welltyped = "trm.view_welltyped (simple_sig from_nat)" and
  less\<^sub>t = example.trm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

thm example.sound example.statically_complete example.dynamically_complete

text \<open>The ground calculus on the ground trees, as in \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation ground_example: gtrm_ground_superposition_calculus where
  less\<^sub>t = example.gtrm.view_less and select_by = select_max
  by unfold_locales

thm ground_example.sound ground_example.statically_complete ground_example.dynamically_complete

end
