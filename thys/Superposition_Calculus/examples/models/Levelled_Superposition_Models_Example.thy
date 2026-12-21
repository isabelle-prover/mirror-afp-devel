theory Levelled_Superposition_Models_Example
  imports
    Superposition_Calculus_Instances_Models.Levelled_Superposition_Models
    Sorted_Free_Term_Examples.Levelled_Nonground_Term_Type_System_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Models of superposition on levelled terms\<close>

text \<open>The calculus of \<open>Levelled_Superposition_Example\<close>, interpreted again as explained in
  \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation example: lterm_superposition_clause where
  base_welltyped = example.lterm.welltyped and welltyped = "example.lterm.view_welltyped 0"
  by unfold_locales

interpretation example: lterm_superposition_calculus where
  base_welltyped = example.lterm.welltyped and welltyped = "example.lterm.view_welltyped 0" and
  less\<^sub>t = "example.lterm.view_less 0" and
  select_by = select_max and tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales


subsection \<open>Models from congruences\<close>

text \<open>The calculus of the example has the models of \<^locale>\<open>superposition_calculus_models\<close>
  (\<^theory>\<open>Superposition_Calculus_Instances_Models.Levelled_Superposition_Models\<close>): the classes of a
  congruence on the ground terms are a structure. For the identity on the ground terms, this
  structure models every set of clauses whose ground instances the identity makes true.\<close>

interpretation example_congruence: lterm_superposition_calculus_congruence where
  base_welltyped = example.lterm.welltyped and welltyped = "example.lterm.view_welltyped 0" and
  less\<^sub>t = "example.lterm.view_less 0" and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes" and I = Id
  by unfold_locales (fact trans_Id sym_Id | unfold lgterm.view.compatible_with_context_def, blast)+

thm
  example_congruence.class_structure_models[OF refl_Id]
  example_congruence.class_nonempty_types

end
