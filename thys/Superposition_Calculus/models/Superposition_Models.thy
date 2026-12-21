theory Superposition_Models
  imports
    Superposition_Calculus.Superposition_Completeness
    First_Order_Clause_Models.Clause_Calculus_Models
begin


section \<open>Models of the superposition calculus\<close>

text \<open>The entailment of the superposition calculus is the entailment by congruences on the ground
  terms, so the calculus has the structures of \<^locale>\<open>clause_calculus_structures\<close>.\<close>

context superposition_calculus
begin

sublocale_ext clause_calculus_structures
  via complete_typed_clause_calculus_lifting
  by intro_locales

end

text \<open>The calculus with a typed evaluation of the base expressions. The evaluation gives the
  satisfaction of the typed clauses (\<^locale>\<open>clause_evaluation\<close>). It has the kernel of
  \<^locale>\<open>evaluation_kernel\<close>, and with a variable of the terms, the kernel is compatible with
  the ground contexts (\<^locale>\<open>nonground_context_evaluation\<close>).\<close>

locale superposition_calculus_evaluation =
  superposition_calculus where subst = subst +
  typed_evaluation where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

sublocale_ext clause_evaluation
  via equational_typed_clause
  by unfold_locales

sublocale_ext nonground_context_evaluation
  via context_monoid_grounding
  by unfold_locales

end

text \<open>With a variable of the view, the kernel of the evaluation is a congruence
  (\<^locale>\<open>view_var_evaluation\<close>). Then the evaluation is a structure, and the calculus refutes
  no set of typed clauses that it models (\<^locale>\<open>clause_calculus_structure_congruence\<close>).\<close>

locale_ext superposition_calculus_structure =
  superposition_calculus_evaluation where subst = subst +
  "term": view_var
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
  via "term": based_substitution_all_vars_view
begin

sublocale_ext view_var_evaluation
  via nonground_context_evaluation
  by unfold_locales

sublocale_ext clause_calculus_structure_congruence
  via clause_calculus_structures, clause_evaluation, kernel_congruence
  by unfold_locales

end

text \<open>If the views of the variables are viewable in every expression that contains them, the terms
  of the calculus are terms whose congruences have classes (\<^locale>\<open>congruence_class_terms\<close>):
  a set of typed clauses that it does not refute has a congruence that entails its ground
  instances, and the classes of that congruence give a model.\<close>

locale superposition_calculus_models =
  superposition_calculus where subst = subst +
  "term": is_viewable_if_view_var where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

sublocale_ext congruence_class_terms
  via "term": is_viewable_if_view_var
  by intro_locales

end

text \<open>A congruence on the ground terms of such a calculus gives the structure of its classes, a
  model of the sets of typed clauses whose ground instances the congruence entails
  (\<^locale>\<open>congruence_structure\<close>).\<close>

locale_ext superposition_calculus_congruence =
  superposition_calculus_models +
  ground_congruence
  via ground: context_rewriting
begin

sublocale_ext congruence_structure
  via clause_structures
  by unfold_locales

end

text \<open>A set of typed clauses that such a calculus does not refute has its model congruence
  (\<^locale>\<open>unrefuted_clause_set\<close>). The classes of the model congruence give a model of the set,
  and with a term that is not ground they have non-empty types (\<open>class_nonempty_types\<close>).\<close>

locale_ext superposition_calculus_unrefuted =
  superposition_calculus_models +
  unrefuted_clause_set
  via clause_calculus_structures
begin

sublocale_ext superposition_calculus_congruence
  via superposition_calculus_models, model: ground_congruence \<mapsto> ground_congruence
  by unfold_locales

theorem models_unrefuted: "class.models N"
  using class_structure_models[OF model_congruence(1, 5)] .

end

end
