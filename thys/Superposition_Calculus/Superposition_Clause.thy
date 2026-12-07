theory Superposition_Clause
  imports
    Superposition_Type_System
    First_Order_Clause.Equational_Typed_Clause
    First_Order_Clause.Groundable_Typed_Clause
begin


section \<open>Clauses\<close>

text \<open>The properties of the typing that the calculus lifts from the terms to atoms, literals and
  clauses: stability under type-preserving substitutions, dependence only on the environment of
  the variables and their dependencies, and welltyped variables. Both sides of an atom have the
  same type.\<close>

locale homogeneous_typing_properties_lifting =
  homogeneous_typed_subst_stability_lifting +
  homogeneous_replaceable_\<V>_lifting +
  homogeneous_is_welltyped_vars_lifting

locale typing_properties_lifting =
  typed_subst_stability_lifting +
  replaceable_\<V>_lifting +
  is_welltyped_vars_lifting

text \<open>The variable laws that the calculus lifts from the terms to atoms, literals and clauses.\<close>

locale variable_properties_lifting =
  vars_subst_lifting +
  subst_eq_lifting +
  renaming_variables_lifting +
  finite_vars_lifting +
  generic_ground_subst_update_lifting

text \<open>The clauses of the calculus are equational clauses over its terms. Their groundings, the
  laws of their variables and the properties of their typing are lifted from the terms.\<close>

locale superposition_clause =
  superposition_type_system where subst = subst +
  equational_typed_clause where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin


subsection \<open>Groundings\<close>

sublocale_ext atom: uprod_grounding_lifting
  via "term": generic_grounding \<mapsto> sub: generic_grounding
  by unfold_locales

sublocale_ext uprod_literal_grounding_lifting
  via atom: uprod_grounding_lifting
  by unfold_locales

sublocale_ext clause_grounding_lifting
  via literal: literal_grounding_lifting
  by unfold_locales


subsection \<open>Variables\<close>

sublocale_ext atom: variable_properties_lifting
  via atom: substitution_action_lifting
  by unfold_locales

sublocale_ext literal: variable_properties_lifting
  via literal: substitution_action_lifting
  by unfold_locales

sublocale_ext clause: variable_properties_lifting
  via clause: substitution_action_lifting
  by unfold_locales


subsection \<open>Typing\<close>

sublocale_ext atom: homogeneous_typing_properties_lifting
  via atom: homogeneous_typed_substitution_lifting
  by unfold_locales

sublocale_ext literal: typing_properties_lifting
  via literal: typed_substitution_lifting
  by unfold_locales

sublocale_ext clause: typing_properties_lifting
  via clause: typed_substitution_lifting
  by unfold_locales

named_notation type_preserving_on_dependencies: clause.type_preserving_on_dependencies


subsection \<open>Ground instances\<close>

sublocale_ext groundable_typed_clause
  via clause_grounding_lifting, typed_clause
  by unfold_locales

text \<open>A typed IMGU of terms preserves the types of the clauses in its scope.\<close>

lemma is_typed_imgu_type_preserving_on_clause:
  assumes "term.is_typed_imgu \<V> \<mu> XX" "term.base.welltyped_env_on (clause.vars C) \<V>"
  shows "\<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on C"
  by
    (intro clause.type_preserving_on_dependencies_if_sub[OF _ assms(2)]
      literal.type_preserving_on_dependencies_if_sub atom.type_preserving_on_dependencies_if_sub
      term.is_typed_imgu_type_preserving_if_welltyped_env_on[OF assms(1)])

end

locale superposition_clause_with_selection =
  superposition_clause where vars = vars +
  selection_function where select = select
  for
    vars :: "'t \<Rightarrow> 'v set" and
    select :: "'t atom select"
begin

sublocale_ext nonground_selection_function where sub_vars = atom.vars
  via clause_grounding_lifting
  by unfold_locales

end

end
