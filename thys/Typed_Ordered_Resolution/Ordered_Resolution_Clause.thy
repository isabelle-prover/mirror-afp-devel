theory Ordered_Resolution_Clause
  imports First_Order_Clause.Groundable_Typed_Clause
begin


section \<open>Clauses\<close>

text \<open>The atoms of the calculus are terms, and clauses are multisets of literals over them. The
  terms are expressions over a base: substitutions map variables to base expressions, and the
  variables of a term are the variables of the base expression it views. Terms have groundings and
  are typed in environments that assign types to variables; an atom is welltyped if it has a type.
  The typing lives in the base. It is stable under type-preserving substitutions, typed unifiers
  have typed most general unifiers, and along an inference the environments are transported to the
  renamed and unified premises. Every variable of a ground type has a ground instance of its type,
  and groundings of premises renamed apart merge.\<close>

text \<open>The variable laws of the base, which carry over to the terms: the variables of an instance,
  substitutions that agree on the variables, renamings of variables and finitely many variables.\<close>

locale variable_properties =
  vars_subst_view +
  subst_eq_view +
  renaming_variables_view +
  finite_vars_view

text \<open>The properties of the typing of the terms, which are derived from the typing of the base.\<close>

locale typing_properties =
  base_typed_subst_stability +
  base_replaceable_\<V> +
  welltyped_vars +
  exists_typed_imgu_range_vars

text \<open>The constructions on the typed base: transport of environments, ground instances of
  variables, merged groundings and renamings apart.\<close>

locale base_typing_properties =
  typed_environment_transport +
  witnessed_typed_substitution +
  typed_merged_grounding +
  valid_renamed_updates +
  typed_renaming_apart

text \<open>The variable laws and the properties of the typing that the calculus lifts from the terms
  to literals and clauses.\<close>

locale variable_properties_lifting =
  vars_subst_lifting +
  subst_eq_lifting +
  renaming_variables_lifting +
  finite_vars_lifting

locale typing_properties_lifting =
  typed_subst_stability_lifting +
  replaceable_\<V>_lifting +
  is_welltyped_vars_lifting

locale ordered_resolution_clause =
  "term": variable_properties where subst = subst +
  "term": grounding where subst = subst +
  "term": typing_properties where subst = subst +
  term.base: base_typing_properties where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  nonequational_typed_clause where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

named_notation type_subst_option: term.base.type.subst_option


subsection \<open>Groundings\<close>

sublocale_ext literal: literal_grounding_lifting
  via "term": generic_grounding \<mapsto> sub: generic_grounding
  by unfold_locales

sublocale_ext clause_grounding_lifting
  via literal: literal_grounding_lifting
  by unfold_locales


subsection \<open>Variables\<close>

sublocale_ext literal: variable_properties_lifting
  via literal: substitution_action_lifting
  by unfold_locales

sublocale_ext clause: variable_properties_lifting
  via clause: substitution_action_lifting
  by unfold_locales


subsection \<open>Typing\<close>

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
      literal.type_preserving_on_dependencies_if_sub
      term.is_typed_imgu_type_preserving_if_welltyped_env_on[OF assms(1)])

end

locale ordered_resolution_clause_with_selection =
  ordered_resolution_clause where vars = vars +
  selection_function where select = select
  for
    vars :: "'t \<Rightarrow> 'v set" and
    select :: "'t select"
begin

sublocale_ext nonground_selection_function where sub_vars = vars
  via clause_grounding_lifting
  by unfold_locales

end

end
