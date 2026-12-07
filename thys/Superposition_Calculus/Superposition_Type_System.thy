theory Superposition_Type_System
  imports
    Superposition_Term
    Abstract_Critical_Pairs.Typed_Context
    Abstract_Substitution.Typed_Substitution
begin


section \<open>Type system\<close>

text \<open>Terms are typed in environments that assign types to variables. The typing lives in the
  base: a term has the types of the base expression it views. Typing is stable under
  type-preserving substitutions and renamings, typed unifiers have typed most general unifiers,
  and along an inference the environments are transported to the renamed and unified premises.
  No type depends on a term variable, so updating a grounding at a term variable preserves the
  types. Every variable of a ground type has a ground instance of its type, and groundings of
  premises renamed apart merge. Putting terms of the same type into a context preserves the type
  of the term.\<close>

text \<open>The properties of the typing of the terms, which are derived from the typing of the base.\<close>

locale typing_properties =
  base_typed_subst_stability +
  base_replaceable_\<V> +
  welltyped_vars +
  exists_typed_imgu_range_vars +
  view_independent_typed_subst_update

text \<open>The constructions on the typed base: transport of environments, ground instances of
  variables, merged groundings and renamings apart.\<close>

locale base_typing_properties =
  typed_environment_transport +
  witnessed_typed_substitution +
  typed_merged_grounding +
  valid_renamed_updates +
  typed_renaming_apart

locale superposition_type_system =
  superposition_term where subst = subst +
  "term": typing_properties where subst = subst +
  term.base: base_typing_properties where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) +
  assumes typed_context: "\<And>\<V>. typed_context (welltyped \<V>) apply_context"
begin

named_notation type_subst_option: term.base.type.subst_option

sublocale "term": typed_context where welltyped = "welltyped \<V>" for \<V>
  by (rule typed_context)

end

end
