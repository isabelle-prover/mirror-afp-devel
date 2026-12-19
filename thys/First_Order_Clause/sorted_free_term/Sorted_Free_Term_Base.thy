theory Sorted_Free_Term_Base
  imports
    Sorted_Free_Term_Context_Critical_Pairs
    Sorted_Free_Term_KBO
    Sorted_Free_Term_Monomorphic_Type_System
begin


section \<open>Packages\<close>

text \<open>The locales that the term types interpret. Each combines levels of the stack, so that a node
  passes its constants and view operations once, not once per level. After the base is interpreted,
  an extension leaves only the assumptions of its feature to prove.\<close>

text \<open>The base: contexts, substitutions, updates, unification, the view, the grounding and the
  ground contexts.\<close>

locale sorted_free_term_base =
  stratified_free_term_context_view_grounding +
  sorted_free_term_unification
begin

text \<open>The types, which do not depend on a signature, so that every term type has them.\<close>

sublocale sorted_free_term_types
  by unfold_locales

end

text \<open>The Knuth--Bendix order with a strict precedence and the coefficients 1, an instance of the
  order with a quasi-precedence and subterm coefficients.\<close>

locale sorted_free_term_base_total_kbo =
  sorted_free_term_base +
  sorted_free_term_grounded_total_kbo

text \<open>Typing by a \<open>\<Pi>\<close>-signature, of the terms, the view and the contexts. That the contexts of
  the view bind no type parameter (@{locale sorted_free_term_typed_context_view}) depends on the
  frames of a node, so a node proves it. The signature of the typing is that of the \<open>\<Pi>\<close>-type
  system, restricted to the entries that fit their shapes.\<close>

locale_ext sorted_free_term_pi_typed_context_view =
  sorted_free_term_pi_typed_update +
  sorted_free_term_typed_context_view
  via sorted_free_term_type_system

text \<open>The base with this typing.\<close>

locale sorted_free_term_base_pi_type_system =
  sorted_free_term_base +
  sorted_free_term_pi_typed_context_view
begin

sublocale sorted_free_term_typed_context_view_grounding where sig = "shaped_sig (pi_sig \<F> decl)"
  by unfold_locales

end

text \<open>Typing by a \<open>\<Pi>\<close>-signature with infinitely many variables of each sort and types of
  smaller sorts than their terms: typed renaming apart and typed updates of the view.\<close>

locale_ext sorted_free_term_base_pi_typed_substitution =
  sorted_free_term_base_pi_type_system +
  sorted_free_term_context_view_critical_pairs +
  stratified_free_term_typed_context_view
  via sorted_free_term_type_system
begin

sublocale sorted_free_term_typed_renaming_apart where sig = "shaped_sig (pi_sig \<F> decl)"
  by unfold_locales

sublocale sorted_free_term_typed_view_update where sig = "shaped_sig (pi_sig \<F> decl)"
  by unfold_locales

end

text \<open>Monomorphic typing, of the terms, the view and the contexts.\<close>

locale sorted_free_term_base_monomorphic_type_system =
  sorted_free_term_base +
  sorted_free_term_monomorphic_typed_context_view
begin

sublocale sorted_free_term_base_pi_type_system where
  type_sort = "\<lambda>_. None" and decl = Map.empty
  by unfold_locales

end

text \<open>Monomorphic typing with infinitely many variables of each sort: typed renaming apart and
  typed updates of the view.\<close>

locale sorted_free_term_base_monomorphic_typed_substitution =
  sorted_free_term_base_monomorphic_type_system +
  sorted_free_term_context_view_critical_pairs
begin

sublocale sorted_free_term_typed_renaming_apart where
  type_sort = "\<lambda>_. None" and sig = "shaped_sig (mono_sig \<F>)"
  by unfold_locales

sublocale sorted_free_term_typed_view_update where
  type_sort = "\<lambda>_. None" and sig = "shaped_sig (mono_sig \<F>)"
  by unfold_locales

end

text \<open>Terms without variables: ground contexts and ground critical pairs; there are no variables
  to rename apart. The terms are their own grounding, and so are the viewed terms.\<close>

locale_ext sorted_free_ground_term_base =
  sorted_free_ground_term +
  sorted_free_term_context_view
  via sorted_free_term
begin

sublocale_ext sorted_free_term_unification where subst_of = trivial_subst_of
  via sorted_free_term, rigid_node_functor
  by unfold_locales simp_all

sublocale_ext sorted_free_term_ground_context_critical_pairs
  via
    sorted_free_term_context_view,
    sorted_free_term_unification,
    sorted_free_term_update
proof unfold_locales
  fix s
  assume exists_nonground

  then have vars_exist
    by (simp only: exists_nonground_iff_vars_exist)

  then show "infinite {x. var_sort x = s}"
    by simp
qed

sublocale_ext sorted_free_term_view_grounding where
  to_ground = id and from_ground = id and view_to_ground = id and view_from_ground = id
  via sorted_free_term_view
  by unfold_locales simp_all

text \<open>Without variables, updating a renamed variable is vacuously valid.\<close>

sublocale_ext valid_renamed_updates
  via generic_subst_update
  by unfold_locales (simp_all add: all_ground)

end

text \<open>Monomorphic typing of terms without variables. Without variables, every variable vacuously
  has a ground instance of its type.\<close>

locale_ext sorted_free_ground_term_base_monomorphic_type_system =
  sorted_free_ground_term_base +
  sorted_free_term_monomorphic_typed_context_view
  via sorted_free_term_unification, sorted_free_term_context_view
begin

sublocale_ext sorted_free_term_pi_typed_update
  via sorted_free_term_pi_type_system, sorted_free_term_update
  by unfold_locales

sublocale_ext witnessed_typed_substitution
  via typed_subst_update
  by unfold_locales (simp_all add: all_ground)

end

text \<open>The Knuth--Bendix order on terms without variables. All terms are ground, so the order on
  the view is a total simplification order on the contexts of the view.\<close>

locale_ext sorted_free_ground_term_base_total_kbo =
  sorted_free_ground_term_base +
  sorted_free_term_context_kbo +
  sorted_free_term_ground_total_kbo
  via sorted_free_term_context, rigid_sorted_free_term
begin

sublocale_ext sorted_free_term_context_view_simplification_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
  via sorted_free_term_context_view
  by unfold_locales

sublocale view: total_strict_order_pullback where
  R = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)" and lift = "from" and less = view_less
proof unfold_locales

  show "totalp_on (range from) (\<prec>\<^sub>k\<^sub>b\<^sub>o)"
    using totalp all_ground
    unfolding totalp_on_def
    by blast
qed

sublocale view: total_simplification_order where
  less\<^sub>t = view_less and apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
  by unfold_locales

end

end
