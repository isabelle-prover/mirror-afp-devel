theory Superposition_Ground_Term_Degeneration
  imports
    Superposition_Calculus.Superposition_Ground_Degeneration
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Superposition on ground first-order terms\<close>

locale_ext gterm_superposition_clause =
  single_sorted_superposition_clause where the_sort = "()"
  via registered
    gterm.all_vars.view: based_subst_update_rewriting,
    gterm.view: context_monoid_grounding,
    gterm.type: substitution \<mapsto> term.base.type: substitution,
    gterm.all_vars.view.apply_context: vars_operation \<mapsto> apply_context: vars_operation,
    gterm: base_generalization_size

locale_ext gterm_untyped_superposition_ground_degeneration =
  untyped_superposition_ground_degeneration where the_sort = "()"
  via registered
    gterm.all_vars.view: context_lifting,
    gterm.type: substitution \<mapsto> term.base.type: substitution,
    gterm: valid_renamed_updates,
    gterm.all_vars.view.apply_context: vars_operation \<mapsto> apply_context: vars_operation

end
