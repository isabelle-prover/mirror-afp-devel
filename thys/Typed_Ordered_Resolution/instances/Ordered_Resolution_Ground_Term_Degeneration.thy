theory Ordered_Resolution_Ground_Term_Degeneration
  imports
    Typed_Ordered_Resolution.Ordered_Resolution_Ground_Degeneration
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Ordered resolution on ground first-order terms\<close>

locale_ext gterm_ordered_resolution_clause =
  single_sorted_ordered_resolution_clause where the_sort = "()"
  via registered
    gterm.all_vars.view: subst_update_view,
    gterm.type: substitution \<mapsto> term.base.type: substitution,
    gterm.view: grounding \<mapsto> "term": grounding,
    gterm: base_generalization_size

locale_ext gterm_untyped_ordered_resolution_ground_degeneration =
  untyped_ordered_resolution_ground_degeneration where the_sort = "()"
  via registered
    gterm.all_vars.view: based_substitution_all_vars_view,
    gterm.type: substitution \<mapsto> term.base.type: substitution,
    gterm: valid_renamed_updates

end
