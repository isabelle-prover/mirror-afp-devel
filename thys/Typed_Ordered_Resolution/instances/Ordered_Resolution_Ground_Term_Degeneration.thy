theory Ordered_Resolution_Ground_Term_Degeneration
  imports
    Typed_Ordered_Resolution.Ordered_Resolution_Ground_Degeneration
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Ordered resolution on ground first-order terms\<close>

locale gterm_ordered_resolution_clause =
  single_sorted_ordered_resolution_clause where
    the_sort = "()" and
    base_subst = gterm.subst and apply_subst = trivial_apply_subst and
    comp_subst = trivial_comp_subst and
    id_subst = trivial_id_subst and subst_update = trivial_subst_update and
    vars = gterm.view_all_vars and is_ground = gterm.view_is_ground and
    base_is_ground = gterm.is_ground and
    subst_to_view = gterm.subst_to_view and subst_from_view = gterm.subst_from_view and
    base_vars = gterm.all_vars and base_expr_size = gterm.term_size and
    type_subst = gterm.type.subst and type_vars = gterm.type.vars and
    type_is_ground = gterm.type.is_ground and
    to_ground = id and from_ground = id

locale gterm_untyped_ordered_resolution_ground_degeneration =
  untyped_ordered_resolution_ground_degeneration where
    the_sort = "()" and
    base_subst = gterm.subst and apply_subst = trivial_apply_subst and
    comp_subst = trivial_comp_subst and
    id_subst = trivial_id_subst and subst_update = trivial_subst_update and
    vars = gterm.view_all_vars and is_ground = gterm.view_is_ground and
    base_is_ground = gterm.is_ground and
    subst_to_view = gterm.subst_to_view and subst_from_view = gterm.subst_from_view and
    base_vars = gterm.all_vars and
    type_subst = gterm.type.subst and type_vars = gterm.type.vars and
    type_is_ground = gterm.type.is_ground

end
