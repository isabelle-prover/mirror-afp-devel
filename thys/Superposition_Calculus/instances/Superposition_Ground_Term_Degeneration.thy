theory Superposition_Ground_Term_Degeneration
  imports
    Superposition_Calculus.Superposition_Ground_Degeneration
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Superposition on ground first-order terms\<close>

locale gterm_superposition_clause =
  single_sorted_superposition_clause where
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
    to_ground = id and from_ground = id and
    context_subst = gterm.view_context.encoded_map and
    context_vars = gterm.view_context_all_vars and
    context_is_ground = gterm.view_context_is_ground and
    apply_context = "intp_actxt GFun" and hole = "\<box>" and compose_context = "(\<circ>\<^sub>c)" and
    apply_ground_context = "intp_actxt GFun" and ground_hole = "\<box>" and
    compose_ground_context = "(\<circ>\<^sub>c)" and
    context_to_ground = id and context_from_ground = id

locale gterm_untyped_superposition_ground_degeneration =
  untyped_superposition_ground_degeneration where
    the_sort = "()" and
    base_subst = gterm.subst and apply_subst = trivial_apply_subst and
    comp_subst = trivial_comp_subst and
    id_subst = trivial_id_subst and subst_update = trivial_subst_update and
    vars = gterm.view_all_vars and is_ground = gterm.view_is_ground and
    base_is_ground = gterm.is_ground and
    subst_to_view = gterm.subst_to_view and subst_from_view = gterm.subst_from_view and
    base_vars = gterm.all_vars and
    type_subst = gterm.type.subst and type_vars = gterm.type.vars and
    type_is_ground = gterm.type.is_ground and
    context_subst = gterm.view_context.encoded_map and
    context_vars = gterm.view_context_all_vars and
    context_is_ground = gterm.view_context_is_ground and
    apply_context = "intp_actxt GFun" and hole = "\<box>" and compose_context = "(\<circ>\<^sub>c)"

end
