theory Monomorphic_Ordered_Resolution
  imports
    Typed_Ordered_Resolution.Untyped_Ordered_Resolution
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Ordered resolution on monomorphic first-order terms\<close>

locale_ext term_ordered_resolution_clause =
  single_sorted_ordered_resolution_clause where
    the_sort = "()" and base_subst = "(\<cdot>)" and
    id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and base_expr_size = term.term_size and
    to_ground = gterm_of_term and from_ground = term_of_gterm
  via registered
    term.all_vars.view: subst_update_view,
    term.type: subst_eq \<mapsto> term.base.type: subst_eq

locale_ext term_ordered_resolution_calculus =
  single_sorted_ordered_resolution_calculus where
    the_sort = "()" and base_subst = "(\<cdot>)" and
    id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and to_ground = gterm_of_term and
    from_ground = term_of_gterm
  via registered
    term.all_vars.view: based_substitution_all_vars_view,
    term.type: generic_subst_update \<mapsto> term.base.type: generic_subst_update


section \<open>Ordered resolution on untyped first-order terms\<close>

locale_ext term_untyped_ordered_resolution_calculus =
  untyped_ordered_resolution_calculus where
    the_sort = "()" and base_subst = "(\<cdot>)" and
    id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and to_ground = gterm_of_term and
    from_ground = term_of_gterm
  via registered
    term.all_vars.view: based_substitution_all_vars_view,
    term.type: generic_subst_update \<mapsto> term.base.type: generic_subst_update

end
