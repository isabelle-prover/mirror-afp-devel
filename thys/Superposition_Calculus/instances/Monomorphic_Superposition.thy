theory Monomorphic_Superposition
  imports
    Superposition_Calculus.Untyped_Superposition
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Superposition on monomorphic first-order terms\<close>

locale_ext term_superposition_clause =
  single_sorted_superposition_clause where
    the_sort = "()" and base_subst = "(\<cdot>)" and
    id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and base_expr_size = term.term_size and
    context_subst = term.view_context.encoded_map and context_vars = term.view_context_all_vars
  via registered
    term.all_vars.view: based_subst_update_rewriting,
    term.view: context_monoid_grounding,
    term.type: subst_eq \<mapsto> term.base.type: subst_eq

locale_ext term_superposition_calculus =
  single_sorted_superposition_calculus where
    the_sort = "()" and base_subst = "(\<cdot>)" and
    id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and
    context_subst = term.view_context.encoded_map and context_vars = term.view_context_all_vars
  via registered
    term.all_vars.view: based_subst_update_rewriting,
    term.view: context_monoid_grounding,
    term.type: subst_eq \<mapsto> term.base.type: subst_eq


section \<open>Superposition on untyped first-order terms\<close>

locale_ext term_untyped_superposition_calculus =
  untyped_superposition_calculus where
    the_sort = "()" and base_subst = "(\<cdot>)" and
    id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and
    context_subst = term.view_context.encoded_map and context_vars = term.view_context_all_vars
  via registered
    term.all_vars.view: based_subst_update_rewriting,
    term.view: context_monoid_grounding,
    term.type: subst_eq \<mapsto> term.base.type: subst_eq


section \<open>Ground superposition on ground first-order terms\<close>

locale_ext gterm_ground_superposition_calculus =
  ground_superposition_calculus_select_by
  via registered gterm.view: "context"

end
