theory Monomorphic_HOL_ex_Superposition
  imports
    Superposition_Calculus.Single_Sorted_Superposition
    Superposition_Calculus.Superposition_Soundness
    Superposition_Calculus.Superposition_Completeness
    Sorted_Free_Term_Instances.Monomorphic_HOL_ex_Nonground_Term
begin


section \<open>Superposition on monomorphic binary trees\<close>

locale_ext trm_superposition_clause =
  single_sorted_superposition_clause where
    the_sort = "()" and base_subst = "(\<cdot>)" and id_subst = "subst_id :: ('v :: infinite) subst" and
    base_expr_size = trm.term_size and context_subst = trm.view_context.encoded_map and
    context_vars = trm.view_context_all_vars
  via registered
    trm.all_vars.view: based_subst_update_rewriting,
    trm.view: context_monoid_grounding,
    trm.type: subst_eq \<mapsto> term.base.type: subst_eq

locale_ext trm_superposition_calculus =
  single_sorted_superposition_calculus where
    the_sort = "()" and base_subst = "(\<cdot>)" and id_subst = "subst_id :: ('v :: infinite) subst" and
    context_subst = trm.view_context.encoded_map and context_vars = trm.view_context_all_vars
  via registered
    trm.all_vars.view: based_subst_update_rewriting,
    trm.view: context_monoid_grounding,
    trm.type: subst_eq \<mapsto> term.base.type: subst_eq


section \<open>Ground superposition on ground binary trees\<close>

locale_ext gtrm_ground_superposition_calculus =
  ground_superposition_calculus_select_by
  via registered gtrm: "context"

end
