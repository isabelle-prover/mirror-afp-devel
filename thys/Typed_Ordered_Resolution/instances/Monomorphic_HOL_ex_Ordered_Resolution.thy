theory Monomorphic_HOL_ex_Ordered_Resolution
  imports
    Typed_Ordered_Resolution.Single_Sorted_Ordered_Resolution
    Typed_Ordered_Resolution.Ordered_Resolution_Soundness
    Typed_Ordered_Resolution.Ordered_Resolution_Completeness
    Sorted_Free_Term_Instances.Monomorphic_HOL_ex_Nonground_Term
begin


section \<open>Ordered resolution on monomorphic binary trees\<close>

locale_ext trm_ordered_resolution_clause =
  single_sorted_ordered_resolution_clause where
    the_sort = "()" and base_subst = "(\<cdot>)" and id_subst = "subst_id :: ('v :: infinite) subst" and
    base_expr_size = trm.term_size and to_ground = gtrm_of_trm and from_ground = trm_of_gtrm
  via registered trm.all_vars.view: subst_update_view, trm.type: subst_eq \<mapsto> term.base.type: subst_eq

locale_ext trm_ordered_resolution_calculus =
  single_sorted_ordered_resolution_calculus where
    the_sort = "()" and base_subst = "(\<cdot>)" and id_subst = "subst_id :: ('v :: infinite) subst" and
    subst_update = subst_update' and to_ground = gtrm_of_trm and from_ground = trm_of_gtrm
  via registered
    trm.all_vars.view: based_substitution_all_vars_view,
    trm.type: subst_eq \<mapsto> term.base.type: subst_eq

end
