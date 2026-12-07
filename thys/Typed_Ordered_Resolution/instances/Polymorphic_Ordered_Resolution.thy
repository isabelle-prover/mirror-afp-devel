theory Polymorphic_Ordered_Resolution
  imports
    Typed_Ordered_Resolution.Ordered_Resolution_Generalization
    Typed_Ordered_Resolution.Ordered_Resolution_Soundness
    Typed_Ordered_Resolution.Ordered_Resolution_Completeness
    Sorted_Free_Term_Instances.Polymorphic_Nonground_Term
begin


section \<open>Ordered resolution on polymorphic terms\<close>

text \<open>The base expressions of the polymorphic terms are types and terms; the terms of the calculus
  are the terms, with the operations of the term view of the polymorphic terms.\<close>

locale_ext pterm_ordered_resolution_clause =
  ordered_resolution_clause_generalization where
    id_subst = "pterm.id :: ('tyf, 'tyv :: infinite, 'f, 'v :: infinite) psubst" and
    base_expr_size = pterm.term_size and to_ground = pgterm_of_pterm and
    from_ground = pterm_of_pgterm
  via registered
    pterm.all_vars.view: subst_update_view,
    pterm.type: subst_eq \<mapsto> term.base.type: subst_eq

locale_ext pterm_ordered_resolution_calculus =
  ordered_resolution_calculus_select_by where
    is_valid_update = pterm.apply_subst.is_sorted_update and
    id_subst = "pterm.id :: ('tyf, 'tyv :: infinite, 'f, 'v :: infinite) psubst" and
    subst_update = pterm.subst_update and to_ground = pgterm_of_pterm and
    from_ground = pterm_of_pgterm
  via registered
    pterm.all_vars.view: based_substitution_all_vars_view,
    pterm.type: subst_eq \<mapsto> term.base.type: subst_eq

end
