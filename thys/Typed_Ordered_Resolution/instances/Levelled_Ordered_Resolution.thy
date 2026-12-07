theory Levelled_Ordered_Resolution
  imports
    Typed_Ordered_Resolution.Ordered_Resolution_Generalization
    Typed_Ordered_Resolution.Ordered_Resolution_Soundness
    Typed_Ordered_Resolution.Ordered_Resolution_Completeness
    Sorted_Free_Term_Instances.Levelled_Nonground_Term
begin


section \<open>Ordered resolution on levelled terms\<close>

text \<open>The calculus on the levelled terms of
  \<^theory>\<open>Sorted_Free_Term_Instances.Levelled_Nonground_Term\<close> of level @{text 0}. The base expressions
  are the terms of all levels; the terms of the calculus are those of level @{text 0}. They have
  infinitely many variables, so that premises can be renamed apart. The clauses and the calculus
  are interpreted in this order (see
  \<^theory>\<open>Typed_Ordered_Resolution.Ordered_Resolution_Generalization\<close>).\<close>

locale_ext lterm_ordered_resolution_clause =
  ordered_resolution_clause_generalization where
    subst = "lterm_view_subst lterm_subst 0" and from_view = "Pair 0" and to_view = snd and
    is_viewable = "level_view.is_view_sort 0" and vars = "lterm.view_all_vars 0" and
    is_ground = "lterm.view_is_ground 0" and is_valid_update = lterm.is_sorted_update and
    subst_to_view = lterm.subst_to_view and subst_from_view = "lterm.subst_from_view 0" and
    id_subst = "lid :: ('f, 'v :: infinite) lsubst" and subst_update = lupdate and
    base_expr_size = lterm.term_size and to_ground = lgterm_of_lterm and
    from_ground = lterm_of_lgterm
  via registered lterm.type: vars_subst \<mapsto> term.base.type: vars_subst

locale_ext lterm_ordered_resolution_calculus =
  ordered_resolution_calculus_select_by where
    subst = "lterm_view_subst lterm_subst 0" and from_view = "Pair 0" and to_view = snd and
    is_viewable = "level_view.is_view_sort 0" and vars = "lterm.view_all_vars 0" and
    is_ground = "lterm.view_is_ground 0" and is_valid_update = lterm.is_sorted_update and
    subst_to_view = lterm.subst_to_view and subst_from_view = "lterm.subst_from_view 0" and
    id_subst = "lid :: ('f, 'v :: infinite) lsubst" and subst_update = lupdate and
    to_ground = lgterm_of_lterm and from_ground = lterm_of_lgterm
  via registered lterm.type: vars_subst \<mapsto> term.base.type: vars_subst

end
