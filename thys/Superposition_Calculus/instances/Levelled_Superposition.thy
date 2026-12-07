theory Levelled_Superposition
  imports
    Superposition_Calculus.Superposition_Generalization
    Superposition_Calculus.Superposition_Soundness
    Superposition_Calculus.Superposition_Completeness
    Sorted_Free_Term_Instances.Levelled_Nonground_Term
begin


section \<open>Superposition on levelled terms\<close>

text \<open>The calculus on the levelled terms of
  \<^theory>\<open>Sorted_Free_Term_Instances.Levelled_Nonground_Term\<close> of level @{text 0}. The base expressions
  are the terms of all levels; the terms of the calculus are those of level @{text 0}. They have
  infinitely many variables, so that premises can be renamed apart. The clauses and the calculus
  are interpreted in this order (see \<^theory>\<open>Superposition_Calculus.Superposition_Generalization\<close>).\<close>

locale_ext lterm_superposition_clause =
  superposition_clause_generalization where
    subst = "lterm_view_subst lterm_subst 0" and from_view = "Pair 0" and to_view = snd and
    is_viewable = "level_view.is_view_sort 0" and vars = "lterm.view_all_vars 0" and
    is_ground = "lterm.view_is_ground 0" and is_valid_update = lterm.is_sorted_update and
    subst_to_view = lterm.subst_to_view and subst_from_view = "lterm.subst_from_view 0" and
    id_subst = "lid :: ('f, 'v :: infinite) lsubst" and subst_update = lupdate and
    base_expr_size = lterm.term_size and to_ground = lgterm_of_lterm and
    from_ground = lterm_of_lgterm and context_subst = "lterm.view_context.encoded_map 0" and
    context_vars = "lterm.view_context_all_vars 0" and
    context_is_ground = "lterm.view_context_is_ground 0" and apply_context = "lctxt_apply LFun" and
    apply_ground_context = "lctxt_apply LGFun" and
    context_to_ground = "lctxt_map (\<lambda>_. lgterm_of_lterm)"
  via registered
    lterm.type: vars_subst \<mapsto> term.base.type: vars_subst,
    lterm.view.context_from_ground: monoid_morphism

locale_ext lterm_superposition_calculus =
  superposition_calculus_select_by where
    subst = "lterm_view_subst lterm_subst 0" and from_view = "Pair 0" and to_view = snd and
    is_viewable = "level_view.is_view_sort 0" and vars = "lterm.view_all_vars 0" and
    is_ground = "lterm.view_is_ground 0" and is_valid_update = lterm.is_sorted_update and
    subst_to_view = lterm.subst_to_view and subst_from_view = "lterm.subst_from_view 0" and
    id_subst = "lid :: ('f, 'v :: infinite) lsubst" and subst_update = lupdate and
    to_ground = lgterm_of_lterm and from_ground = lterm_of_lgterm and
    context_subst = "lterm.view_context.encoded_map 0" and
    context_vars = "lterm.view_context_all_vars 0" and
    context_is_ground = "lterm.view_context_is_ground 0" and apply_context = "lctxt_apply LFun" and
    apply_ground_context = "lctxt_apply LGFun" and
    context_to_ground = "lctxt_map (\<lambda>_. lgterm_of_lterm)"
  via registered
    lterm.type: vars_subst \<mapsto> term.base.type: vars_subst,
    lterm.view.context_from_ground: monoid_morphism


section \<open>Ground superposition on ground levelled terms\<close>

text \<open>The ground calculus on the ground levelled terms @{typ "'f lgterm"}, for an order that is a
  total simplification order on them, e.g.\ the restriction of the order of
  @{locale lterm_superposition_calculus} to ground terms. The ground terms with their contexts
  satisfy the critical pair theorem, see @{locale lterm_ground_base}.\<close>

locale_ext lgterm_ground_superposition_calculus =
  ground_superposition_calculus_select_by
  via registered lgterm.view: "context"

end
