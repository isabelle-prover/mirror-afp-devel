theory Polymorphic_Superposition
  imports
    Superposition_Calculus.Superposition_Generalization
    Superposition_Calculus.Superposition_Soundness
    Superposition_Calculus.Superposition_Completeness
    Sorted_Free_Term_Instances.Polymorphic_Nonground_Term
begin


section \<open>Superposition on polymorphic terms\<close>

text \<open>The base expressions of the polymorphic terms are types and terms; the terms of the calculus
  are the terms, with the operations of the term view of the polymorphic terms.\<close>

locale_ext pterm_superposition_clause =
  superposition_clause_generalization where
    id_subst = "pterm.id :: ('tyf, 'tyv :: infinite, 'f, 'v :: infinite) psubst" and
    base_expr_size = pterm.term_size and context_subst = pterm.view_context.encoded_map and
    context_vars = pterm.view_context_all_vars
  via registered
    pterm.all_vars.view: based_subst_update_rewriting,
    pterm.view: context_monoid_grounding,
    pterm.type: subst_eq \<mapsto> term.base.type: subst_eq

locale_ext pterm_superposition_calculus =
  superposition_calculus_select_by where
    id_subst = "pterm.id :: ('tyf, 'tyv :: infinite, 'f, 'v :: infinite) psubst" and
    context_subst = pterm.view_context.encoded_map and context_vars = pterm.view_context_all_vars
  via registered
    pterm.all_vars.view: based_subst_update_rewriting,
    pterm.view: context_monoid_grounding,
    pterm.type: subst_eq \<mapsto> term.base.type: subst_eq


section \<open>Ground superposition on ground polymorphic terms\<close>

locale_ext pgterm_ground_superposition_calculus =
  ground_superposition_calculus_select_by
  via registered pgterm.view: "context"

end
