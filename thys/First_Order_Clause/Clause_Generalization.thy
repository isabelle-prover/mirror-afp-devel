theory Clause_Generalization
  imports
    Clause_Substitution_Lifting
    Abstract_Substitution.Generalization_Size_Lifting
    Tiebreakers
begin


section \<open>Generalization of clauses as tiebreaker\<close>

text \<open>If the atoms have a size that substitutions do not decrease, so have literals and clauses,
  and the strict generalization of clauses is well-founded. So it can serve as the tiebreaker of a
  calculus on the ground instances of the clauses.\<close>

locale clause_generalization =
  clause_grounding_lifting where sub_to_ground = sub_to_ground +
  clause_substitution_action_lifting +
  literal.sub: generalization_size where
    subst = sub_subst and vars = sub_vars and is_ground = sub_is_ground and
    expr_size = sub_expr_size +
  clause: vars_subst where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground +
  clause: finite_vars where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground +
  clause: generic_subst_update_eq where
    subst = clause.subst and vars = clause.vars and is_ground = clause.is_ground
  for
    sub_to_ground :: "'a \<Rightarrow> 'a\<^sub>G" and
    sub_expr_size
begin

sublocale_ext literal: generalization_size_lifting
  via literal: natural_functor_to_multiset
  by unfold_locales

sublocale_ext clause: generalization_size_lifting where
  to_mset = "\<lambda>x. x" and sub_expr_size = literal.expr_size
  via clause: substitution_action_lifting
  by unfold_locales

sublocale_ext clause: wellfounded_generalization
  via clause: generalization_size
  by unfold_locales

sublocale generalization: tiebreakers "\<lambda>_ :: 'a\<^sub>G clause. clause.strictly_generalizes"
proof (unfold_locales, intro allI)

  show "wellfounded_strict_order clause.strictly_generalizes"
  proof unfold_locales

    show "transp clause.strictly_generalizes"
      using clause.generalizes.strict_trans
      by (auto intro: transpI)
  next

    show "asymp clause.strictly_generalizes"
      using clause.wfp_strictly_generalizes
      by (rule wfp_imp_asymp)
  qed (rule clause.wfp_strictly_generalizes)
qed

end

end
