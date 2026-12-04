theory Ordered_Resolution_Generalization
  imports
    Ordered_Resolution
    First_Order_Clause.Clause_Generalization
begin


section \<open>Generalization as tiebreaker\<close>

text \<open>If the terms have a size that substitutions do not decrease, the strict generalization of
  clauses is well-founded, so it can serve as the tiebreaker of the calculus. An interpretation of
  the clauses registers it, so that an interpretation of the calculus can use it by name. The
  well-foundedness rests on updates of substitutions, which the terms take over from the base.\<close>

locale ordered_resolution_clause_generalization =
  ordered_resolution_clause where subst = subst and to_ground = to_ground +
  "term": generalization_size_view where subst = subst +
  "term": subst_update_view where subst = subst
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G"
begin

sublocale_ext literal: generic_subst_update_lifting
  via literal: substitution_action_lifting
  by unfold_locales

sublocale_ext clause: generic_subst_update_lifting
  via clause: substitution_action_lifting
  by unfold_locales

sublocale_ext clause_generalization where
  sub_vars = vars and sub_expr_size = "base_expr_size \<circ> from_view"
  via clause_grounding_lifting
  by unfold_locales

end

end
