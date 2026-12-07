theory Superposition_Generalization
  imports
    Superposition
    First_Order_Clause.Clause_Generalization
begin


section \<open>Generalization as tiebreaker\<close>

text \<open>If the terms have a size that substitutions do not decrease, the strict generalization of
  clauses is well-founded, so it can serve as the tiebreaker of the calculus. An interpretation of
  the clauses registers it, so that an interpretation of the calculus can use it by name.\<close>

locale superposition_clause_generalization =
  superposition_clause where subst = subst and to_ground = to_ground +
  "term": generalization_size_view where subst = subst
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G"
begin

sublocale_ext atom: generalization_size_lifting where
  to_mset = mset_uprod and sub_expr_size = "base_expr_size \<circ> from_view"
  via atom: substitution_action_lifting
  by unfold_locales

sublocale_ext clause_generalization where sub_vars = atom.vars and sub_expr_size = atom.expr_size
  via clause_grounding_lifting
  by unfold_locales

end

end
