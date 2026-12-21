theory Clause_Structures
  imports
    Abstract_Critical_Pairs.Nonground_Context
    Equational_Typed_Clause
    Groundable_Typed_Clause
    Ground_Congruence_Entailment
begin


section \<open>Clauses with ground instances and congruences\<close>

text \<open>Typed equational clauses with ground instances, over terms that view base expressions, with
  contexts on the ground terms and the entailment by congruences on the ground terms. The models
  of the clauses (session \<open>First_Order_Clause_Models\<close>) and their simplification (session
  \<open>First_Order_Clause_Simplification\<close>) speak about these clauses.\<close>

locale_ext clause_structures =
  grounded_equational_clause where subst = subst and to_ground = to_ground +
  equational_typed_clause where subst = subst +
  groundable_typed_clause where sub_is_welltyped = atom.is_welltyped +
  ground_congruence_entailment where
    apply_context = apply_ground_context and hole = ground_hole and
    compose_context = compose_ground_context +
  apply_ground_context_notation where apply_ground_context = apply_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G" and
    ground_hole :: 'c\<^sub>G and
    compose_ground_context :: "'c\<^sub>G \<Rightarrow> 'c\<^sub>G \<Rightarrow> 'c\<^sub>G"
  via clause_grounding_lifting, clause_substitution_action_lifting

end
