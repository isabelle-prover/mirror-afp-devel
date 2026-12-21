theory Equational_Clause
  imports
    Uprod_Literal_Substitution_Lifting
    Clause_Substitution_Lifting
begin


section \<open>Equational clauses\<close>

text \<open>The structure of equational clauses: atoms are unordered pairs of terms, literals lift atoms
  and clauses are multisets of literals. Substitutions and variables are lifted layer by layer
  from the terms. Further structure of the terms, such as groundings or typing, and their
  properties are lifted where they are needed.\<close>

locale equational_clause =
  "term": substitution_action where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

sublocale atom: uprod_substitution_action_lifting where
  sub_subst = "(\<cdot>t)" and sub_vars = vars and sub_is_ground = is_ground
  by unfold_locales

sublocale_ext uprod_literal_substitution_action_lifting
  via atom: uprod_substitution_action_lifting
  by unfold_locales

sublocale_ext clause_substitution_action_lifting
  via literal: literal_substitution_action_lifting
  by unfold_locales

end

locale grounded_equational_clause =
  equational_clause where subst = subst +
  "term": grounding where subst = subst and to_ground = to_ground
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G"
begin

sublocale_ext atom: uprod_grounding_lifting
  via "term": generic_grounding \<mapsto> sub: generic_grounding
  by unfold_locales

sublocale_ext uprod_literal_grounding_lifting
  via atom: uprod_grounding_lifting
  by unfold_locales

sublocale_ext clause_grounding_lifting
  via literal: literal_grounding_lifting
  by unfold_locales

end

end
