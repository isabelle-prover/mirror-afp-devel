theory Superposition_Order
  imports
    Superposition_Term
    First_Order_Clause.Grounded_Equational_Clause_Order
begin


section \<open>Orders\<close>

text \<open>The terms are ordered by an order that is stable under grounding substitutions and whose
  restriction to the ground terms is a total simplification order. Literals and clauses are
  ordered by the multiset extensions of the term order. Updating a grounding substitution at a
  variable of the terms with a smaller ground term makes the instances smaller.\<close>

locale superposition_order =
  superposition_term where subst = subst +
  based_ground_total_simplification_order where
    subst = subst and subst_to_ground = term.subst_to_ground and
    subst_from_ground = term.subst_from_ground and ground_subst = const and
    less\<^sub>t\<^sub>G = "inv_imagep less\<^sub>t from_ground"
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

text \<open>The order of the ground terms is the restriction of the term order.\<close>

abbreviation less\<^sub>t\<^sub>G (infix \<open>\<prec>\<^sub>t\<^sub>G\<close> 50) where
  "less\<^sub>t\<^sub>G \<equiv> inv_imagep (\<prec>\<^sub>t) from_ground"

end

end
