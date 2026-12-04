theory Maximal_Literal
  imports
    Saturation_Framework_Extensions.Clausal_Calculus
    Abstract_Reduction_Order.Maximal_Element
    First_Order_Clause_Notation
begin

text \<open>The maximal literals of a clause, i.e.\ of the multiset of its literals.\<close>

locale maximal_literal = strict_order where less = less
  for less :: "'a literal \<Rightarrow> 'a literal \<Rightarrow> bool"
begin

sublocale maximal_element where to_mset = "\<lambda>C :: 'a clause. C"
  by unfold_locales

lemmas maximal_in_clause = is_maximal_in_to_mset

lemmas strictly_maximal_in_clause = is_strictly_maximal_in_to_mset

lemmas is_maximal_not_empty = to_mset_not_empty_if_is_maximal

lemmas is_strictly_maximal_not_empty = to_mset_not_empty_if_is_strictly_maximal

end

end
