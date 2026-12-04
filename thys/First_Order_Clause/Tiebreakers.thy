theory Tiebreakers
  imports
    Abstract_Reduction_Order.Restricted_Order
    Saturation_Framework_Extensions.Clausal_Calculus
    First_Order_Clause_Notation
begin

type_synonym ('g, 'a) tiebreakers =
  "'g clause \<Rightarrow> 'a clause \<Rightarrow> 'a clause \<Rightarrow> bool"

locale tiebreakers =
  fixes tiebreakers :: "('g, 'a) tiebreakers"
  assumes wellfounded_strict_order: "\<forall>C\<^sub>G. wellfounded_strict_order (tiebreakers C\<^sub>G)"
begin

sublocale wellfounded_strict_order "tiebreakers C\<^sub>G" for C\<^sub>G :: "'g clause"
  using wellfounded_strict_order
  by blast

end

end
