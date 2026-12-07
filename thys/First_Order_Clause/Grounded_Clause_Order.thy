theory Grounded_Clause_Order
  imports
    Clause_Order
    Clause_Order_Lifting
    Literal_Substitution_Lifting
begin


section \<open>Clause orders over grounded term orders\<close>

text \<open>A term order that is stable under grounding substitutions and total and well-founded on
  ground terms lifts to a literal order and a clause order with the same properties.\<close>

locale ground_wellfounded_clause_order =
  term.order: ground_stable_total_wellfounded_order where
    subst = subst and less = less\<^sub>t and less\<^sub>G = less\<^sub>t\<^sub>G
  for
    subst (infixl \<open>\<cdot>t\<close> 69) and
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    less\<^sub>t\<^sub>G :: "'t\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>t\<^sub>G\<close> 50)
begin

sublocale term_order_notation .

named_notation less_eq_t_G: term.order.less_eq\<^sub>G

sublocale_ext literal: literal_grounding_lifting
  via term.order: generic_grounding \<mapsto> sub: generic_grounding
  by unfold_locales

no_named_notation subst: literal.subst
named_notation literal_subst: literal.subst

sublocale_ext literal.order: ground_stable_total_wellfounded_multiset_extension where
  less = "(\<prec>\<^sub>t)" and less\<^sub>G = "(\<prec>\<^sub>t\<^sub>G)"
  via literal: grounding_lifting, literal.ground: conditional_natural_functor_conversion_to_multiset
  by unfold_locales

named_notation less_l: literal.order.multiset_extension
named_notation less_l_G: literal.order.ground.multiset_extension

lemmas less\<^sub>l_def = literal.order.multiset_extension_def

sublocale_ext ground_wellfounded_clause_order_lifting
  via literal.order: grounded_order
  by unfold_locales

end

end
