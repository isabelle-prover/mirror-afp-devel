theory Reduction_Order
  imports
    Context_Compatible_Order
    Subterm_Property
begin


section \<open>Reduction and simplification orders\<close>

text \<open>Orders on terms without substitutions, such as ground terms, on which closure under
  substitutions holds trivially.\<close>

text \<open>A total reduction order: well-founded, total and compatible with contexts.\<close>

locale total_reduction_order =
  wellfounded_total_strict_order where less = less\<^sub>t +
  total_context_compatible_order where less = less\<^sub>t
  for less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool"

text \<open>A total simplification order: a total reduction order with the subterm property.\<close>

locale total_simplification_order =
  total_reduction_order +
  subterm_property

end
