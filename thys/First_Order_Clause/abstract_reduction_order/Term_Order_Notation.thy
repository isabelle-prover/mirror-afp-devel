theory Term_Order_Notation
  imports Abstract_Reduction_Order_Notation
begin

locale term_order_notation =
  fixes less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool"
begin

named_notation less_t: less\<^sub>t

abbreviation "less_eq\<^sub>t \<equiv> (\<prec>\<^sub>t)\<^sup>=\<^sup>="

named_notation less_eq_t: less_eq\<^sub>t

end

end
