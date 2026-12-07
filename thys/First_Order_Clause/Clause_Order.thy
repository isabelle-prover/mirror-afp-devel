theory Clause_Order
  imports
    Maximal_Literal
    Abstract_Reduction_Order.Term_Order_Notation
    Literal_Functor
begin


section \<open>Literal and clause orders\<close>

locale clause_order =
  term.order: wellfounded_total_strict_order where less = less\<^sub>t +
  literal_encoding where literal_to_mset = literal_to_mset
  for
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    literal_to_mset :: "'a literal \<Rightarrow> 't multiset"
begin

sublocale term_order_notation .

sublocale literal.order: total_wellfounded_multiset_extension where
  less = "(\<prec>\<^sub>t)" and to_mset = literal_to_mset
  by unfold_locales

named_notation less_l: literal.order.multiset_extension
named_notation less_eq_l: literal.order.less_eq

lemmas less\<^sub>l_def = literal.order.multiset_extension_def

sublocale maximal_literal "(\<prec>\<^sub>l)"
  by unfold_locales

sublocale clause.order: total_wellfounded_multiset_extension where
  less = "(\<prec>\<^sub>l)" and to_mset = "\<lambda>x. x"
  by unfold_locales

named_notation less_c: clause.order.multiset_extension
named_notation less_eq_c: clause.order.less_eq

lemmas less\<^sub>c_def = clause.order.multiset_extension_def

lemma less\<^sub>l_Pos_Neg [simp]: "Pos a \<prec>\<^sub>l Neg a"
proof -

  have "literal_to_mset (Pos a) \<subset># literal_to_mset (Neg a)"
    using literal_to_mset_Pos_not_empty
    unfolding literal_to_mset_Neg
    by (simp add: subset_mset.zero_less_iff_neq_zero)

  then show ?thesis
    unfolding less\<^sub>l_def
    by (rule subset_implies_multp)
qed

end

end
