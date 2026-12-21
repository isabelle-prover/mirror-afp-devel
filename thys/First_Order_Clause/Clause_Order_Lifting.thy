theory Clause_Order_Lifting
  imports
    Abstract_Substitution.Substitution_Lifting_To_Multiset
    Abstract_Reduction_Order.Grounded_Multiset_Extension
    Literal_Functor
    Maximal_Literal
begin


section \<open>Clause orders over grounded literal orders\<close>

locale_ext clause_order_lifting =
  literal.order: ground_stable_order where
    less = less\<^sub>l and less\<^sub>G = less\<^sub>l\<^sub>G and
    subst = literal_subst and is_ground = literal_is_ground and
    to_ground = literal_to_ground and from_ground = literal_from_ground and
    subst_to_ground = literal_subst_to_ground and subst_from_ground = literal_subst_from_ground and
    ground_subst = literal_ground_subst +
  literal.order: ground_total_order
  for
    less\<^sub>l :: "'a literal \<Rightarrow> 'a literal \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>l\<close> 50) and
    less\<^sub>l\<^sub>G :: "'a\<^sub>G literal \<Rightarrow> 'a\<^sub>G literal \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>l\<^sub>G\<close> 50) and
    literal_subst (infixl \<open>\<cdot>l\<close> 69) and
    literal_is_ground literal_to_ground literal_from_ground
    literal_subst_to_ground literal_subst_from_ground literal_ground_subst
  via literal.order: grounded_order
begin

sublocale maximal_literal "(\<prec>\<^sub>l)"
  by unfold_locales

sublocale_ext clause: grounding_lifting_to_multiset
  via literal.order: generic_grounding \<mapsto> sub: generic_grounding
  by unfold_locales

named_notation subst: clause.subst

sublocale_ext clause.order: ground_stable_multiset_extension where
  less\<^sub>G = "(\<prec>\<^sub>l\<^sub>G)" and ground_to_mset = "\<lambda>x. x"
  via clause: grounding_lifting, maximal_element
  by unfold_locales

sublocale_ext clause.order: ground_total_multiset_extension
  via clause.order: grounded_multiset_extension
  by unfold_locales

named_notation less_eq_l: literal.order.less_eq
named_notation less_eq_l_G: literal.order.less_eq\<^sub>G

named_notation less_c: clause.order.multiset_extension
named_notation less_eq_c: clause.order.less_eq
named_notation less_c_G: clause.order.ground.multiset_extension
named_notation less_eq_c_G: clause.order.less_eq\<^sub>G

lemmas less\<^sub>c_def = clause.order.multiset_extension_def

end

text \<open>If the literal order is well-founded on ground literals, so is the clause order.\<close>

locale_ext ground_wellfounded_clause_order_lifting =
  clause_order_lifting +
  literal.order: ground_wellfounded_order
  via literal.order: grounded_order
begin

sublocale_ext clause.order: ground_wellfounded_multiset_extension
  via clause.order: grounded_multiset_extension
  by unfold_locales

end

text \<open>If the literal order is stable under updating a grounding substitution with a
  smaller ground term, so is the clause order.\<close>

locale_ext subst_update_stable_clause_order_lifting =
  clause_order_lifting +
  literal.order: subst_update_stable_order where vars = literal_vars
  for literal_vars
  via literal.order: strict_order, literal.order: abstract_substitution \<mapsto> abstract_substitution
begin

sublocale clause: substitution_action_lifting_to_multiset where
  sub_subst = literal_subst and sub_vars = literal_vars and sub_is_ground = literal_is_ground
  by unfold_locales

sublocale_ext clause: generic_subst_update_lifting
  via clause: substitution_action_lifting
  by unfold_locales

sublocale_ext clause.order: subst_update_stable_multiset_extension where sub_vars = literal_vars
  via clause.order: substitution_multiset_extension
  by unfold_locales

end

end
