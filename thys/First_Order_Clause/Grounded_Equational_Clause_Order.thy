theory Grounded_Equational_Clause_Order
  imports
    Clause_Order
    Clause_Order_Lifting
    Uprod_Literal_Substitution_Lifting
    Abstract_Reduction_Order.Grounded_Reduction_Order
begin


section \<open>Equational clause orders over grounded term orders\<close>

text \<open>A simplification order that is total on ground terms, for terms that view base expressions.
  It orders the literals and the clauses, and updating a grounding substitution at a variable of
  the terms with a smaller ground term makes the instances smaller.\<close>

locale_ext based_ground_total_simplification_order =
  term.order: based_ground_context_compatible_order where
    subst = subst and less = less\<^sub>t and less\<^sub>G = less\<^sub>t\<^sub>G +
  term.order: ground_stable_total_wellfounded_order +
  term.order.restriction: subterm_property where less\<^sub>t = less\<^sub>t\<^sub>G
  for
    subst (infixl \<open>\<cdot>t\<close> 69) and
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    less\<^sub>t\<^sub>G :: "'t\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>t\<^sub>G\<close> 50)
  via term.order: grounded_order, term.order: "context"
begin

sublocale term_order_notation .

named_notation less_eq_t_G: term.order.less_eq\<^sub>G

sublocale_ext atom: uprod_grounding_lifting
  via term.order: generic_grounding \<mapsto> sub: generic_grounding
  by unfold_locales

sublocale_ext uprod_literal_grounding_lifting
  via atom: uprod_grounding_lifting
  by unfold_locales

text \<open>The literals are also a lifting of the terms, along the composition of the two liftings.\<close>

sublocale_ext uprod_literal: grounding_lifting_composition_to_multiset where
  sub_to_mset = mset_uprod and sub_ground_to_mset = mset_uprod
  via
    atom: grounding_lifting \<mapsto> sub: grounding_lifting,
    literal.ground: conditional_natural_functor_conversion_to_multiset \<mapsto>
      conditional_natural_functor_conversion_to_multiset
  by unfold_locales

sublocale_ext uprod_literal.order: ground_stable_total_wellfounded_multiset_extension where
  less = "(\<prec>\<^sub>t)" and less\<^sub>G = "(\<prec>\<^sub>t\<^sub>G)"
  via
    uprod_literal.composition: grounding_lifting,
    uprod_literal.composition: conditional_natural_functor_conversion_to_multiset
  by unfold_locales

named_notation less_l: uprod_literal.order.multiset_extension
named_notation less_l_G: uprod_literal.order.ground.multiset_extension

lemmas less\<^sub>l_def = uprod_literal.order.multiset_extension_def

text \<open>A positive literal is below the negative literal of the same atom.\<close>

lemma Pos_less_Neg: "uprod_literal.order.multiset_extension (Pos a) (Neg a)"
proof (rule uprod_literal.order.multiset_extension_if_one_step)

  show "uprod_literal.composed_to_mset (Pos a) = mset_uprod a + {#}"
    by simp

  show "uprod_literal.composed_to_mset (Neg a) = mset_uprod a + mset_uprod a"
    by simp
qed simp_all

sublocale_ext literal.order: ground_stable_total_wellfounded_order where
  is_ground = literal.is_ground
  via uprod_literal.order: grounded_order
  unfolding uprod_literal.composed_is_ground_eq[symmetric]
  by unfold_locales

sublocale_ext ground_wellfounded_clause_order_lifting
  via literal.order: ground_stable_order
  by unfold_locales

sublocale atom: uprod_substitution_action_lifting where
  sub_subst = subst and sub_is_ground = is_ground and sub_vars = vars
  by unfold_locales

sublocale_ext uprod_literal_substitution_action_lifting
  via atom: uprod_substitution_action_lifting
  by unfold_locales

sublocale_ext uprod_literal: substitution_action_lifting_composition where
  sub_sub_vars = vars and sub_sub_is_ground = is_ground
  via uprod_literal: natural_functor_composition
  by unfold_locales

sublocale_ext uprod_literal.composition: generic_subst_update_lifting
  via uprod_literal.composition: substitution_action_lifting
  by unfold_locales

sublocale_ext uprod_literal.order: subst_update_stable_multiset_extension where
  sub_vars = vars and base_less = term.order.base_less
  via uprod_literal.order: substitution_multiset_extension
  by unfold_locales

text \<open>The variables of the composition are the variables of the literals.\<close>

sublocale_ext literal.order: subst_update_stable_order where
  vars = literal.vars and base_less = term.order.base_less
  via uprod_literal.order: strict_order, literal: abstract_substitution \<mapsto> abstract_substitution
  unfolding uprod_literal.composed_is_ground_eq[symmetric] uprod_literal.composed_vars_eq[symmetric]
  by unfold_locales

sublocale_ext subst_update_stable_clause_order_lifting
  via literal.order: subst_update_stable_order, literal.order: grounded_order
  by unfold_locales

sublocale_ext term.order.restriction: total_simplification_order
  via term.order.restriction: subterm_property
  by unfold_locales

end

end
