theory Abstract_Substitution_Lifting_Composition
  imports Substitution_Action_Lifting
begin


section \<open>Composition of liftings\<close>

locale grounding_lifting_composition =
  sub: grounding_lifting where
    sub_subst = sub_sub_subst and sub_is_ground = sub_sub_is_ground and
    subst = sub_subst and to_set = sub_to_set and
    sub_to_ground = sub_sub_to_ground and sub_from_ground = sub_sub_from_ground and
    sub_subst_to_ground = sub_sub_subst_to_ground and
    sub_subst_from_ground = sub_sub_subst_from_ground and
    sub_ground_subst = sub_sub_ground_subst and
    subst_to_ground = sub_subst_to_ground and subst_from_ground = sub_subst_from_ground and
    ground_to_set = sub_ground_to_set and ground_subst = sub_ground_subst +
  grounding_lifting where
    sub_subst = sub_subst and sub_is_ground = sub.is_ground and
    sub_to_ground = sub.to_ground and sub_from_ground = sub.from_ground and
    sub_subst_to_ground = sub_subst_to_ground and sub_subst_from_ground = sub_subst_from_ground and
    sub_ground_subst = sub_ground_subst
  for
    sub_sub_subst sub_sub_is_ground and
    sub_subst (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_to_set sub_sub_to_ground sub_sub_from_ground
    sub_sub_subst_to_ground sub_sub_subst_from_ground sub_sub_ground_subst
    sub_subst_to_ground sub_subst_from_ground sub_ground_to_set sub_ground_subst
begin

sublocale_ext natural_functor_composition where "apply" = sub_sub_subst
  via natural_functor
  by unfold_locales

sublocale nonempty_to_set_composition sub_to_set to_set
  by unfold_locales

sublocale_ext conditional_natural_functor_conversion_composition
  via
    ground: conditional_natural_functor_conversion \<mapsto> conditional_natural_functor_conversion,
    sub.ground: conditional_natural_functor_conversion \<mapsto> sub: conditional_natural_functor_conversion
  by unfold_locales

sublocale composition: is_ground_lifting where
  to_set = composed_to_set and sub_is_ground = sub_sub_is_ground
  by unfold_locales

lemma composed_is_ground_eq: "composition.is_ground = is_ground"
  unfolding composition.is_ground_def is_ground_def
  by (simp add: sub.is_ground_def)

sublocale_ext composition.ground: conditional_natural_functor_conversion where
  is_convertible = composition.is_ground
  via composition: conditional_natural_functor_conversion
  unfolding composed_is_ground_eq
  by unfold_locales

sublocale_ext composition: grounding_lifting where
  sub_to_ground = sub_sub_to_ground and sub_from_ground = sub_sub_from_ground
  via composition: conditional_natural_functor_conversion
  by unfold_locales

end

text \<open>The same for substitution actions: the variables of the expressions are the variables of all
  elements of their elements.\<close>

locale substitution_action_lifting_composition =
  sub: substitution_action_lifting where
    sub_subst = sub_sub_subst and sub_vars = sub_sub_vars and sub_is_ground = sub_sub_is_ground and
    subst = sub_subst and to_set = sub_to_set +
  substitution_action_lifting where
    sub_subst = sub_subst and sub_vars = sub.vars and sub_is_ground = sub.is_ground
  for
    sub_sub_subst sub_sub_vars sub_sub_is_ground and
    sub_subst (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_to_set
begin

sublocale_ext natural_functor_composition where "apply" = sub_sub_subst
  via natural_functor
  by unfold_locales

sublocale nonempty_to_set_composition sub_to_set to_set
  by unfold_locales

sublocale composition: substitution_action_lifting where
  sub_subst = sub_sub_subst and sub_vars = sub_sub_vars and sub_is_ground = sub_sub_is_ground and
  to_set = composed_to_set
  by unfold_locales

lemma composed_vars_eq: "composition.vars = vars"
  by (rule ext, unfold composition.vars_def vars_def sub.vars_def) blast

end

end
