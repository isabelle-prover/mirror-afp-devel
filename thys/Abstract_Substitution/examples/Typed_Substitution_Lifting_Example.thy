theory Typed_Substitution_Lifting_Example
  imports
    Abstract_Substitution.Typed_Substitution_Lifting
    Abstract_Substitution_Instances.Typed_Substitution_First_Order_Term
    Substitution_Lifting_Example
begin


section \<open>Liftings of typed substitutions for sorted first order terms\<close>


subsection \<open>Typed substitution lifting setup\<close>

text \<open>As in \<^theory>\<open>Abstract_Substitution_Examples.Substitution_Lifting_Example\<close>, a lifting
  combines the liftings of the laws needed, here of the typing laws. In a homogeneous lifting, all
  elements have one type.\<close>

locale homogeneous_typed_endomap_lifting =
  endomap_abstract_substitution_lifting +
  homogeneous_typed_subst_stability_lifting where subst = subst +
  homogeneous_replaceable_\<V>_lifting where subst = subst +
  homogeneous_is_welltyped_vars_lifting where subst = subst

locale typed_endomap_lifting =
  endomap_abstract_substitution_lifting +
  typed_subst_stability_lifting where subst = subst +
  replaceable_\<V>_lifting where subst = subst +
  is_welltyped_vars_lifting where subst = subst

text \<open>Sorted terms are their own typed base. Their types are sorts without variables, which
  substitutions leave unchanged.\<close>

locale term_based_homogeneous_typed_endomap_lifting =
  homogeneous_typed_endomap_lifting where
    comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and base_subst = subst_apply_term and
    base_vars = vars_term and apply_subst = apply_subst and base_is_ground = is_ground and
    sub_subst = subst_apply_term and sub_vars = vars_term and sub_is_ground = is_ground and
    to_view = id and from_view = id and subst_to_view = subst_apply_term and
    subst_from_view = subst_apply_term and is_viewable = "single_sort_viewable ()" and
    type_subst = const and type_vars = "const {}" and type_is_ground = "const True" and
    base_welltyped = "welltyped \<F>" and sub_welltyped = "welltyped \<F>"
  for \<F> :: "('f, 'ty) ssig"

locale term_based_typed_endomap_lifting =
  typed_endomap_lifting where
    comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and base_subst = subst_apply_term and
    base_vars = vars_term and apply_subst = apply_subst and base_is_ground = is_ground and
    type_subst = const and type_vars = "const {}" and type_is_ground = "const True" and
    base_welltyped = "welltyped \<F>"
  for \<F> :: "('f, 'ty) ssig"


subsection \<open>Lifting of typed properties from terms to equations\<close>

text \<open>Both sides of an equation have the same sort. The interpretation holds for every signature
  \<open>\<F>\<close> and supplies only the map and set functions of the container.\<close>

global_interpretation equation: term_based_homogeneous_typed_endomap_lifting where
  map = map_equation and to_set = set_equation
  for \<F> :: "('f, 'ty) ssig"
  by unfold_locales

text \<open>Lifted lemmas and definitions\<close>
thm
  equation.is_welltyped_def
  equation.is_welltyped_subst_stability
  equation.is_welltyped_replace_\<V>
  equation.is_welltyped_imp_welltyped_env_on


subsection \<open>We can lift multiple levels\<close>

text \<open>A set of equations is welltyped if all its equations are welltyped: typed liftings stack,
  with the lifted typing of equations as the typing of the elements.\<close>

global_interpretation equation_fset: term_based_typed_endomap_lifting where
  sub_vars = equation.vars and map = fimage and to_set = fset and
  sub_is_ground = equation.is_ground and sub_subst = equation.subst and
  sub_is_welltyped = "equation.is_welltyped \<F>"
  for \<F> :: "('f, 'ty) ssig"
  by unfold_locales

text \<open>Lifted lemmas and definitions\<close>
thm
  equation_fset.is_welltyped_def
  equation_fset.is_welltyped_subst_stability
  equation_fset.is_welltyped_replace_\<V>
  equation_fset.is_welltyped_imp_welltyped_env_on

end
