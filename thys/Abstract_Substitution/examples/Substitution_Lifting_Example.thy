theory Substitution_Lifting_Example
  imports
    Abstract_Substitution.Endomap_Abstract_Substitution_Lifting
    Abstract_Substitution.Substitution_Lifting
    Abstract_Substitution_Instances.Substitution_First_Order_Term
    Monoid_Action.BNF_Setup
begin


subsection \<open>Substitution lifting setup\<close>

text \<open>The container of a lifting is a natural functor. After \<open>setup natural_functor_session\<close>, the
  BNFs defined later in this session are registered as natural functors automatically, and
  @{command natural_functor_interpretations} registers an existing BNF such as \<open>fset\<close>.\<close>

setup natural_functor_session

natural_functor_interpretations fset

text \<open>A lifting locale combines the liftings of the laws needed, here of the variables of an
  instance and of their finiteness.\<close>

locale lifting =
  vars_subst_lifting +
  finite_vars_lifting

text \<open>@{locale endomap_abstract_substitution_lifting} applies a substitution to a container by
  mapping it over the elements.\<close>

locale endomap_lifting =
  endomap_abstract_substitution_lifting +
  lifting where subst = subst

text \<open>The liftings below are based on first-order terms and their substitutions.\<close>

locale term_based_endomap_lifting = endomap_lifting where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and base_subst = subst_apply_term and
  base_vars = vars_term and apply_subst = apply_subst and base_is_ground = is_ground


subsection \<open>Lifting of properties from term to equations\<close>

datatype 't equation = Eq 't 't

text \<open>An interpretation supplies the operations of the elements, here terms, and the map and set
  functions of the container. As a BNF of this session, \<open>equation\<close> is a natural functor, so
  \<open>unfold_locales\<close> discharges all assumptions.\<close>

global_interpretation equation: term_based_endomap_lifting where
  sub_vars = vars_term and sub_subst = subst_apply_term and map = map_equation and
  to_set = set_equation and sub_is_ground = is_ground
  by unfold_locales

text \<open>Lifted lemmas and defintions\<close>
thm
  equation.vars_subst
  equation.finite_vars
  equation.to_fset_is_ground_subst

  equation.vars_def
  equation.subst_def


subsection \<open>We can lift multiple levels\<close>

text \<open>A lifted instance is the element level of the next lifting: \<open>equation.vars\<close>,
  \<open>equation.subst\<close> and \<open>equation.is_ground\<close> are lifted to finite sets, and those to lists.\<close>

global_interpretation equation_fset: term_based_endomap_lifting where
  sub_vars = equation.vars and map = fimage and to_set = fset and
  sub_is_ground = equation.is_ground and sub_subst = equation.subst
  by unfold_locales

text \<open>Lifted lemmas and defintions\<close>
thm
  equation_fset.vars_subst
  equation_fset.finite_vars
  equation_fset.to_fset_is_ground_subst

  equation_fset.vars_def
  equation_fset.subst_def

global_interpretation equation_fset_list: term_based_endomap_lifting where
  sub_vars = equation_fset.vars and map = map and to_set = set and
  sub_is_ground = equation_fset.is_ground and sub_subst = equation_fset.subst
  by unfold_locales

text \<open>Lifted lemmas and defintions\<close>
thm
  equation_fset_list.vars_subst
  equation_fset_list.finite_vars
  equation_fset_list.to_fset_is_ground_subst

  equation_fset_list.vars_def
  equation_fset_list.subst_def

end
