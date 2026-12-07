theory Superposition_Term
  imports
    Abstract_Critical_Pairs.Nonground_Context
    Abstract_Critical_Pairs.Ground_Critical_Pairs
begin


section \<open>Terms\<close>

text \<open>The terms of the calculus are expressions over a base: substitutions map variables to base
  expressions, and the variables of a term are the variables of the base expression it views. For
  terms without a separate base, the base is the terms themselves. Terms have groundings and
  contexts, and the ground terms with their contexts satisfy the critical pair theorem. The
  variables of the terms are the variables whose base expression is a term: a subterm of a ground
  instance lies in the instance of a subterm or below the instance of such a variable, and
  updating such a variable with a ground term rewrites the instances.\<close>

text \<open>The variable laws of the base, which carry over to the terms: the variables of an instance,
  substitutions that agree on the variables, renamings of variables and finitely many variables.\<close>

locale variable_properties =
  vars_subst_view +
  subst_eq_view +
  renaming_variables_view +
  finite_vars_view

locale superposition_term =
  "term": variable_properties where subst = subst +
  "term": grounding where subst = subst +
  context_substitution where subst = subst +
  "context": substitution_action where
    subst = context_subst and is_ground = context_is_ground and vars = context_vars +
  apply_context: vars_operation where
    subst = subst and left_subst = context_subst and left_is_ground = context_is_ground and
    left_vars = context_vars and operation = apply_context +
  context_monoid_grounding where subst = subst +
  ground: ground_critical_pairs where
    apply_context = apply_ground_context and hole = ground_hole and
    compose_context = compose_ground_context +
  context_lifting where subst = subst +
  based_subst_update_rewriting where subst = subst
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    context_vars
begin

text \<open>A term is a variable if it views a variable of the base.\<close>

abbreviation is_Var :: "'t \<Rightarrow> bool" where
  "is_Var t \<equiv> term.base.is_Var (from_view t)"

end

end
