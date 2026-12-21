theory Evaluation_Kernel
  imports Nonground_Context
begin


section \<open>The kernel of an evaluation\<close>

text \<open>The terms view base expressions with all their variables and have ground terms. An
  evaluation of the base expressions gives every ground term a value, and the kernel of these
  values is an equivalence on the ground terms.\<close>

locale evaluation_kernel =
  "term": based_substitution_all_vars_view where subst = subst +
  "term": grounding where subst = subst and to_ground = to_ground +
  evaluation where subst = base_subst and vars = base_vars and is_ground = base_is_ground
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G"
begin

text \<open>The value of a ground term. A ground expression has no variables, so its value does not
  depend on the valuation.\<close>

definition term_value where
  "term_value t\<^sub>G = eval (from_view (from_ground t\<^sub>G)) undefined"

lemma eval_from_ground [simp]: "eval (from_view (from_ground t\<^sub>G)) \<alpha> = term_value t\<^sub>G"
  unfolding term_value_def
  using term.base.is_ground_from_view[OF term.from_is_viewable]
  by (blast intro: eval_ground)

text \<open>The kernel of the values of the ground terms.\<close>

definition kernel :: "'t\<^sub>G rel" where
  "kernel = {(t\<^sub>G, t\<^sub>G'). term_value t\<^sub>G = term_value t\<^sub>G'}"

lemma kernel_is_equivalence: "refl kernel" "trans kernel" "sym kernel"
  unfolding kernel_def
  by (auto simp: refl_on_def trans_def sym_def)

text \<open>A grounding gives the valuation that maps a variable to the value of its instance.\<close>

lemma term_value_subst:
  assumes "is_ground (t \<cdot>t \<gamma>)"
  shows "term_value (to_ground (t \<cdot>t \<gamma>)) = eval (from_view t) (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>)"
proof -

  have "base_vars (from_view t \<cdot>b \<gamma>) = {}"
    using assms
    by (metis term.from_view_subst term.base_vars_from_view term.is_ground_imp)

  then have "eval (from_view t \<cdot>b \<gamma>) \<alpha> = eval (from_view t) (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>)"
    by (blast intro: eval_subst)

  then show ?thesis
    using eval_from_ground[of "to_ground (t \<cdot>t \<gamma>)" \<alpha>] term.from_to[OF assms]
    by (simp add: term.from_view_subst)
qed

end

text \<open>The kernel is a congruence if it is compatible with the contexts of the ground terms: the
  value of a ground term in a context is determined by the value of the term. This law does not
  follow from the laws of the evaluation, which only relate the value of an instance to the values
  of the substitution.\<close>

locale kernel_congruence =
  evaluation_kernel where subst = subst and to_ground = to_ground +
  context_rewriting where
    apply_context = apply_ground_context and hole = ground_hole and
    compose_context = compose_ground_context +
  apply_ground_context_notation where apply_ground_context = apply_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G" and
    ground_hole :: 'c\<^sub>G and
    compose_ground_context :: "'c\<^sub>G \<Rightarrow> 'c\<^sub>G \<Rightarrow> 'c\<^sub>G" +
  assumes kernel_compatible_with_context: "compatible_with_context kernel"
begin

lemmas kernel_is_congruence = kernel_is_equivalence kernel_compatible_with_context

end

text \<open>With nonground contexts and a variable of the terms, the kernel of an evaluation is
  compatible with the ground contexts by the substitution law: a ground term in a ground context is
  the instance of the context around the variable, with the term for the variable, and the values
  of the two instances only differ in the value of the variable. Without a variable of the terms,
  the laws of the evaluation do not relate the value of a ground term to the values of its
  subterms, and the kernel need not be compatible.\<close>

locale nonground_context_evaluation =
  context_substitution where subst = subst +
  context_monoid_grounding where subst = subst and to_ground = to_ground +
  evaluation_kernel where subst = subst and to_ground = to_ground +
  "term": subst_update_view where subst = subst
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G"
begin

sublocale ground_context: context_rewriting where
  apply_context = apply_ground_context and hole = ground_hole and
  compose_context = compose_ground_context
  by unfold_locales

lemma kernel_compatible_with_context_if_view_var:
  assumes
    exists_nonground: term.exists_nonground and
    x: "is_viewable (x \<cdot>v id_subst)"
  shows "ground_context.compatible_with_context kernel"
proof -

  define X where "X = to_view (x \<cdot>v id_subst)"

  have valid: "is_valid_update x (from_view (from_ground u))" for u
    using exists_nonground x term.is_valid_update_from_view_iff
    by blast

  have X_subst: "X \<cdot>t id_subst\<lbrakk>x := from_view (from_ground u)\<rbrakk> = from_ground u" for u
  proof -

    have "from_view (X \<cdot>t id_subst\<lbrakk>x := from_view (from_ground u)\<rbrakk>) = from_view (from_ground u)"
      unfolding X_def term.from_view_subst
      using x valid exists_nonground
      by (simp add: term.id_subst_subst_update)

    then show ?thesis
      by simp
  qed

  have context_subst:
    "(context_from_ground c)\<langle>X\<rangle> \<cdot>t id_subst\<lbrakk>x := from_view (from_ground u)\<rbrakk> = from_ground c\<langle>u\<rangle>\<^sub>G"
    for c u
    unfolding apply_context.subst_operation apply_context.from_ground_operation X_subst
    by simp

  have ground_vars: "base_vars (from_view (from_ground t)) = {}" for t
    using term.base.is_ground_from_view[OF term.from_is_viewable] term.base.is_ground_imp
    by blast

  have eval_apply_context:
    "eval (from_view (from_ground c\<langle>u\<rangle>\<^sub>G)) \<alpha> =
      eval (from_view (context_from_ground c)\<langle>X\<rangle>)
        (\<lambda>y. eval (y \<cdot>v id_subst\<lbrakk>x := from_view (from_ground u)\<rbrakk>) \<alpha>)"
    for c u \<alpha>
    unfolding context_subst[symmetric] term.from_view_subst
  proof (rule eval_subst)
    fix y
    assume
      "y \<in> base_vars
        (from_view (context_from_ground c)\<langle>X\<rangle> \<cdot>b id_subst\<lbrakk>x := from_view (from_ground u)\<rbrakk>)"

    then show "is_valid_value y (\<alpha> y)"
      using ground_vars[of "c\<langle>u\<rangle>\<^sub>G"] context_subst[of c u]
      unfolding term.from_view_subst[symmetric]
      by simp
  qed

  have
    "eval (from_view (from_ground c\<langle>t\<rangle>\<^sub>G)) \<alpha> = eval (from_view (from_ground c\<langle>t'\<rangle>\<^sub>G)) \<alpha>"
    if eq: "eval (from_view (from_ground t)) \<alpha> = eval (from_view (from_ground t')) \<alpha>"
    for t t' c \<alpha>
  proof -

    have
      "eval (y \<cdot>v id_subst\<lbrakk>x := from_view (from_ground t)\<rbrakk>) \<alpha> =
        eval (y \<cdot>v id_subst\<lbrakk>x := from_view (from_ground t')\<rbrakk>) \<alpha>" for y
      using eq valid exists_nonground
      by (metis term.subst_of_same term.subst_update_other)

    then show ?thesis
      unfolding eval_apply_context
      by simp
  qed

  then show ?thesis
    unfolding kernel_def term_value_def ground_context.compatible_with_context_def
    by blast
qed

end

text \<open>So with a variable of the view, the kernel of an evaluation is a congruence.\<close>

locale_ext view_var_evaluation =
  nonground_context_evaluation where subst = subst +
  "term": view_var
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
  via "term": based_substitution_all_vars_view
begin

sublocale_ext kernel_congruence
  via evaluation_kernel
proof unfold_locales

  show "ground_context.compatible_with_context kernel"
    using
      term.exists_view_var
      kernel_compatible_with_context_if_view_var[OF term.exists_nonground_view]
    by blast
qed

end

end
