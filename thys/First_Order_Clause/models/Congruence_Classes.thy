theory Congruence_Classes
  imports
    First_Order_Clause.Nonground_Entailment
    Abstract_Critical_Pairs.Evaluation_Kernel
    Abstract_Substitution.Typed_Substitution
begin


section \<open>The classes of a congruence on the ground terms\<close>

text \<open>The terms whose congruences give structures: typed terms that view base expressions, with
  witnesses for the types, and the laws on the views that let the class of an instance follow the
  instance of the variables.\<close>

locale congruence_class_terms =
  based_subst_update_rewriting where
    subst = subst and apply_ground_context = apply_ground_context and
    base_vars = "base_vars :: 'ts \<Rightarrow> 'v set" +
  "term": based_typed_substitution where
    subst = subst and type_vars = "type_vars :: 'ty \<Rightarrow> 'v set" +
  base: witnessed_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  base: type_vars_dependencies where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  base: typed_merged_grounding where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  "term": vars_subst_view where subst = subst +
  "term": subst_eq_view where subst = subst +
  "term": base_typed_subst_stability where subst = subst +
  "term": view_independent_types where subst = subst +
  "term": is_viewable_if_view_var where subst = subst +
  apply_ground_context_notation where apply_ground_context = apply_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G"

text \<open>A congruence on the ground terms of such terms gives a structure whose values are sets of
  ground base expressions: the classes of the congruence.\<close>

locale congruence_classes =
  congruence_class_terms where
    subst = subst and apply_ground_context = apply_ground_context and
    base_vars = "base_vars :: 'ts \<Rightarrow> 'v set" and type_vars = type_vars +
  term_entailment where subst = subst and apply_ground_context = apply_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G" and
    type_vars :: "'ty \<Rightarrow> 'v set"
begin

text \<open>The class of a ground base expression: the expression and the ground expressions that are
  congruent to it. Base expressions are congruent if they are viewable and their views are
  congruent, so the class of an expression that is not viewable is its singleton.\<close>

definition class_of :: "'ts \<Rightarrow> 'ts set" where
  "class_of t = {t'. base_is_ground t' \<and> (t' = t \<or> base_congruence t t')}"

text \<open>The value of a base expression is the class of an instance by representatives of the values
  of its variables, chosen by \<open>SOME\<close>. The choice does not matter: by
  \<open>class_of_subst_cong\<close>, instances by representatives of the same values have the same class.\<close>

definition class_eval :: "'ts \<Rightarrow> ('v \<Rightarrow> 'ts set) \<Rightarrow> 'ts set" where
  "class_eval t \<alpha> = class_of (t \<cdot>b (SOME \<gamma>. \<forall>x \<in> base_vars t. x \<cdot>v \<gamma> \<in> \<alpha> x))"

text \<open>A valid value of a variable is the class of a ground expression that is a valid update of
  the variable. A class has a type under values of the variables if one of its members has, in
  some typing context, an instance of the type by representatives of the values of the type
  variables.\<close>

definition class_is_valid_value :: "'v \<Rightarrow> 'ts set \<Rightarrow> bool" where
  "class_is_valid_value x A \<longleftrightarrow> (\<exists>u. base_is_ground u \<and> is_valid_update x u \<and> A = class_of u)"

definition class_has_type :: "('v \<Rightarrow> 'ts set) \<Rightarrow> 'ts set \<Rightarrow> 'ty \<Rightarrow> bool" where
  "class_has_type \<alpha> A \<tau> \<longleftrightarrow>
    (\<exists>t \<in> A. \<exists>\<gamma>. (\<forall>x \<in> type_vars \<tau>. x \<cdot>v \<gamma> \<in> \<alpha> x) \<and> (\<exists>\<V>. base_welltyped \<V> t (\<tau> \<cdot>\<tau> \<gamma>)))"

lemma class_of_eq_if_in:
  assumes "t' \<in> class_of t"
  shows "class_of t' = class_of t"
  using assms sym trans
  unfolding class_of_def sym_def trans_def
  by blast

lemma in_class_of_iff: "t' \<in> class_of t \<longleftrightarrow> base_is_ground t' \<and> (t' = t \<or> base_congruence t t')"
  unfolding class_of_def
  by simp

lemma valid_class_member:
  assumes
    exists_nonground: term.exists_nonground and
    A: "class_is_valid_value x A" and
    u: "u \<in> A"
  shows "base_is_ground u" "is_valid_update x u" "A = class_of u"
proof -

  obtain u' where
    u'_is_ground: "base_is_ground u'" and
    u'_is_valid: "is_valid_update x u'" and
    A_def: "A = class_of u'"
    using A
    unfolding class_is_valid_value_def
    by blast

  show "base_is_ground u"
    using u
    unfolding A_def in_class_of_iff
    by blast

  show "A = class_of u"
    using class_of_eq_if_in u
    unfolding A_def
    by simp

  show "is_valid_update x u"
  proof (cases "u = u'")
    case True

    then show ?thesis
      using u'_is_valid
      by simp
  next
    case False

    then have u_u': "base_congruence u' u"
      using u
      unfolding A_def in_class_of_iff
      by blast

    then have "is_viewable (x \<cdot>v id_subst)"
      using term.is_viewable_var_if_is_valid_update[OF exists_nonground u'_is_valid]
      by blast

    then show ?thesis
      using term.is_valid_update_from_view_iff[OF exists_nonground, of x "to_view u"]
        term.base.view.from_to u_u'
      by simp
  qed
qed

text \<open>Representatives do not matter.\<close>

lemma class_of_subst_cong:
  assumes
    exists_nonground: term.exists_nonground and
    \<gamma>: "\<And>x. x \<in> base_vars b \<Longrightarrow> base_is_ground (x \<cdot>v \<gamma>) \<and> is_valid_update x (x \<cdot>v \<gamma>)" and
    \<gamma>': "\<And>x. x \<in> base_vars b \<Longrightarrow> x \<cdot>v \<gamma>' \<in> class_of (x \<cdot>v \<gamma>) \<and> is_valid_update x (x \<cdot>v \<gamma>')"
  shows "class_of (b \<cdot>b \<gamma>') = class_of (b \<cdot>b \<gamma>)"
proof -

  have base_exists_nonground: term.base.exists_nonground
    using exists_nonground
    unfolding term.base_exists_nonground_iff_exists_nonground .

  have "class_of (b \<cdot>b \<gamma>') = class_of (b \<cdot>b \<gamma>)"
    if "finite X"
      "\<And>x. x \<in> base_vars b \<Longrightarrow> x \<cdot>v \<gamma>' \<in> class_of (x \<cdot>v \<gamma>) \<and> is_valid_update x (x \<cdot>v \<gamma>')"
      "\<And>x. x \<in> base_vars b \<Longrightarrow> x \<notin> X \<Longrightarrow> x \<cdot>v \<gamma>' = x \<cdot>v \<gamma>"
    for X \<gamma>'
    using that
  proof (induction X arbitrary: \<gamma>' rule: finite_induct)
    case empty

    then have "b \<cdot>b \<gamma>' = b \<cdot>b \<gamma>"
      using term.base.subst_eq
      by blast

    then show ?case
      by simp
  next
    case (insert x X)

    show ?case
    proof (cases "x \<in> base_vars b \<and> x \<cdot>v \<gamma>' \<noteq> x \<cdot>v \<gamma>")
      case False

      then show ?thesis
        using insert.IH insert.prems
        by blast
    next
      case True

      then have x_in_b: "x \<in> base_vars b" and x_\<gamma>'_x_\<gamma>: "x \<cdot>v \<gamma>' \<noteq> x \<cdot>v \<gamma>"
        by simp_all

      define \<gamma>'' where "\<gamma>'' = \<gamma>'\<lbrakk>x := x \<cdot>v \<gamma>\<rbrakk>"

      have x_\<gamma>: "base_is_ground (x \<cdot>v \<gamma>)" "is_valid_update x (x \<cdot>v \<gamma>)"
        using \<gamma>[OF x_in_b]
        by simp_all

      have \<gamma>''_x: "x \<cdot>v \<gamma>'' = x \<cdot>v \<gamma>"
        unfolding \<gamma>''_def
        using term.base.subst_update_same[OF base_exists_nonground x_\<gamma>(2)] .

      have \<gamma>''_other: "y \<cdot>v \<gamma>'' = y \<cdot>v \<gamma>'" if "y \<noteq> x" for y
        unfolding \<gamma>''_def
        using term.base.subst_update_other[OF base_exists_nonground that] .

      have IH: "class_of (b \<cdot>b \<gamma>'') = class_of (b \<cdot>b \<gamma>)"
      proof (rule insert.IH)
        fix y
        assume "y \<in> base_vars b"

        then show "y \<cdot>v \<gamma>'' \<in> class_of (y \<cdot>v \<gamma>) \<and> is_valid_update y (y \<cdot>v \<gamma>'')"
          using insert.prems(1) \<gamma>''_x \<gamma>''_other x_\<gamma> in_class_of_iff
          by (cases "y = x") auto
      next
        fix y
        assume "y \<in> base_vars b" "y \<notin> X"

        then show "y \<cdot>v \<gamma>'' = y \<cdot>v \<gamma>"
          using insert.prems(2) \<gamma>''_x \<gamma>''_other
          by (cases "y = x") auto
      qed

      have x_congruence: "base_congruence (x \<cdot>v \<gamma>) (x \<cdot>v \<gamma>')"
        using insert.prems(1)[OF x_in_b] x_\<gamma>'_x_\<gamma>
        unfolding in_class_of_iff
        by blast

      have "is_viewable (x \<cdot>v id_subst)"
        using term.is_viewable_var_if_is_valid_update[OF exists_nonground x_\<gamma>(2)] x_congruence
        by blast

      then have b_is_viewable: "is_viewable b"
        using term.is_viewable_if_view_var[OF x_in_b]
        by blast

      define t where "t = to_view b"

      have b: "b = from_view t"
        unfolding t_def
        using term.base.view.from_to[OF b_is_viewable]
        by simp

      have b_\<gamma>'_is_ground: "base_is_ground (b \<cdot>b \<gamma>')"
        using insert.prems(1) in_class_of_iff term.base.is_grounding_if_vars_grounded
        by blast

      then have t_\<gamma>'_is_ground: "is_ground (t \<cdot>t \<gamma>')"
        unfolding term.base.view_is_ground_eq term.from_view_subst b[symmetric] .

      have b_\<gamma>''_is_ground: "base_is_ground (b \<cdot>b \<gamma>'')"
        unfolding \<gamma>''_def
        using term.base.ground_subst_update[OF x_\<gamma>(2) x_\<gamma>(1) b_\<gamma>'_is_ground] .

      have "(to_ground (t \<cdot>t \<gamma>''), to_ground (t \<cdot>t \<gamma>')) \<in> I"
        unfolding \<gamma>''_def
        using
          subst_update_congruent[OF exists_nonground t_\<gamma>'_is_ground _ x_\<gamma>(2) x_\<gamma>(1)] x_in_b
          x_congruence
        unfolding b term.base_vars_from_view
        by blast

      then have "b \<cdot>b \<gamma>'' \<in> class_of (b \<cdot>b \<gamma>')"
        using b_\<gamma>''_is_ground sym
        unfolding in_class_of_iff b term.from_view_subst[symmetric]
        by (auto dest: symD)

      then show ?thesis
        using IH class_of_eq_if_in
        by metis
    qed
  qed

  then show ?thesis
    using base.finite_vars \<gamma>'
    by blast
qed

lemma obtain_subst_of_members:
  assumes
    exists_nonground: term.exists_nonground and
    finite_X: "finite X" and
    \<alpha>: "\<And>x. x \<in> X \<Longrightarrow> class_is_valid_value x (\<alpha> x)" and
    f: "\<And>x. x \<in> X \<Longrightarrow> f x \<in> \<alpha> x"
  obtains \<gamma> where "\<And>x. x \<in> X \<Longrightarrow> x \<cdot>v \<gamma> = f x"
proof -

  obtain \<gamma> where
    \<gamma>: "\<forall>x. x \<cdot>v \<gamma> = (if x \<in> X \<and> is_valid_update x (f x) then f x else x \<cdot>v id_subst)"
    using term.base.exists_subst_updates[OF _ finite_X, of f id_subst] exists_nonground
    unfolding term.base_exists_nonground_iff_exists_nonground
    by fast

  show ?thesis
  proof (rule that)
    fix x
    assume "x \<in> X"

    then show "x \<cdot>v \<gamma> = f x"
      using \<gamma> f valid_class_member(2)[OF exists_nonground \<alpha>]
      by simp
  qed
qed

lemma obtain_representatives:
  assumes
    exists_nonground: term.exists_nonground and
    finite_X: "finite X" and
    \<alpha>: "\<And>x. x \<in> X \<Longrightarrow> class_is_valid_value x (\<alpha> x)"
  obtains \<gamma> where "\<And>x. x \<in> X \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x"
proof -

  define f where "f x = (SOME u. u \<in> \<alpha> x)" for x

  have f: "f x \<in> \<alpha> x" if "x \<in> X" for x
    using \<alpha>[OF that] someI in_class_of_iff
    unfolding f_def class_is_valid_value_def
    by metis

  obtain \<gamma> where "\<And>x. x \<in> X \<Longrightarrow> x \<cdot>v \<gamma> = f x"
    using obtain_subst_of_members[OF exists_nonground finite_X \<alpha> f]
    by blast

  then show ?thesis
    using that f
    by metis
qed

lemma class_eval_eq:
  assumes
    exists_nonground: term.exists_nonground and
    \<alpha>: "\<And>x. x \<in> base_vars b \<Longrightarrow> class_is_valid_value x (\<alpha> x)" and
    \<gamma>: "\<And>x. x \<in> base_vars b \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x"
  shows "class_eval b \<alpha> = class_of (b \<cdot>b \<gamma>)"
proof -

  define \<gamma>' where "\<gamma>' = (SOME \<gamma>. \<forall>x \<in> base_vars b. x \<cdot>v \<gamma> \<in> \<alpha> x)"

  have \<gamma>': "x \<cdot>v \<gamma>' \<in> \<alpha> x" if "x \<in> base_vars b" for x
    using someI[of "\<lambda>\<gamma>. \<forall>x \<in> base_vars b. x \<cdot>v \<gamma> \<in> \<alpha> x"] \<gamma> that
    unfolding \<gamma>'_def
    by blast

  have "class_of (b \<cdot>b \<gamma>) = class_of (b \<cdot>b \<gamma>')"
  proof (rule class_of_subst_cong[OF exists_nonground])
    fix x
    assume x: "x \<in> base_vars b"

    show "base_is_ground (x \<cdot>v \<gamma>') \<and> is_valid_update x (x \<cdot>v \<gamma>')"
      using valid_class_member(1,2)[OF exists_nonground \<alpha>[OF x] \<gamma>'[OF x]]
      by simp

    show "x \<cdot>v \<gamma> \<in> class_of (x \<cdot>v \<gamma>') \<and> is_valid_update x (x \<cdot>v \<gamma>)"
      using valid_class_member(2,3)[OF exists_nonground \<alpha>[OF x]] \<gamma>'[OF x] \<gamma>[OF x]
      by simp
  qed

  then show ?thesis
    unfolding class_eval_def \<gamma>'_def
    by simp
qed

lemma class_eval_if_not_exists_nonground:
  assumes "\<not> term.exists_nonground"
  shows "class_eval b \<alpha> = class_of b"
  using assms
  unfolding class_eval_def term.base_exists_nonground_iff_exists_nonground[symmetric]
  by simp

lemma in_class_eval:
  assumes
    exists_nonground: term.exists_nonground and
    \<alpha>: "\<And>x. x \<in> base_vars b \<Longrightarrow> class_is_valid_value x (\<alpha> x)" and
    \<gamma>: "\<And>x. x \<in> base_vars b \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x"
  shows "b \<cdot>b \<gamma> \<in> class_eval b \<alpha>"
proof -

  have "base_is_ground (b \<cdot>b \<gamma>)"
    using \<gamma> valid_class_member(1)[OF exists_nonground \<alpha>] term.base.is_grounding_if_vars_grounded
    by blast

  moreover have "class_eval b \<alpha> = class_of (b \<cdot>b \<gamma>)"
    using \<alpha> \<gamma>
    by (rule class_eval_eq[OF exists_nonground])

  ultimately show ?thesis
    by (simp add: in_class_of_iff)
qed

text \<open>Classes of non-viewable expressions are singletons.\<close>

lemma eq_if_in_class_of_not_viewable:
  assumes "b' \<in> class_of b" "\<not> is_viewable b"
  shows "b' = b"
  using assms
  unfolding in_class_of_iff
  by simp

text \<open>A variable that is not viewable has only non-viewable valid updates, so its valid values
  are singletons.\<close>

lemma eq_if_valid_value_not_viewable:
  assumes
    exists_nonground: term.exists_nonground and
    y: "\<not> is_viewable (y \<cdot>v id_subst)" and
    A: "class_is_valid_value y A" and
    u: "u \<in> A" and
    u': "u' \<in> A"
  shows "u' = u"
proof -

  have "\<not> is_viewable u"
    using
      term.is_viewable_var_if_is_valid_update[OF exists_nonground
        valid_class_member(2)[OF exists_nonground A u]]
      y
    by blast

  then show ?thesis
    using eq_if_in_class_of_not_viewable u' valid_class_member(3)[OF exists_nonground A u]
    by blast
qed


subsection \<open>The laws of evaluation\<close>

text \<open>The class structure is an evaluation of the base expressions.\<close>

sublocale "class": typed_valuation where
  subst = base_subst and vars = base_vars and is_ground = base_is_ground and
  welltyped = base_welltyped and eval = class_eval and is_valid_value = class_is_valid_value and
  has_type = class_has_type
proof unfold_locales

  have exists_nonground_if: term.exists_nonground if term.base.exists_nonground
    using that
    unfolding term.base_exists_nonground_iff_exists_nonground .

  show valid_value_eval: "class_is_valid_value x (class_eval (x \<cdot>v \<sigma>) \<alpha>)"
    if
      base_exists_nonground: term.base.exists_nonground and
      \<alpha>: "\<And>y. y \<in> base_vars (x \<cdot>v \<sigma>) \<Longrightarrow> class_is_valid_value y (\<alpha> y)"
    for x \<sigma> \<alpha>
  proof -

    note exists_nonground = exists_nonground_if[OF base_exists_nonground]

    obtain \<gamma> where \<gamma>: "\<And>y. y \<in> base_vars (x \<cdot>v \<sigma>) \<Longrightarrow> y \<cdot>v \<gamma> \<in> \<alpha> y"
      using obtain_representatives[OF exists_nonground base.finite_vars \<alpha>]
      by blast

    have class_eval: "class_eval (x \<cdot>v \<sigma>) \<alpha> = class_of (x \<cdot>v \<sigma> \<cdot>b \<gamma>)"
      using class_eval_eq[OF exists_nonground \<alpha> \<gamma>] .

    have is_ground: "base_is_ground (x \<cdot>v \<sigma> \<cdot>b \<gamma>)"
      using \<gamma> valid_class_member(1)[OF exists_nonground \<alpha>] term.base.is_grounding_if_vars_grounded
      by blast

    have "is_valid_update x (x \<cdot>v \<sigma> \<cdot>b \<gamma>)"
      using term.base.is_valid_update_apply_subst[OF base_exists_nonground, of x "\<sigma> \<odot> \<gamma>"]
      unfolding term.base.comp_subst_iff[OF base_exists_nonground] .

    then show ?thesis
      using class_eval is_ground
      unfolding class_is_valid_value_def
      by blast
  qed

  show "class_eval (x \<cdot>v id_subst) \<alpha> = \<alpha> x"
    if
      base_exists_nonground: term.base.exists_nonground and
      x: "class_is_valid_value x (\<alpha> x)"
    for x \<alpha>
  proof -

    note exists_nonground = exists_nonground_if[OF base_exists_nonground]

    have vars_x: "base_vars (x \<cdot>v id_subst) = {x}"
      using base.vars_id_subst[OF base_exists_nonground] .

    obtain \<gamma> where \<gamma>: "x \<cdot>v \<gamma> \<in> \<alpha> x"
      using obtain_representatives[OF exists_nonground, of "{x}" \<alpha>] x
      by auto

    have "class_eval (x \<cdot>v id_subst) \<alpha> = class_of (x \<cdot>v id_subst \<cdot>b \<gamma>)"
      using class_eval_eq[OF exists_nonground, of "x \<cdot>v id_subst" \<alpha> \<gamma>] x \<gamma>
      unfolding vars_x
      by fast

    then show ?thesis
      using
        valid_class_member(3)[OF exists_nonground x \<gamma>]
        term.base.apply_subst_subst[OF base_exists_nonground]
      by simp
  qed

  show "class_eval (b \<cdot>b \<sigma>) \<alpha> = class_eval b (\<lambda>x. class_eval (x \<cdot>v \<sigma>) \<alpha>)"
    if \<alpha>: "\<And>x. x \<in> base_vars (b \<cdot>b \<sigma>) \<Longrightarrow> class_is_valid_value x (\<alpha> x)"
    for b \<sigma> \<alpha>
  proof (cases term.exists_nonground)
    case False

    then have "b \<cdot>b \<sigma> = b"
      unfolding term.base_exists_nonground_iff_exists_nonground[symmetric]
      by simp

    then show ?thesis
      using class_eval_if_not_exists_nonground[OF False]
      by simp
  next
    case exists_nonground: True

    have base_exists_nonground: term.base.exists_nonground
      using exists_nonground
      unfolding term.base_exists_nonground_iff_exists_nonground .

    obtain \<gamma> where \<gamma>: "\<And>x. x \<in> base_vars (b \<cdot>b \<sigma>) \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x"
      using obtain_representatives[OF exists_nonground base.finite_vars \<alpha>]
      by blast

    have vars_x: "base_vars (x \<cdot>v \<sigma>) \<subseteq> base_vars (b \<cdot>b \<sigma>)" if "x \<in> base_vars b" for x
      using that
      unfolding term.base.vars_subst
      by blast

    have \<alpha>': "class_eval (x \<cdot>v \<sigma>) \<alpha> = class_of (x \<cdot>v \<sigma> \<cdot>b \<gamma>)" if "x \<in> base_vars b" for x
      using class_eval_eq[OF exists_nonground, of "x \<cdot>v \<sigma>" \<alpha> \<gamma>] \<alpha> \<gamma> vars_x[OF that]
      by blast

    have "class_eval b (\<lambda>x. class_eval (x \<cdot>v \<sigma>) \<alpha>) = class_of (b \<cdot>b (\<sigma> \<odot> \<gamma>))"
    proof (rule class_eval_eq[OF exists_nonground])
      fix x
      assume x: "x \<in> base_vars b"

      show "class_is_valid_value x (class_eval (x \<cdot>v \<sigma>) \<alpha>)"
        using valid_value_eval[OF base_exists_nonground] \<alpha> vars_x[OF x]
        by blast

      have "base_is_ground (x \<cdot>v \<sigma> \<cdot>b \<gamma>)"
        using
          \<gamma> valid_class_member(1)[OF exists_nonground \<alpha>] vars_x[OF x]
          term.base.is_grounding_if_vars_grounded
        by blast

      then show "x \<cdot>v \<sigma> \<odot> \<gamma> \<in> class_eval (x \<cdot>v \<sigma>) \<alpha>"
        unfolding \<alpha>'[OF x] term.base.comp_subst_iff[OF base_exists_nonground] in_class_of_iff
        by simp
    qed

    then show ?thesis
      using class_eval_eq[OF exists_nonground \<alpha> \<gamma>]
      unfolding term.base.subst_comp_subst
      by blast
  qed

  show "class_eval b \<alpha> = class_eval b \<alpha>'" if "\<And>x. x \<in> base_vars b \<Longrightarrow> \<alpha> x = \<alpha>' x" for b \<alpha> \<alpha>'
    using that
    unfolding class_eval_def
    by simp
qed


subsection \<open>The laws of typing\<close>

text \<open>A typed valuation has representatives that preserve the types: choose in the class of every
  variable of the dependency closure a member of its type.\<close>

lemma obtain_typed_representatives:
  assumes
    exists_nonground: term.exists_nonground and
    finite_X: "finite X" and
    \<alpha>: "class.typed_valuation_on (term.base.dependency_closure \<V> X) \<V> \<alpha>"
  obtains \<gamma> where
    "\<And>x. x \<in> term.base.dependency_closure \<V> X \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x"
    "term.base.type_preserving_within (term.base.dependency_closure \<V> X) \<V> \<gamma>"
proof -

  define C where "C = term.base.dependency_closure \<V> X"

  have finite_C: "finite C"
    unfolding C_def
    using base.finite_dependency_closure finite_X
    by blast

  have \<alpha>_valid: "class_is_valid_value x (\<alpha> x)" if "x \<in> C" for x
    using \<alpha> that
    unfolding C_def class.typed_valuation_on_def
    by blast

  have \<alpha>_typed: "class_has_type \<alpha> (\<alpha> x) \<tau>'"
    if "x \<in> C" "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>'" for x \<tau>'
    using \<alpha> that
    unfolding C_def class.typed_valuation_on_def
    by blast

  have "\<exists>u \<in> \<alpha> x. \<forall>\<tau>'. base_welltyped \<V> (x \<cdot>v id_subst) \<tau>' \<longrightarrow> class_has_type \<alpha> {u} \<tau>'"
    if x: "x \<in> C" for x
  proof (cases "\<exists>\<tau>\<^sub>x. base_welltyped \<V> (x \<cdot>v id_subst) \<tau>\<^sub>x")
    case True

    then obtain \<tau>\<^sub>x where \<tau>\<^sub>x: "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>\<^sub>x"
      by blast

    then obtain u where u: "u \<in> \<alpha> x" and u_typed: "class_has_type \<alpha> {u} \<tau>\<^sub>x"
      using \<alpha>_typed[OF x]
      unfolding class_has_type_def
      by blast

    then show ?thesis
      using \<tau>\<^sub>x term.base.right_uniqueD
      by blast
  next
    case False

    obtain u where "u \<in> \<alpha> x"
      using \<alpha>_valid[OF x] in_class_of_iff
      unfolding class_is_valid_value_def
      by blast

    then show ?thesis
      using False
      by blast
  qed

  then obtain f where
    f: "\<And>x. x \<in> C \<Longrightarrow> f x \<in> \<alpha> x" and
    f_typed: "\<And>x \<tau>'. x \<in> C \<Longrightarrow> base_welltyped \<V> (x \<cdot>v id_subst) \<tau>' \<Longrightarrow> class_has_type \<alpha> {f x} \<tau>'"
    by metis

  obtain \<gamma> where \<gamma>: "\<And>x. x \<in> C \<Longrightarrow> x \<cdot>v \<gamma> = f x"
    using obtain_subst_of_members[OF exists_nonground finite_C \<alpha>_valid f]
    by blast

  have type_preserving: "term.base.type_preserving_within C \<V> \<gamma>"
  proof (intro ballI allI impI)
    fix x \<tau>'
    assume x: "x \<in> C" and \<tau>': "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>'"

    obtain \<gamma>\<^sub>x \<V>' where
      \<gamma>\<^sub>x: "\<And>y. y \<in> type_vars \<tau>' \<Longrightarrow> y \<cdot>v \<gamma>\<^sub>x \<in> \<alpha> y" and
      f_x_welltyped: "base_welltyped \<V>' (f x) (\<tau>' \<cdot>\<tau> \<gamma>\<^sub>x)"
      using f_typed[OF x \<tau>']
      unfolding class_has_type_def
      by blast

    have "y \<cdot>v \<gamma>\<^sub>x = y \<cdot>v \<gamma>" if y: "y \<in> type_vars \<tau>'" for y
    proof -

      have y_in_C: "y \<in> C"
        using term.base.dependency_closure_closed x \<tau>' y
        unfolding C_def term.base.depends_on_def
        by blast

      have "\<not> is_viewable (y \<cdot>v id_subst)"
        using term.not_depends_on_view_var \<tau>' y
        unfolding term.base.depends_on_def
        by blast

      then show ?thesis
        using
          eq_if_valid_value_not_viewable[OF exists_nonground _ \<alpha>_valid[OF y_in_C]] \<gamma>\<^sub>x[OF y]
          f[OF y_in_C] \<gamma>[OF y_in_C]
        by simp
    qed

    then have "\<tau>' \<cdot>\<tau> \<gamma>\<^sub>x = \<tau>' \<cdot>\<tau> \<gamma>"
      by (rule base.type.subst_eq)

    moreover have "base_is_ground (f x)"
      using valid_class_member(1)[OF exists_nonground \<alpha>_valid[OF x] f[OF x]] .

    ultimately show "base_welltyped \<V> (x \<cdot>v \<gamma>) (\<tau>' \<cdot>\<tau> \<gamma>)"
      using f_x_welltyped \<gamma>[OF x] base.is_ground_replace_\<V>_welltyped
      by fastforce
  qed

  show ?thesis
    using that f \<gamma> type_preserving
    unfolding C_def
    by metis
qed

text \<open>The class structure is a typed evaluation. A substitution of a type commutes with the
  evaluation: the instances of the variables of the type are not viewable, so their classes
  determine them. The value of a welltyped expression has its type: evaluate with typed
  representatives of the classes.\<close>

sublocale "class": typed_evaluation where
  subst = base_subst and vars = base_vars and is_ground = base_is_ground and
  welltyped = base_welltyped and eval = class_eval and is_valid_value = class_is_valid_value and
  has_type = class_has_type
proof unfold_locales

  have base_exists_nonground_if: term.base.exists_nonground if term.exists_nonground
    using that
    unfolding term.base_exists_nonground_iff_exists_nonground .

  show "class_has_type \<alpha> A (\<tau> \<cdot>\<tau> \<sigma>) \<longleftrightarrow> class_has_type (\<lambda>y. class_eval (y \<cdot>v \<sigma>) \<alpha>) A \<tau>"
    if
      x: "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>" and
      \<alpha>: "\<And>y. y \<in> type_vars (\<tau> \<cdot>\<tau> \<sigma>) \<Longrightarrow> class_is_valid_value y (\<alpha> y)"
    for \<V> x \<tau> \<sigma> \<alpha> A
  proof (cases term.exists_nonground)
    case False

    then have "\<not> term.base.type.exists_nonground"
      unfolding
        base.type.base_exists_nonground_iff_exists_nonground[symmetric]
        term.base_exists_nonground_iff_exists_nonground[symmetric] .

    then have is_ground: "type_is_ground \<tau>'" for \<tau>'
      by blast

    then show ?thesis
      unfolding class_has_type_def
      using base.type.is_ground_iff term.base.type.all_subst_ident_if_ground
      by auto
  next
    case exists_nonground: True

    note base_exists_nonground = base_exists_nonground_if[OF exists_nonground]

    have y_not_viewable: "\<not> is_viewable (y \<cdot>v id_subst)" if "y \<in> type_vars \<tau>" for y
      using term.not_depends_on_view_var x that
      unfolding term.base.depends_on_def
      by blast

    have "type_vars \<tau> \<subseteq> term.base.dependency_closure \<V> {x}"
      using x term.base.dependency_closure_closed term.base.subset_dependency_closure
      unfolding term.base.depends_on_def
      by blast

    then have "finite (type_vars (\<tau> \<cdot>\<tau> \<sigma>))"
      using base.finite_dependency_closure[of "{x}" \<V>] base.finite_vars rev_finite_subset
      unfolding base.type.vars_subst
      by fastforce

    then obtain \<gamma> where \<gamma>: "\<And>y. y \<in> type_vars (\<tau> \<cdot>\<tau> \<sigma>) \<Longrightarrow> y \<cdot>v \<gamma> \<in> \<alpha> y"
      using obtain_representatives[OF exists_nonground _ \<alpha>]
      by blast

    have vars_y: "base_vars (y \<cdot>v \<sigma>) \<subseteq> type_vars (\<tau> \<cdot>\<tau> \<sigma>)" if "y \<in> type_vars \<tau>" for y
      using that
      unfolding base.type.vars_subst
      by blast

    show ?thesis
    proof
      assume "class_has_type \<alpha> A (\<tau> \<cdot>\<tau> \<sigma>)"

      then obtain u \<gamma>' \<V>' where
        u: "u \<in> A" and
        \<gamma>': "\<And>y. y \<in> type_vars (\<tau> \<cdot>\<tau> \<sigma>) \<Longrightarrow> y \<cdot>v \<gamma>' \<in> \<alpha> y" and
        u_welltyped: "base_welltyped \<V>' u (\<tau> \<cdot>\<tau> \<sigma> \<cdot>\<tau> \<gamma>')"
        unfolding class_has_type_def
        by blast

      have "y \<cdot>v \<sigma> \<odot> \<gamma>' \<in> class_eval (y \<cdot>v \<sigma>) \<alpha>" if "y \<in> type_vars \<tau>" for y
        using in_class_eval[OF exists_nonground, of "y \<cdot>v \<sigma>" \<alpha> \<gamma>'] \<alpha> \<gamma>' vars_y[OF that]
        unfolding term.base.comp_subst_iff[OF base_exists_nonground]
        by blast

      then show "class_has_type (\<lambda>y. class_eval (y \<cdot>v \<sigma>) \<alpha>) A \<tau>"
        using u u_welltyped
        unfolding class_has_type_def term.base.type.subst_comp_subst[symmetric]
        by blast
    next
      assume "class_has_type (\<lambda>y. class_eval (y \<cdot>v \<sigma>) \<alpha>) A \<tau>"

      then obtain u \<gamma>' \<V>' where
        u: "u \<in> A" and
        \<gamma>': "\<And>y. y \<in> type_vars \<tau> \<Longrightarrow> y \<cdot>v \<gamma>' \<in> class_eval (y \<cdot>v \<sigma>) \<alpha>" and
        u_welltyped: "base_welltyped \<V>' u (\<tau> \<cdot>\<tau> \<gamma>')"
        unfolding class_has_type_def
        by blast

      have "y \<cdot>v \<gamma>' = y \<cdot>v \<sigma> \<odot> \<gamma>" if "y \<in> type_vars \<tau>" for y
      proof (rule eq_if_in_class_of_not_viewable)

        show "y \<cdot>v \<gamma>' \<in> class_of (y \<cdot>v \<sigma> \<odot> \<gamma>)"
          using
            \<gamma>'[OF that] class_eval_eq[OF exists_nonground, of "y \<cdot>v \<sigma>" \<alpha> \<gamma>] \<alpha> \<gamma>
            vars_y[OF that]
          unfolding term.base.comp_subst_iff[OF base_exists_nonground]
          by blast

        show "\<not> is_viewable (y \<cdot>v \<sigma> \<odot> \<gamma>)"
          using
            term.is_viewable_var_if_is_viewable_apply_subst[OF exists_nonground]
            y_not_viewable[OF that]
          by blast
      qed

      then have "\<tau> \<cdot>\<tau> \<gamma>' = \<tau> \<cdot>\<tau> \<sigma> \<cdot>\<tau> \<gamma>"
        unfolding term.base.type.subst_comp_subst[symmetric]
        by (rule base.type.subst_eq)

      then show "class_has_type \<alpha> A (\<tau> \<cdot>\<tau> \<sigma>)"
        using u u_welltyped \<gamma>
        unfolding class_has_type_def
        by auto
    qed
  qed

  show "class_has_type \<alpha> (class_eval b \<alpha>) \<tau>"
    if
      b: "base_welltyped \<V> b \<tau>" and
      \<alpha>: "class.typed_valuation_on (term.base.dependency_closure \<V> (base_vars b)) \<V> \<alpha>"
    for \<V> b \<tau> \<alpha>
  proof (cases term.exists_nonground)
    case False

    then have "\<not> term.base.exists_nonground"
      unfolding term.base_exists_nonground_iff_exists_nonground .

    then have b_is_ground: "base_is_ground b"
      by blast

    then have "type_vars \<tau> = {}"
      using base.type_vars_ground b
      by blast

    then show ?thesis
      using b b_is_ground
      unfolding class_eval_if_not_exists_nonground[OF False] class_has_type_def
      by (auto simp: in_class_of_iff base.type.is_ground_iff
          term.base.type.all_subst_ident_if_ground)
  next
    case exists_nonground: True

    note base_exists_nonground = base_exists_nonground_if[OF exists_nonground]

    define C where "C = term.base.dependency_closure \<V> (base_vars b)"

    obtain \<gamma> where
      \<gamma>: "\<And>x. x \<in> C \<Longrightarrow> x \<cdot>v \<gamma> \<in> \<alpha> x" and
      type_preserving: "term.base.type_preserving_within C \<V> \<gamma>"
      using obtain_typed_representatives[OF exists_nonground base.finite_vars \<alpha>]
      unfolding C_def
      by blast

    have env: "term.base.welltyped_env_on (base_vars b) \<V>"
      using base.welltyped_env_on_if_welltyped[OF b] .

    have \<alpha>_valid: "class_is_valid_value x (\<alpha> x)" if "x \<in> C" for x
      using \<alpha> that
      unfolding C_def class.typed_valuation_on_def
      by blast

    have b_\<gamma>_welltyped: "base_welltyped \<V> (b \<cdot>b \<gamma>) (\<tau> \<cdot>\<tau> \<gamma>)"
      using env type_preserving b
      unfolding C_def
      by blast

    have vars_b: "base_vars b \<subseteq> C"
      unfolding C_def
      by (rule term.base.subset_dependency_closure)

    have "b \<cdot>b \<gamma> \<in> class_eval b \<alpha>"
      using in_class_eval[OF exists_nonground, of b \<alpha> \<gamma>] vars_b \<alpha>_valid \<gamma>
      by blast

    moreover have "y \<cdot>v \<gamma> \<in> \<alpha> y" if "y \<in> type_vars \<tau>" for y
      using base.type_vars_subset_dependency_closure[OF base_exists_nonground b] that \<gamma>
      unfolding C_def
      by blast

    ultimately show ?thesis
      using b_\<gamma>_welltyped
      unfolding class_has_type_def
      by blast
  qed
qed


subsection \<open>Ground terms\<close>

text \<open>The value of a ground expression is its class.\<close>

lemma class_eval_ground:
  assumes "base_is_ground b"
  shows "class_eval b \<alpha> = class_of b"
  using assms term.base.subst_ident_if_ground
  unfolding class_eval_def
  by simp

text \<open>Two ground terms have the same class exactly if they are equal or related.\<close>

lemma class_of_from_ground_eq_iff:
  "class_of (from_view (from_ground t)) = class_of (from_view (from_ground t')) \<longleftrightarrow>
    t = t' \<or> (t, t') \<in> I"
proof -

  have ground: "base_is_ground (from_view (from_ground s))" for s
    using term.base.is_ground_from_view[OF term.from_is_viewable] .

  show ?thesis
    using
      ground class_of_eq_if_in in_class_of_iff term.to_from term.base.view.to_from
      term.base.view.from_is_viewable
    by metis
qed

lemma class_eval_from_ground:
  "class_eval (from_view (from_ground t)) \<alpha> = class_of (from_view (from_ground t))"
  using class_eval_ground term.base.is_ground_from_view[OF term.from_is_viewable]
  by blast

text \<open>The classes give the values of the ground terms, with the kernel of
  \<^locale>\<open>evaluation_kernel\<close>.\<close>

sublocale "class": evaluation_kernel where
  eval = class_eval and is_valid_value = class_is_valid_value
  by unfold_locales

text \<open>The kernel is compatible with contexts, as the relation is.\<close>

sublocale "class": kernel_congruence where
  eval = class_eval and is_valid_value = class_is_valid_value
proof unfold_locales

  show "compatible_with_context class.kernel"
    unfolding class.kernel_def class.term_value_def compatible_with_context_def
    using
      class_eval_from_ground class_of_from_ground_eq_iff compatible_with_ground_context
      compatible_with_contextD
    by auto
qed

text \<open>For a reflexive relation, the kernel of the class structure is the relation.\<close>

lemma class_kernel:
  assumes "refl I"
  shows "class.kernel = I"
  using assms class_of_from_ground_eq_iff class_eval_from_ground
  unfolding class.kernel_def class.term_value_def refl_on_def
  by auto


subsection \<open>Non-empty types\<close>

text \<open>The type of a variable has a value in the class structure that is valid for the variable, by
  \<^text>\<open>types_witnessed\<close>.\<close>

lemma class_structure_inhabited:
  assumes
    exists_nonground: term.exists_nonground and
    x: "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>" and
    \<alpha>: "class.typed_valuation_on (term.base.dependency_closure \<V> (type_vars \<tau>)) \<V> \<alpha>"
  shows "\<exists>a. class_is_valid_value x a \<and> class_has_type \<alpha> a \<tau>"
proof -

  have base_exists_nonground: term.base.exists_nonground
    using exists_nonground term.base_exists_nonground_iff_exists_nonground
    by blast

  have finite: "finite (type_vars \<tau>)"
    using
      base.type_vars_subset_dependency_closure[OF base_exists_nonground x]
      base.finite_dependency_closure base.finite_vars finite_subset
    by fast

  obtain \<gamma> where
    \<gamma>: "\<And>y. y \<in> term.base.dependency_closure \<V> (type_vars \<tau>) \<Longrightarrow> y \<cdot>v \<gamma> \<in> \<alpha> y" and
    type_preserving:
      "term.base.type_preserving_within (term.base.dependency_closure \<V> (type_vars \<tau>)) \<V> \<gamma>"
    using obtain_typed_representatives[OF exists_nonground finite \<alpha>]
    by blast

  have ground_representative: "base_is_ground (y \<cdot>v \<gamma>)" if y: "y \<in> type_vars \<tau>" for y
  proof -

    have y_closure: "y \<in> term.base.dependency_closure \<V> (type_vars \<tau>)"
      using y term.base.subset_dependency_closure
      by blast

    then have "class_is_valid_value y (\<alpha> y)"
      using \<alpha>
      unfolding class.typed_valuation_on_def
      by blast

    then show ?thesis
      using valid_class_member(1)[OF exists_nonground] \<gamma>[OF y_closure]
      by blast
  qed

  then have "type_is_ground (\<tau> \<cdot>\<tau> \<gamma>)"
    using base.type.vars_grounded_iff_is_grounding
    by blast

  then obtain e where
    e: "base_is_ground e" "base_welltyped \<V> e (\<tau> \<cdot>\<tau> \<gamma>)" "is_valid_update x e"
    using base.types_witnessed[OF base_exists_nonground x type_preserving]
    by blast

  have "class_has_type \<alpha> (class_of e) \<tau>"
    using e \<gamma> term.base.subset_dependency_closure in_class_of_iff
    unfolding class_has_type_def
    by blast

  moreover have "class_is_valid_value x (class_of e)"
    using e
    by (auto simp: class_is_valid_value_def)

  ultimately show ?thesis
    by blast
qed

text \<open>So the class structure has non-empty types.\<close>

lemma class_nonempty_types:
  assumes term.exists_nonground
  shows class.nonempty_types
  using class_structure_inhabited[OF assms]
  by (fast intro: class.nonempty_typesI)

end

end
