theory Sorted_Free_Term_Typed_Unification
  imports
    Sorted_Free_Term_Type_System
    Sorted_Free_Term_Unification
begin


section \<open>Typed unification for free terms\<close>

text \<open>The typed IMGU of two welltyped expressions is the IMGU that the untyped algorithm computes
  for their equation, preceded by the equations of their types, of the types of their types and so
  on, up to the first types that are ground.

  Two more assumptions about the signature are needed: the declared result types are welltyped,
  and there are no infinite towers of types that are not ground.\<close>

locale sorted_free_term_typed_unification =
  sorted_free_term_type_system +
  sorted_free_term_unification +
  assumes
    declares_welltyped:
      "\<And>\<V> n \<tau>s b. list_all2 (welltyped \<V>) (node_args n) \<tau>s \<Longrightarrow> declares n \<tau>s (Inr b) \<Longrightarrow>
        is_welltyped \<V> b" and
    finite_type_towers: "\<And>\<V>. wfp (\<lambda>\<tau> t. \<V> \<turnstile> t : Inr \<tau> \<and> \<not> is_ground \<tau>)"
begin

interpretation sorted_free_term_equations
  by unfold_locales

no_named_notation subst: subst
named_notation equation_subst: equation.subst
named_notation equations_subst: equations.subst


subsection \<open>Argument types\<close>

lemma declares_arg_vars:
  assumes "declares n \<tau>s \<tau>" "i < length \<tau>s"
  shows "type.vars (\<tau>s ! i) \<subseteq> \<Union> (all_vars ` set (take i (node_args n)))"
proof -

  obtain xs As B \<sigma> where
    decl: "(xs, As, B) \<in> sig (node_shape n)" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As"
    using assms(1)
    unfolding declares_def
    by blast

  have i: "i < length As"
    using assms(2)
    unfolding \<tau>s
    by simp

  have "y \<cdot>v \<sigma> \<in> set (take i (node_args n))" if "Some y \<in> set (take i xs)" for y
    using list_all2_takeI[OF \<sigma>] that
    by (rule instance_in_args)

  then show ?thesis
    unfolding \<tau>s nth_map[OF i]
    using sig_arg_vars[OF decl i]
    by (cases "As ! i") (auto simp: all_vars.vars_subst)
qed

lemma declares_arg_type:
  assumes
    "declares n \<tau>s \<tau>" "declares m \<tau>s' \<tau>'" "node_shape n = node_shape m"
    "i < length \<tau>s"
    "map (\<lambda>t. t \<cdot>t \<upsilon>\<^sub>1) (take i (node_args n)) = map (\<lambda>t. t \<cdot>t \<upsilon>\<^sub>1) (take i (node_args m))"
    "map (\<lambda>t. t \<cdot>t \<upsilon>) (node_args n) = map (\<lambda>t. t \<cdot>t \<upsilon>) (node_args m)"
    "map (\<lambda>\<tau>\<^sub>1. \<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>) \<tau>s = map (\<lambda>\<tau>\<^sub>1. \<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>) \<tau>s'"
  shows "\<tau>s ! i \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>s' ! i \<cdot>\<tau> \<upsilon>\<^sub>1"
proof -

  obtain xs As B \<sigma> where
    decl: "(xs, As, B) \<in> sig (node_shape n)" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As"
    using assms(1)
    unfolding declares_def
    by blast

  obtain xs' As' B' \<sigma>' where
    decl': "(xs', As', B') \<in> sig (node_shape n)" and
    \<sigma>': "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' = t) x) xs' (node_args m)" and
    \<tau>s': "\<tau>s' = map (\<lambda>A. A \<cdot>\<tau> \<sigma>') As'"
    using assms(2)
    unfolding declares_def assms(3)
    by blast

  have i: "i < length As"
    using assms(4)
    unfolding \<tau>s
    by simp

  show ?thesis
  proof (cases "(xs', As', B') = (xs, As, B)")
    case True

    then have \<sigma>'_xs: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' = t) x) xs (node_args m)"
      using \<sigma>'
      by simp

    have
      "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> \<cdot>t \<upsilon>\<^sub>1 = t) x) (take i xs)
        (map (\<lambda>t. t \<cdot>t \<upsilon>\<^sub>1) (take i (node_args n)))"
      using list_all2_takeI[OF \<sigma>]
      unfolding list.rel_map
      by (rule list.rel_mono_strong) (auto simp: option.pred_set)

    moreover have
      "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' \<cdot>t \<upsilon>\<^sub>1 = t) x) (take i xs)
        (map (\<lambda>t. t \<cdot>t \<upsilon>\<^sub>1) (take i (node_args n)))"
      using list_all2_takeI[OF \<sigma>'_xs]
      unfolding assms(5) list.rel_map
      by (rule list.rel_mono_strong) (auto simp: option.pred_set)

    ultimately have "\<forall>y \<in> \<Union> (set_option ` set (take i xs)). y \<cdot>v \<sigma> \<cdot>t \<upsilon>\<^sub>1 = y \<cdot>v \<sigma>' \<cdot>t \<upsilon>\<^sub>1"
      by (rule instantiation_agree)

    then have "y \<cdot>v \<sigma> \<odot> \<upsilon>\<^sub>1 = y \<cdot>v \<sigma>' \<odot> \<upsilon>\<^sub>1" if "y \<in> type.vars (As ! i)" for y
      using that sig_arg_vars[OF decl i] vars_exist_if_in_type_vars[OF that]
      by auto

    then have "As ! i \<cdot>\<tau> \<sigma> \<odot> \<upsilon>\<^sub>1 = As ! i \<cdot>\<tau> \<sigma>' \<odot> \<upsilon>\<^sub>1"
      by (rule type.subst_eq)

    then show ?thesis
      unfolding \<tau>s \<tau>s'
      using i True
      by simp
  next
    case False

    have ground: "list_all type.is_ground As \<and> list_all type.is_ground As'"
    proof (cases vars_exist)
      case True

      have args:
        "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> \<odot> \<upsilon> = t) x) xs
          (map (\<lambda>t. t \<cdot>t \<upsilon>) (node_args n))"
        using \<sigma>
        unfolding list.rel_map apply_subst.comp_subst_iff[OF True]
        by (rule list.rel_mono_strong) (auto simp: option.pred_set)

      have args': "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' \<odot> \<upsilon> = t) x) xs'
        (map (\<lambda>t. t \<cdot>t \<upsilon>) (node_args n))"
        using \<sigma>'
        unfolding assms(6) list.rel_map apply_subst.comp_subst_iff[OF True]
        by (rule list.rel_mono_strong) (auto simp: option.pred_set)

      have types: "map (\<lambda>A. A \<cdot>\<tau> \<sigma> \<odot> \<upsilon>) As = map (\<lambda>A. A \<cdot>\<tau> \<sigma>' \<odot> \<upsilon>) As'"
        using assms(7)
        unfolding \<tau>s \<tau>s'
        by (simp add: comp_def)

      show ?thesis
        using
          sig_overlapping_ground[OF decl decl' not_sym[OF False] args args' types]
          sig_overlapping_ground[OF decl' decl False args' args types[symmetric]]
        by blast
    next
      case False

      have "type.is_ground A" for A
      proof (cases A)
        case (Inl c)

        then show ?thesis
          by simp
      next
        case (Inr \<tau>\<^sub>1)

        have "is_ground \<tau>\<^sub>1"
          using False exists_nonground_iff_vars_exist
          by blast

        then show ?thesis
          unfolding Inr
          by simp
      qed

      then show ?thesis
        by (simp add: list_all_iff)
    qed

    then have "As = As'"
      using assms(7)
      unfolding \<tau>s \<tau>s'
      by (simp add: map_type_subst_if_ground)

    then show ?thesis
      unfolding \<tau>s \<tau>s'
      using ground
      by (simp add: map_type_subst_if_ground)
  qed
qed

lemma welltyped_depends_on:
  assumes "\<V> \<turnstile> t : \<tau>" "y \<in> all_vars t" "depends_on \<V> y z"
  shows "z \<in> all_vars t \<union> type.vars \<tau>"
  using assms(1, 2)
proof (induction rule: welltyped.induct)
  case (return x \<tau>)

  have "y = x"
    using return.hyps(1) return.prems
    by (simp add: all_vars_return)

  then obtain \<tau>' where x: "\<V> \<turnstile> return x : \<tau>'" and z: "z \<in> type.vars \<tau>'"
    using assms(3)
    unfolding depends_on_iff
    by blast

  have "\<tau>' = \<tau>"
    using x return.hyps(2)
    unfolding welltyped_return_iff[OF return.hyps(1)]
    by simp

  with z show ?case
    by simp
next
  case (Node n \<tau>s \<tau>)

  obtain c where c: "c \<in> node_to_set n" and y: "y \<in> all_vars c"
    using Node.prems
    unfolding all_vars_Node
    by blast

  obtain i where i: "i < length (node_args n)" and c_i: "node_args n ! i = c"
    using c
    unfolding to_set_node_args in_set_conv_nth
    by blast

  have "z \<in> all_vars c \<union> type.vars (\<tau>s ! i)"
    using Node(1) i c_i y
    unfolding list_all2_conv_all_nth
    by auto

  moreover have "type.vars (\<tau>s ! i) \<subseteq> \<Union> (all_vars ` set (take i (node_args n)))"
    using declares_arg_vars[OF Node(2)] i list_all2_lengthD[OF Node(1)]
    by simp

  moreover have "set (take i (node_args n)) \<subseteq> node_to_set n"
    unfolding to_set_node_args
    by (rule set_take_subset)

  ultimately show ?case
    using c
    unfolding all_vars_Node
    by blast
qed

lemma dependency_closure_Node:
  assumes "\<V> \<turnstile> Node n : \<tau>"
  shows "dependency_closure \<V> (all_vars (Node n)) = all_vars (Node n)"
proof (rule subset_antisym)

  obtain \<tau>s where "declares n \<tau>s \<tau>"
    using assms
    unfolding welltyped_Node_iff
    by blast

  then have \<tau>: "type.vars \<tau> \<subseteq> all_vars (Node n)"
    by (rule declares_vars)

  show "dependency_closure \<V> (all_vars (Node n)) \<subseteq> all_vars (Node n)"
  proof (rule dependency_closure_least)
    fix x y
    assume "x \<in> all_vars (Node n)" "depends_on \<V> x y"

    then show "y \<in> all_vars (Node n)"
      using welltyped_depends_on[OF assms] \<tau>
      by blast
  qed simp
next

  show "all_vars (Node n) \<subseteq> dependency_closure \<V> (all_vars (Node n))"
    by (rule subset_dependency_closure)
qed


subsection \<open>Types of welltyped expressions\<close>

lemma welltyped_type:
  assumes "\<V> \<turnstile> t : Inr \<tau>"
  shows "is_welltyped \<V> \<tau>"
  using assms
  by (cases rule: welltyped.cases) (auto intro: declares_welltyped)

text \<open>A type-preserving unifier unifies the types.\<close>

lemma type_subst_eq_if_type_preserving_unifier:
  assumes
    "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t' : \<tau>'" "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    "type_preserving_on (all_vars t \<union> all_vars t') \<V> \<V>' \<upsilon>"
  shows "\<tau> \<cdot>\<tau> \<upsilon> = \<tau>' \<cdot>\<tau> \<upsilon>"
proof -

  have "type_preserving_on (all_vars t) \<V> \<V>' \<upsilon>" and "type_preserving_on (all_vars t') \<V> \<V>' \<upsilon>"
    using assms(4)
    by blast+

  then have "\<V>' \<turnstile> t \<cdot>t \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon>" and "\<V>' \<turnstile> t' \<cdot>t \<upsilon> : \<tau>' \<cdot>\<tau> \<upsilon>"
    using assms(1, 2) welltyped_subst_if_type_preserving
    by blast+

  then show ?thesis
    unfolding assms(3)
    by (rule right_uniqueD)
qed

lemma map_type_subst_eq_if_type_preserving_unifier:
  assumes
    ts: "list_all2 (welltyped \<V>) ts \<tau>s" and ts': "list_all2 (welltyped \<V>) ts' \<tau>s'" and
    \<upsilon>: "map (\<lambda>t. t \<cdot>t \<upsilon>) ts = map (\<lambda>t. t \<cdot>t \<upsilon>) ts'" and
    \<upsilon>_type: "type_preserving_on (\<Union> (all_vars ` set ts) \<union> \<Union> (all_vars ` set ts')) \<V> \<V>' \<upsilon>"
  shows "map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s = map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s'"
proof (rule nth_equalityI)

  have length: "length \<tau>s = length ts" "length \<tau>s' = length ts'" "length ts = length ts'"
    using list_all2_lengthD[OF ts] list_all2_lengthD[OF ts'] map_eq_imp_length_eq[OF \<upsilon>]
    by simp_all

  then show "length (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s) = length (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s')"
    by simp

  fix i
  assume "i < length (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s)"

  then have i: "i < length ts" and i': "i < length ts'"
    using length
    by simp_all

  have "\<V> \<turnstile> ts ! i : \<tau>s ! i"
    using ts i
    by (rule list_all2_nthD)

  moreover have "\<V> \<turnstile> ts' ! i : \<tau>s' ! i"
    using ts' i'
    by (rule list_all2_nthD)

  moreover have "ts ! i \<cdot>t \<upsilon> = ts' ! i \<cdot>t \<upsilon>"
    using \<upsilon> i i'
    by (metis nth_map)

  moreover have "type_preserving_on (all_vars (ts ! i) \<union> all_vars (ts' ! i)) \<V> \<V>' \<upsilon>"
    using \<upsilon>_type nth_mem[OF i] nth_mem[OF i']
    by blast

  ultimately have "\<tau>s ! i \<cdot>\<tau> \<upsilon> = \<tau>s' ! i \<cdot>\<tau> \<upsilon>"
    by (rule type_subst_eq_if_type_preserving_unifier)

  then show "map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s ! i = map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<upsilon>) \<tau>s' ! i"
    using i i' length
    by simp
qed

lemma welltyped_node_args:
  assumes "is_welltyped \<V> (Node n)" "t \<in> set (node_args n)"
  shows "is_welltyped \<V> t"
  using assms
  unfolding welltyped_Node_iff list_all2_conv_all_nth in_set_conv_nth
  by auto


subsection \<open>Type-preserving variable type environments\<close>

lemma type_subst_env_comp: "\<V> \<cdot>\<V> \<sigma> \<cdot>\<V> \<sigma>' = \<V> \<cdot>\<V> \<sigma> \<odot> \<sigma>'"
proof (rule ext)
  fix x

  show "(\<V> \<cdot>\<V> \<sigma> \<cdot>\<V> \<sigma>') x = (\<V> \<cdot>\<V> \<sigma> \<odot> \<sigma>') x"
    by (cases "\<V> x") simp_all
qed

lemma type_preserving_on_comp:
  assumes
    vars_exist: vars_exist and
    \<sigma>: "type_preserving_on X \<V> \<V>' \<sigma>" and
    \<sigma>': "type_preserving \<V>' \<V>'' \<sigma>'"
  shows "type_preserving_on X \<V> \<V>'' (\<sigma> \<odot> \<sigma>')"
proof (intro ballI allI impI)
  fix x \<tau>
  assume "x \<in> X" "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"

  then have "\<V>' \<turnstile> x \<cdot>v \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    using \<sigma>
    by blast

  moreover have "type_preserving_on (all_vars (x \<cdot>v \<sigma>)) \<V>' \<V>'' \<sigma>'"
    using \<sigma>'
    by blast

  ultimately have "\<V>'' \<turnstile> x \<cdot>v \<sigma> \<cdot>t \<sigma>' : \<tau> \<cdot>\<tau> \<sigma> \<cdot>\<tau> \<sigma>'"
    by (rule welltyped_subst_if_type_preserving)

  then show "\<V>'' \<turnstile> x \<cdot>v \<sigma> \<odot> \<sigma>' : \<tau> \<cdot>\<tau> \<sigma> \<odot> \<sigma>'"
    unfolding apply_subst.comp_subst_iff[OF vars_exist] type.subst_comp_subst .
qed

lemma type_preserving_subst_of:
  assumes
    "\<V> \<turnstile> return x : \<tau>" "\<V> \<turnstile> t : \<tau>" "x \<notin> all_vars t"
    "term_sort t = var_sort x" and vars_exist: vars_exist
  shows "type_preserving \<V> (\<V> \<cdot>\<V> subst_of x t) (subst_of x t)"
proof -

  have sort: "var_sort x = term_sort t"
    using assms(4)
    by simp

  have fixed: "\<tau>' \<cdot>\<tau> subst_of x t = \<tau>'" if "x \<notin> type.vars \<tau>'" for \<tau>'
    using that sort
    by (cases \<tau>') (auto intro: subst_subst_of_absorb)

  have x_\<tau>: "x \<notin> dependency_closure \<V> (type.vars \<tau>)"
    using acyclic_dependencies[of \<V> x] depends_on_return_iff[OF assms(1)]
    unfolding dependency_closure_def
    by (blast intro: rtranclp_into_tranclp2)

  have "dependency_closure \<V> (all_vars t) \<subseteq> all_vars t \<union> dependency_closure \<V> (type.vars \<tau>)"
  proof (rule dependency_closure_least)
    fix y z
    assume "y \<in> all_vars t \<union> dependency_closure \<V> (type.vars \<tau>)" "depends_on \<V> y z"

    then show "z \<in> all_vars t \<union> dependency_closure \<V> (type.vars \<tau>)"
      using welltyped_depends_on[OF assms(2)] subset_dependency_closure dependency_closure_closed
      by blast
  qed simp

  then have x_D: "x \<notin> dependency_closure \<V> (all_vars t)"
    using assms(3) x_\<tau>
    by blast

  have "\<V> z \<cdot>\<tau>? subst_of x t = \<V> z" if z: "z \<in> dependency_closure \<V> (all_vars t)" for z
  proof (cases "\<V> z")
    case (Some \<tau>_z)

    from z have "is_welltyped \<V> (z \<cdot>v id_subst)"
      by (induction rule: dependency_closure_induct)
        (auto intro: welltyped_vars[OF assms(2)] welltyped_dependency)

    then have z_\<tau>: "\<V> \<turnstile> return z : \<tau>_z"
      using Some
      unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
      by auto

    then have "x \<notin> type.vars \<tau>_z"
      using z x_D dependency_closure_closed depends_on_return_iff[OF z_\<tau>]
      by blast

    then show ?thesis
      using Some fixed
      by simp
  qed simp

  then have "\<V> |` dependency_closure \<V> (all_vars t) \<subseteq>\<^sub>m \<V> \<cdot>\<V> subst_of x t"
    by (auto simp: map_le_def)

  then have t': "\<V> \<cdot>\<V> subst_of x t \<turnstile> t : \<tau>"
    using welltyped_strengthening[OF assms(2)]
    by (rule welltyped_weakening)

  have "x \<notin> type.vars \<tau>"
    using x_\<tau> subset_dependency_closure
    by blast

  then have \<tau>: "\<tau> \<cdot>\<tau> subst_of x t = \<tau>"
    by (rule fixed)

  have "\<V> \<cdot>\<V> subst_of x t \<turnstile> y \<cdot>v subst_of x t : \<tau>' \<cdot>\<tau> subst_of x t"
    if y: "\<V> \<turnstile> return y : \<tau>'" for y \<tau>'
  proof -

    have "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> y"
      using accp_dependencies[OF y] vars_exist
      by (simp add: all_vars_return)

    then show ?thesis
      using y
    proof (induction arbitrary: \<tau>' rule: Wellfounded.accp.induct)
      case (accI y \<tau>')

      show ?case
      proof (cases "y = x")
        case True

        then have "\<tau>' = \<tau>"
          using accI.prems assms(1) right_uniqueD
          by blast

        then show ?thesis
          using True t' \<tau> vars_exist sort
          by (simp del: type_subst_env_apply)
      next
        case False

        have "(\<V> \<cdot>\<V> subst_of x t) y = Some (\<tau>' \<cdot>\<tau> subst_of x t)"
          using accI.prems
          unfolding welltyped_return_iff[OF vars_exist]
          by simp

        moreover have "\<exists>\<kappa>. \<V> \<cdot>\<V> subst_of x t \<turnstile> \<tau>\<^sub>1' : \<kappa> \<and> is_kind \<kappa>"
          if \<tau>'_\<sigma>: "\<tau>' \<cdot>\<tau> subst_of x t = Inr \<tau>\<^sub>1'" for \<tau>\<^sub>1'
        proof -

          obtain \<tau>\<^sub>1 where \<tau>': "\<tau>' = Inr \<tau>\<^sub>1" and \<tau>\<^sub>1': "\<tau>\<^sub>1' = \<tau>\<^sub>1 \<cdot>t subst_of x t"
            using \<tau>'_\<sigma>
            by (cases \<tau>') auto

          obtain \<kappa> where \<tau>\<^sub>1: "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>" and \<kappa>: "is_kind \<kappa>"
            using accI.prems
            unfolding \<tau>' welltyped_return_iff[OF vars_exist]
            by blast

          have "type_preserving_on (all_vars \<tau>\<^sub>1) \<V> (\<V> \<cdot>\<V> subst_of x t) (subst_of x t)"
            using accI.IH depends_on_return_iff[OF accI.prems] \<tau>' vars_exist apply_subst_id_subst
            by (auto simp del: type_subst_env_apply)

          then have "\<V> \<cdot>\<V> subst_of x t \<turnstile> \<tau>\<^sub>1' : \<kappa> \<cdot>\<tau> subst_of x t"
            unfolding \<tau>\<^sub>1'
            by (rule welltyped_subst_if_type_preserving[OF \<tau>\<^sub>1])

          with \<kappa> show ?thesis
            unfolding type_subst_if_is_kind[OF \<kappa>]
            by blast
        qed

        ultimately show ?thesis
          using False accI.prems sort vars_exist apply_subst_id_subst
          by (simp add: welltyped_return_iff[OF vars_exist] del: type_subst_env_apply)
      qed
    qed
  qed

  then show ?thesis
    using vars_exist apply_subst_id_subst
    by simp
qed


subsection \<open>The invariant of typed unification\<close>

text \<open>The equations are ordered by their types, if the types of the sides of every equation agree
  as soon as the equations before it are solved.\<close>

definition type_ordered where
  "type_ordered \<V> E \<longleftrightarrow> (\<forall>i < length E. \<forall>\<upsilon> \<tau> \<tau>'. is_unifier_equations \<upsilon> (take i E) \<longrightarrow>
    \<V> \<turnstile> fst (E ! i) : \<tau> \<longrightarrow> \<V> \<turnstile> snd (E ! i) : \<tau>' \<longrightarrow> \<tau> \<cdot>\<tau> \<upsilon> = \<tau>' \<cdot>\<tau> \<upsilon>)"

lemma type_orderedI:
  assumes
    "\<And>i \<upsilon> \<tau> \<tau>'. i < length E \<Longrightarrow> is_unifier_equations \<upsilon> (take i E) \<Longrightarrow>
      \<V> \<turnstile> fst (E ! i) : \<tau> \<Longrightarrow> \<V> \<turnstile> snd (E ! i) : \<tau>' \<Longrightarrow> \<tau> \<cdot>\<tau> \<upsilon> = \<tau>' \<cdot>\<tau> \<upsilon>"
  shows "type_ordered \<V> E"
  using assms
  unfolding type_ordered_def
  by blast

lemma type_orderedD:
  assumes
    "type_ordered \<V> E" "i < length E" "is_unifier_equations \<upsilon> (take i E)"
    "\<V> \<turnstile> fst (E ! i) : \<tau>" "\<V> \<turnstile> snd (E ! i) : \<tau>'"
  shows "\<tau> \<cdot>\<tau> \<upsilon> = \<tau>' \<cdot>\<tau> \<upsilon>"
  using assms
  unfolding type_ordered_def
  by blast

lemma type_ordered_head:
  assumes "type_ordered \<V> ((t, t') # E)" "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t' : \<tau>'"
  shows "\<tau> = \<tau>'"
  using type_orderedD[OF assms(1), of 0 id_subst \<tau> \<tau>'] assms(2, 3)
  by simp

lemma type_ordered_tail:
  assumes
    "type_ordered \<V> ((t, t') # E)" "i < length E"
    "is_unifier_equations \<upsilon> ((t, t') # take i E)"
    "\<V> \<turnstile> fst (E ! i) : \<tau>" "\<V> \<turnstile> snd (E ! i) : \<tau>'"
  shows "\<tau> \<cdot>\<tau> \<upsilon> = \<tau>' \<cdot>\<tau> \<upsilon>"
  using type_orderedD[OF assms(1), of "Suc i" \<upsilon> \<tau> \<tau>'] assms(2-)
  by simp

lemma type_ordered_single:
  assumes "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t' : \<tau>"
  shows "type_ordered \<V> [(t, t')]"
proof (rule type_orderedI)
  fix i \<upsilon> \<tau>\<^sub>1 \<tau>\<^sub>1'
  assume
    "i < length [(t, t')]" "\<V> \<turnstile> fst ([(t, t')] ! i) : \<tau>\<^sub>1"
    "\<V> \<turnstile> snd ([(t, t')] ! i) : \<tau>\<^sub>1'"

  then have "\<V> \<turnstile> t : \<tau>\<^sub>1" and "\<V> \<turnstile> t' : \<tau>\<^sub>1'"
    by simp_all

  then show "\<tau>\<^sub>1 \<cdot>\<tau> \<upsilon> = \<tau>\<^sub>1' \<cdot>\<tau> \<upsilon>"
    using assms right_uniqueD
    by metis
qed

text \<open>While the algorithm runs, the sides of the remaining equations are welltyped in the moved
  environment, the equations are ordered by their types, and a given type-preserving unifier stays
  a type-preserving unifier of them.\<close>

abbreviation welltyped_equations where
  "welltyped_equations \<V> E \<equiv> \<forall>(t, t') \<in> set E. is_welltyped \<V> t \<and> is_welltyped \<V> t'"

abbreviation typed_equations where
  "typed_equations \<V> \<upsilon> \<V>' E \<equiv>
    welltyped_equations \<V> E \<and> type_ordered \<V> E \<and> is_unifier_equations \<upsilon> E \<and>
    type_preserving_on (dependency_closure \<V> (equations.vars E)) \<V> \<V>' \<upsilon>"

lemma welltyped_equations_dependency_closure:
  assumes "welltyped_equations \<V> E" "y \<in> dependency_closure \<V> (equations.vars E)"
  shows "is_welltyped \<V> (y \<cdot>v id_subst)"
  using assms(2)
proof (induction rule: dependency_closure_induct)
  case (base v)

  obtain p where p: "p \<in> set E" and v_p: "v \<in> \<Union> (all_vars ` set_prod p)"
    using base
    unfolding equations_vars_eq
    by blast

  obtain t t' where p_u: "p = (t, t')"
    by fastforce

  have "is_welltyped \<V> t" and "is_welltyped \<V> t'" and "v \<in> all_vars t \<union> all_vars t'"
    using assms(1) p v_p
    unfolding p_u
    by auto

  then show ?case
    using welltyped_vars
    by blast
next
  case (step y z)

  from step.hyps(2) show ?case
    by (rule welltyped_dependency)
qed

lemma typed_equations_delete:
  assumes "typed_equations \<V> \<upsilon> \<V>' ((t, t) # E)"
  shows "typed_equations \<V> \<upsilon> \<V>' E"
proof -

  have ordered: "type_ordered \<V> ((t, t) # E)"
    using assms
    by blast

  have
    "dependency_closure \<V> (equations.vars E) \<subseteq>
      dependency_closure \<V> (equations.vars ((t, t) # E))"
    by (rule dependency_closure_mono) auto

  then have "type_preserving_on (dependency_closure \<V> (equations.vars E)) \<V> \<V>' \<upsilon>"
    using assms
    by blast

  moreover have "type_ordered \<V> E"
  proof (rule type_orderedI)
    fix i \<upsilon>\<^sub>1 \<tau> \<tau>'
    assume
      i: "i < length E" and \<upsilon>\<^sub>1: "is_unifier_equations \<upsilon>\<^sub>1 (take i E)" and
      \<tau>: "\<V> \<turnstile> fst (E ! i) : \<tau>" and \<tau>': "\<V> \<turnstile> snd (E ! i) : \<tau>'"

    have "is_unifier_equations \<upsilon>\<^sub>1 ((t, t) # take i E)"
      using \<upsilon>\<^sub>1
      by simp

    then show "\<tau> \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>' \<cdot>\<tau> \<upsilon>\<^sub>1"
      by (rule type_ordered_tail[OF ordered i _ \<tau> \<tau>'])
  qed

  ultimately show ?thesis
    using assms
    by simp
qed

lemma typed_equations_swap:
  assumes "typed_equations \<V> \<upsilon> \<V>' ((t, t') # E)"
  shows "typed_equations \<V> \<upsilon> \<V>' ((t', t) # E)"
proof -

  have ordered: "type_ordered \<V> ((t, t') # E)"
    using assms
    by blast

  have "type_ordered \<V> ((t', t) # E)"
  proof (rule type_orderedI)
    fix i \<upsilon>\<^sub>1 \<tau> \<tau>'
    assume
      i: "i < length ((t', t) # E)" and \<upsilon>\<^sub>1: "is_unifier_equations \<upsilon>\<^sub>1 (take i ((t', t) # E))" and
      \<tau>: "\<V> \<turnstile> fst (((t', t) # E) ! i) : \<tau>" and \<tau>': "\<V> \<turnstile> snd (((t', t) # E) ! i) : \<tau>'"

    show "\<tau> \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>' \<cdot>\<tau> \<upsilon>\<^sub>1"
    proof (cases i)
      case 0

      have "\<V> \<turnstile> t : \<tau>'" and "\<V> \<turnstile> t' : \<tau>"
        using \<tau> \<tau>'
        unfolding \<open>i = 0\<close>
        by simp_all

      then have "\<tau>' = \<tau>"
        by (rule type_ordered_head[OF ordered])

      then show ?thesis
        by simp
    next
      case (Suc j)

      have
        "j < length E" "is_unifier_equations \<upsilon>\<^sub>1 ((t, t') # take j E)"
        "\<V> \<turnstile> fst (E ! j) : \<tau>" "\<V> \<turnstile> snd (E ! j) : \<tau>'"
        using i \<upsilon>\<^sub>1 \<tau> \<tau>'
        unfolding \<open>i = Suc j\<close>
        by (auto simp: insert_commute)

      then show ?thesis
        by (rule type_ordered_tail[OF ordered])
    qed
  qed

  moreover have "equations.vars ((t', t) # E) = equations.vars ((t, t') # E)"
    by (simp add: Un_ac)

  ultimately show ?thesis
    using assms
    by (auto simp: insert_commute)
qed

lemma typed_equations_elim:
  assumes
    typed: "typed_equations \<V> \<upsilon> \<V>' ((return x, t) # E)" and
    vars_exist: vars_exist and
    x: "x \<notin> all_vars t" and
    sort: "var_sort x = term_sort t"
  shows
    "type_preserving \<V> (\<V> \<cdot>\<V> subst_of x t) (subst_of x t) \<and>
      typed_equations (\<V> \<cdot>\<V> subst_of x t) \<upsilon> \<V>' (E \<cdot>es subst_of x t)"
proof -

  let ?\<sigma> = "subst_of x t"
  let ?\<V> = "\<V> \<cdot>\<V> ?\<sigma>"
  let ?Y = "dependency_closure \<V> (equations.vars ((return x, t) # E))"

  from typed have
    welltyped: "welltyped_equations \<V> ((return x, t) # E)" and
    ordered: "type_ordered \<V> ((return x, t) # E)" and
    \<upsilon>: "is_unifier_equations \<upsilon> ((return x, t) # E)" and
    \<upsilon>_type: "type_preserving_on ?Y \<V> \<V>' \<upsilon>"
    by blast+

  obtain \<tau> \<tau>' where \<tau>_x: "\<V> \<turnstile> return x : \<tau>" and \<tau>'_t: "\<V> \<turnstile> t : \<tau>'"
    using welltyped
    by auto

  have \<tau>_t: "\<V> \<turnstile> t : \<tau>"
    using \<tau>'_t type_ordered_head[OF ordered \<tau>_x \<tau>'_t]
    by simp

  have \<sigma>: "type_preserving \<V> ?\<V> ?\<sigma>"
    using \<tau>_x \<tau>_t x sort[symmetric] vars_exist
    by (rule type_preserving_subst_of)

  have welltyped_\<sigma>: "?\<V> \<turnstile> t\<^sub>1 \<cdot>t ?\<sigma> : \<tau>\<^sub>1 \<cdot>\<tau> ?\<sigma>" if "\<V> \<turnstile> t\<^sub>1 : \<tau>\<^sub>1" for t\<^sub>1 \<tau>\<^sub>1
  proof (rule welltyped_subst_if_type_preserving[OF that])

    show "type_preserving_on (all_vars t\<^sub>1) \<V> ?\<V> ?\<sigma>"
      using \<sigma>
      by blast
  qed

  have \<sigma>_\<upsilon>\<^sub>1: "is_unifier_equations (?\<sigma> \<odot> \<upsilon>\<^sub>1) ((return x, t) # E')"
    if "is_unifier_equations (?\<sigma> \<odot> \<upsilon>\<^sub>1) E'" for \<upsilon>\<^sub>1 E'
  proof -

    have "return x \<cdot>t ?\<sigma> = t" and "t \<cdot>t ?\<sigma> = t"
      using vars_exist sort x
      by (simp_all add: subst_return subst_subst_of_absorb)

    then show ?thesis
      using that
      by simp
  qed

  have welltyped_E: "welltyped_equations ?\<V> (E \<cdot>es ?\<sigma>)"
  proof (intro ballI)
    fix p
    assume "p \<in> set (E \<cdot>es ?\<sigma>)"

    then obtain a where a: "a \<in> set E" and p: "p = a \<cdot>e ?\<sigma>"
      unfolding equations.subst_def
      by auto

    obtain t\<^sub>1 t\<^sub>1' where a_u: "a = (t\<^sub>1, t\<^sub>1')"
      by fastforce

    obtain \<tau>\<^sub>1 \<tau>\<^sub>1' where \<tau>\<^sub>1: "\<V> \<turnstile> t\<^sub>1 : \<tau>\<^sub>1" and \<tau>\<^sub>1': "\<V> \<turnstile> t\<^sub>1' : \<tau>\<^sub>1'"
      using welltyped a
      unfolding a_u
      by fastforce

    show "case p of (t\<^sub>1, t\<^sub>1') \<Rightarrow> is_welltyped ?\<V> t\<^sub>1 \<and> is_welltyped ?\<V> t\<^sub>1'"
      unfolding p a_u
      using welltyped_\<sigma>[OF \<tau>\<^sub>1] welltyped_\<sigma>[OF \<tau>\<^sub>1']
      by auto
  qed

  have ordered_E: "type_ordered ?\<V> (E \<cdot>es ?\<sigma>)"
  proof (rule type_orderedI)
    fix i \<upsilon>\<^sub>1 \<tau>\<^sub>1 \<tau>\<^sub>1'
    assume
      i: "i < length (E \<cdot>es ?\<sigma>)" and
      \<upsilon>\<^sub>1: "is_unifier_equations \<upsilon>\<^sub>1 (take i (E \<cdot>es ?\<sigma>))" and
      \<tau>\<^sub>1: "?\<V> \<turnstile> fst ((E \<cdot>es ?\<sigma>) ! i) : \<tau>\<^sub>1" and
      \<tau>\<^sub>1': "?\<V> \<turnstile> snd ((E \<cdot>es ?\<sigma>) ! i) : \<tau>\<^sub>1'"

    have i': "i < length E"
      using i
      unfolding equations.subst_def
      by simp

    obtain t\<^sub>1 t\<^sub>1' where E_i: "E ! i = (t\<^sub>1, t\<^sub>1')"
      by fastforce

    obtain \<tau>\<^sub>2 \<tau>\<^sub>2' where \<tau>\<^sub>2: "\<V> \<turnstile> t\<^sub>1 : \<tau>\<^sub>2" and \<tau>\<^sub>2': "\<V> \<turnstile> t\<^sub>1' : \<tau>\<^sub>2'"
      using welltyped nth_mem[OF i']
      unfolding E_i
      by fastforce

    have "?\<V> \<turnstile> t\<^sub>1 \<cdot>t ?\<sigma> : \<tau>\<^sub>1" and "?\<V> \<turnstile> t\<^sub>1' \<cdot>t ?\<sigma> : \<tau>\<^sub>1'"
      using \<tau>\<^sub>1 \<tau>\<^sub>1' i' E_i
      unfolding equations.subst_def
      by simp_all

    then have \<tau>\<^sub>1_\<sigma>: "\<tau>\<^sub>1 = \<tau>\<^sub>2 \<cdot>\<tau> ?\<sigma>" and \<tau>\<^sub>1'_\<sigma>: "\<tau>\<^sub>1' = \<tau>\<^sub>2' \<cdot>\<tau> ?\<sigma>"
      using welltyped_\<sigma>[OF \<tau>\<^sub>2] welltyped_\<sigma>[OF \<tau>\<^sub>2'] right_uniqueD
      by blast+

    have "is_unifier_equations \<upsilon>\<^sub>1 (take i E \<cdot>es ?\<sigma>)"
      using \<upsilon>\<^sub>1
      unfolding equations.subst_def take_map .

    then have "is_unifier_equations (?\<sigma> \<odot> \<upsilon>\<^sub>1) (take i E)"
      unfolding is_unifier_equations_subst .

    then have "is_unifier_equations (?\<sigma> \<odot> \<upsilon>\<^sub>1) ((return x, t) # take i E)"
      by (rule \<sigma>_\<upsilon>\<^sub>1)

    moreover have "\<V> \<turnstile> fst (E ! i) : \<tau>\<^sub>2" and "\<V> \<turnstile> snd (E ! i) : \<tau>\<^sub>2'"
      using \<tau>\<^sub>2 \<tau>\<^sub>2'
      unfolding E_i
      by simp_all

    ultimately have "\<tau>\<^sub>2 \<cdot>\<tau> ?\<sigma> \<odot> \<upsilon>\<^sub>1 = \<tau>\<^sub>2' \<cdot>\<tau> ?\<sigma> \<odot> \<upsilon>\<^sub>1"
      by (rule type_ordered_tail[OF ordered i'])

    then show "\<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>\<^sub>1' \<cdot>\<tau> \<upsilon>\<^sub>1"
      unfolding \<tau>\<^sub>1_\<sigma> \<tau>\<^sub>1'_\<sigma> type.subst_comp_subst .
  qed

  have exists_nonground: exists_nonground
    using vars_exist
    unfolding exists_nonground_iff_vars_exist .

  have "x \<cdot>v \<upsilon> = t \<cdot>t \<upsilon>"
    using \<upsilon> vars_exist subst_return
    by simp

  then have \<sigma>_\<upsilon>: "?\<sigma> \<odot> \<upsilon> = \<upsilon>"
    by (rule comp_subst_subst_of_absorb[OF exists_nonground sort])

  have unifier_E: "is_unifier_equations \<upsilon> (E \<cdot>es ?\<sigma>)"
    using \<upsilon>
    unfolding is_unifier_equations_subst \<sigma>_\<upsilon>
    by simp

  have Y_welltyped: "\<exists>\<tau>. \<V> \<turnstile> return y : \<tau>" if "y \<in> ?Y" for y
    using welltyped_equations_dependency_closure[OF welltyped that]
    unfolding apply_subst_id_subst[OF vars_exist] .

  have closure: "dependency_closure ?\<V> (equations.vars (E \<cdot>es ?\<sigma>)) \<subseteq> ?Y"
  proof (rule dependency_closure_least)

    have "equations.vars (E \<cdot>es ?\<sigma>) \<subseteq> equations.vars E \<union> all_vars t"
      using equations.vars_subst_subset[of E ?\<sigma>] range_vars_subst_of[OF sort]
      by blast

    moreover have "equations.vars E \<union> all_vars t \<subseteq> ?Y"
      using subset_dependency_closure[of "equations.vars ((return x, t) # E)" \<V>]
      by auto

    ultimately show "equations.vars (E \<cdot>es ?\<sigma>) \<subseteq> ?Y"
      by (rule subset_trans)
  next
    fix y z
    assume y: "y \<in> ?Y" and "depends_on ?\<V> y z"

    then obtain \<tau>' where y_\<tau>': "?\<V> \<turnstile> return y : \<tau>'" and z: "z \<in> type.vars \<tau>'"
      unfolding depends_on_iff
      by blast

    obtain \<tau> where y_\<tau>: "\<V> \<turnstile> return y : \<tau>"
      using Y_welltyped[OF y]
      by blast

    have "\<tau>' = \<tau> \<cdot>\<tau> ?\<sigma>"
      using y_\<tau> y_\<tau>'
      unfolding welltyped_return_iff[OF vars_exist]
      by simp

    then have "z \<in> type.vars \<tau> \<union> all_vars t"
      using z range_vars_subst_of[OF sort] all_vars.vars_subst_subset
      by (cases \<tau>) auto

    moreover have "type.vars \<tau> \<subseteq> ?Y"
      using y depends_on_return_iff[OF y_\<tau>] dependency_closure_closed
      by blast

    moreover have "all_vars t \<subseteq> ?Y"
      using subset_dependency_closure[of "equations.vars ((return x, t) # E)" \<V>]
      by auto

    ultimately show "z \<in> ?Y"
      by blast
  qed

  have type_E: "type_preserving_on (dependency_closure ?\<V> (equations.vars (E \<cdot>es ?\<sigma>))) ?\<V> \<V>' \<upsilon>"
  proof (intro ballI allI impI)
    fix y \<tau>'
    assume "y \<in> dependency_closure ?\<V> (equations.vars (E \<cdot>es ?\<sigma>))" and
      y_\<tau>': "?\<V> \<turnstile> y \<cdot>v id_subst : \<tau>'"

    then have y: "y \<in> ?Y"
      using closure
      by blast

    obtain \<tau> where y_\<tau>: "\<V> \<turnstile> return y : \<tau>"
      using Y_welltyped[OF y]
      by blast

    have "\<tau>' = \<tau> \<cdot>\<tau> ?\<sigma>"
      using y_\<tau> y_\<tau>'
      unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
      by simp

    moreover have "\<V>' \<turnstile> y \<cdot>v \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon>"
      using \<upsilon>_type y y_\<tau>
      unfolding apply_subst_id_subst[OF vars_exist]
      by blast

    moreover have "\<tau> \<cdot>\<tau> ?\<sigma> \<cdot>\<tau> \<upsilon> = \<tau> \<cdot>\<tau> \<upsilon>"
      unfolding type.subst_comp_subst[symmetric] \<sigma>_\<upsilon> ..

    ultimately show "\<V>' \<turnstile> y \<cdot>v \<upsilon> : \<tau>' \<cdot>\<tau> \<upsilon>"
      by simp
  qed

  show ?thesis
    using \<sigma> welltyped_E ordered_E unifier_E type_E
    by blast
qed

lemma typed_equations_decompose:
  assumes
    typed: "typed_equations \<V> \<upsilon> \<V>' ((Node n, Node m) # E)" and
    D: "decompose n m = Some D"
  shows "typed_equations \<V> \<upsilon> \<V>' (D @ E)"
proof -

  let ?Y = "dependency_closure \<V> (equations.vars ((Node n, Node m) # E))"

  from typed have
    welltyped: "welltyped_equations \<V> ((Node n, Node m) # E)" and
    ordered: "type_ordered \<V> ((Node n, Node m) # E)" and
    \<upsilon>: "is_unifier_equations \<upsilon> ((Node n, Node m) # E)" and
    \<upsilon>_type: "type_preserving_on ?Y \<V> \<V>' \<upsilon>"
    by blast+

  have shape: "node_shape n = node_shape m"
    using D
    by (rule decompose_Some(1))

  have D_zip: "D = zip (node_args n) (node_args m)"
    using D
    by (rule decompose_Some(2))

  have length: "length (node_args n) = length (node_args m)"
    using shape
    by (rule node_shape_arity)

  have length_D: "length D = length (node_args n)"
    unfolding D_zip
    using length
    by simp

  obtain \<tau>s \<tau> where \<tau>s: "list_all2 (welltyped \<V>) (node_args n) \<tau>s" and \<tau>: "declares n \<tau>s \<tau>"
    using welltyped
    by (auto simp: welltyped_Node_iff)

  obtain \<tau>s' \<tau>' where \<tau>s': "list_all2 (welltyped \<V>) (node_args m) \<tau>s'" and \<tau>': "declares m \<tau>s' \<tau>'"
    using welltyped
    by (auto simp: welltyped_Node_iff)

  have \<upsilon>_D: "is_unifier_equations \<upsilon> (D @ E)"
    using \<upsilon>
    unfolding is_unifier_equations_decompose[OF D] .

  have vars: "equations.vars (D @ E) \<subseteq> equations.vars ((Node n, Node m) # E)"
    using decompose_vars_subset[OF D]
    by auto

  have args_\<upsilon>: "map (\<lambda>t. t \<cdot>t \<upsilon>) (node_args n) = map (\<lambda>t. t \<cdot>t \<upsilon>) (node_args m)"
    using \<upsilon>_D length
    unfolding is_unifier_set_set_prod_iff D_zip
    by (auto simp: map_eq_iff_zip)

  have
    "\<Union> (all_vars ` set (node_args n)) \<union> \<Union> (all_vars ` set (node_args m)) \<subseteq>
      equations.vars ((Node n, Node m) # E)"
    unfolding equations_vars_eq
    by (auto simp: all_vars_Node to_set_node_args)

  then have
    "type_preserving_on (\<Union> (all_vars ` set (node_args n)) \<union> \<Union> (all_vars ` set (node_args m)))
      \<V> \<V>' \<upsilon>"
    using \<upsilon>_type subset_dependency_closure
    by blast

  with \<tau>s \<tau>s' args_\<upsilon> have types_\<upsilon>: "map (\<lambda>\<tau>\<^sub>1. \<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>) \<tau>s = map (\<lambda>\<tau>\<^sub>1. \<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>) \<tau>s'"
    by (rule map_type_subst_eq_if_type_preserving_unifier)

  have "welltyped_equations \<V> D"
  proof (intro ballI)
    fix p
    assume "p \<in> set D"

    then obtain c c' where
      p: "p = (c, c')" and c: "c \<in> set (node_args n)" and c': "c' \<in> set (node_args m)"
      unfolding D_zip
      by (metis set_zip_leftD set_zip_rightD surj_pair)

    show "case p of (c, c') \<Rightarrow> is_welltyped \<V> c \<and> is_welltyped \<V> c'"
      unfolding p
      using welltyped welltyped_node_args[of \<V> n c] welltyped_node_args[of \<V> m c'] c c'
      by auto
  qed

  then have "welltyped_equations \<V> (D @ E)"
    using welltyped
    by auto

  moreover have "type_ordered \<V> (D @ E)"
  proof (rule type_orderedI)
    fix i \<upsilon>\<^sub>1 \<tau>\<^sub>1 \<tau>\<^sub>1'
    assume
      i: "i < length (D @ E)" and
      \<upsilon>\<^sub>1: "is_unifier_equations \<upsilon>\<^sub>1 (take i (D @ E))" and
      \<tau>\<^sub>1: "\<V> \<turnstile> fst ((D @ E) ! i) : \<tau>\<^sub>1" and
      \<tau>\<^sub>1': "\<V> \<turnstile> snd ((D @ E) ! i) : \<tau>\<^sub>1'"

    show "\<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>\<^sub>1' \<cdot>\<tau> \<upsilon>\<^sub>1"
    proof (cases "i < length D")
      case True

      have i_n: "i < length \<tau>s" and i_m: "i < length \<tau>s'"
        using True length_D length list_all2_lengthD[OF \<tau>s] list_all2_lengthD[OF \<tau>s']
        by simp_all

      have D_i: "(D @ E) ! i = (node_args n ! i, node_args m ! i)"
        using True length_D length
        unfolding D_zip
        by (simp add: nth_append)

      have t_n: "\<V> \<turnstile> node_args n ! i : \<tau>s ! i"
        using \<tau>s i_n
        by (rule list_all2_nthD2)

      have t_m: "\<V> \<turnstile> node_args m ! i : \<tau>s' ! i"
        using \<tau>s' i_m
        by (rule list_all2_nthD2)

      have \<tau>\<^sub>1_i: "\<tau>\<^sub>1 = \<tau>s ! i" and \<tau>\<^sub>1'_i: "\<tau>\<^sub>1' = \<tau>s' ! i"
        using \<tau>\<^sub>1 \<tau>\<^sub>1' t_n t_m right_uniqueD
        unfolding D_i fst_conv snd_conv
        by blast+

      have "take i (D @ E) = zip (take i (node_args n)) (take i (node_args m))"
        using True
        unfolding D_zip
        by (simp add: take_zip)

      then have args:
        "map (\<lambda>t. t \<cdot>t \<upsilon>\<^sub>1) (take i (node_args n)) = map (\<lambda>t. t \<cdot>t \<upsilon>\<^sub>1) (take i (node_args m))"
        using \<upsilon>\<^sub>1 length
        by (simp add: is_unifier_set_set_prod_iff map_eq_iff_zip)

      have "\<tau>s ! i \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>s' ! i \<cdot>\<tau> \<upsilon>\<^sub>1"
        using \<tau> \<tau>' shape i_n args args_\<upsilon> types_\<upsilon>
        by (rule declares_arg_type)

      then show ?thesis
        unfolding \<tau>\<^sub>1_i \<tau>\<^sub>1'_i .
    next
      case False

      have i': "i - length D < length E"
        using i False
        by simp

      have "take i (D @ E) = D @ take (i - length D) E"
        using False
        by simp

      then have "is_unifier_equations \<upsilon>\<^sub>1 (D @ take (i - length D) E)"
        using \<upsilon>\<^sub>1
        by simp

      then have unifier: "is_unifier_equations \<upsilon>\<^sub>1 ((Node n, Node m) # take (i - length D) E)"
        unfolding is_unifier_equations_decompose[OF D] .

      have "\<V> \<turnstile> fst (E ! (i - length D)) : \<tau>\<^sub>1" and "\<V> \<turnstile> snd (E ! (i - length D)) : \<tau>\<^sub>1'"
        using \<tau>\<^sub>1 \<tau>\<^sub>1' False
        by (simp_all add: nth_append)

      then show ?thesis
        by (rule type_ordered_tail[OF ordered i' unifier])
    qed
  qed

  moreover have "type_preserving_on (dependency_closure \<V> (equations.vars (D @ E))) \<V> \<V>' \<upsilon>"
    using \<upsilon>_type dependency_closure_mono[OF vars]
    by blast

  ultimately show ?thesis
    using \<upsilon>_D
    by blast
qed

lemma unify_type_preserving:
  assumes
    "unify E \<sigma> = Some \<mu>"
    "type_preserving_on X \<V> (\<V> \<cdot>\<V> \<sigma>) \<sigma>"
    "typed_equations (\<V> \<cdot>\<V> \<sigma>) \<upsilon> \<V>' E"
  shows "type_preserving_on X \<V> (\<V> \<cdot>\<V> \<mu>) \<mu>"
  using assms
proof (induction E \<sigma> rule: unify_induct)
  case (Nil \<sigma>)

  then show ?case
    by simp
next
  case (delete x E \<sigma>)

  have "unify E \<sigma> = Some \<mu>"
    using delete.prems(1)
    unfolding delete.hyps(2) .

  moreover have "typed_equations (\<V> \<cdot>\<V> \<sigma>) \<upsilon> \<V>' E"
    using delete.prems(3)
    by (rule typed_equations_delete)

  ultimately show ?case
    using delete.IH delete.prems(2)
    by blast
next
  case (elim x t e E \<sigma>)

  have eqs: "typed_equations (\<V> \<cdot>\<V> \<sigma>) \<upsilon> \<V>' ((return x, t) # E)"
    using elim.hyps(2)
  proof
    assume e: "e = (return x, t)"

    show ?thesis
      using elim.prems(3)
      unfolding e .
  next
    assume e: "e = (t, return x)"

    show ?thesis
      using elim.prems(3)
      unfolding e
      by (rule typed_equations_swap)
  qed

  have x: "x \<notin> all_vars t"
    using elim.hyps(4)
    unfolding all_vars_def
    by simp

  have
    "type_preserving (\<V> \<cdot>\<V> \<sigma>) (\<V> \<cdot>\<V> \<sigma> \<odot> subst_of x t) (subst_of x t) \<and>
      typed_equations (\<V> \<cdot>\<V> \<sigma> \<odot> subst_of x t) \<upsilon> \<V>' (E \<cdot>es subst_of x t)"
    using typed_equations_elim[OF eqs elim.hyps(1) x elim.hyps(5)]
    unfolding type_subst_env_comp .

  moreover have "unify (E \<cdot>es subst_of x t) (\<sigma> \<odot> subst_of x t) = Some \<mu>"
    using elim.prems(1)
    unfolding elim.hyps(6) .

  ultimately show ?case
    using elim.IH type_preserving_on_comp[OF elim.hyps(1) elim.prems(2)]
    by blast
next
  case (occurs x t e E \<sigma>)

  then show ?case
    by simp
next
  case (decompose n m D E \<sigma>)

  have "unify (D @ E) \<sigma> = Some \<mu>"
    using decompose.prems(1)
    unfolding decompose.hyps(2) .

  moreover have "typed_equations (\<V> \<cdot>\<V> \<sigma>) \<upsilon> \<V>' (D @ E)"
    using decompose.prems(3) decompose.hyps(1)
    by (rule typed_equations_decompose)

  ultimately show ?case
    using decompose.IH decompose.prems(2)
    by blast
next
  case (clash n m E \<sigma>)

  then show ?case
    by simp
qed


subsection \<open>The tower of types\<close>

lemma type_pair_induct [case_names step]:
  assumes step:
    "\<And>t t'. (\<And>\<tau> \<tau>'. \<V> \<turnstile> t : Inr \<tau> \<Longrightarrow> \<V> \<turnstile> t' : Inr \<tau>' \<Longrightarrow>
      \<not> is_ground \<tau> \<or> \<not> is_ground \<tau>' \<Longrightarrow> P \<tau> \<tau>') \<Longrightarrow> P t t'"
  shows "P t t'"
proof -

  let ?R = "{(\<tau>, t). \<V> \<turnstile> t : Inr \<tau> \<and> \<not> is_ground \<tau>}"
  let ?key = "\<lambda>(t, t'). (if is_ground t then 0 else Suc 0, if is_ground t then t' else t)"

  have wf_R: "wf ?R"
    using finite_type_towers[of \<V>]
    unfolding wfp_def .

  have wf: "wf (inv_image (less_than <*lex*> ?R) ?key)"
    by (intro wf_inv_image wf_lex_prod wf_less_than wf_R)

  have "P (fst p) (snd p)" for p
    using wf
  proof (induction p rule: wf_induct_rule)
    case (less p)

    obtain a b where p: "p = (a, b)"
      by fastforce

    show ?case
      unfolding p fst_conv snd_conv
    proof (rule step)
      fix \<tau> \<tau>'
      assume \<tau>: "\<V> \<turnstile> a : Inr \<tau>" and \<tau>': "\<V> \<turnstile> b : Inr \<tau>'" and
        ground: "\<not> is_ground \<tau> \<or> \<not> is_ground \<tau>'"

      have "is_ground \<tau>" if "is_ground a"
        using type_is_ground_if_is_ground[OF \<tau> that]
        by simp

      then have "((\<tau>, \<tau>'), p) \<in> inv_image (less_than <*lex*> ?R) ?key"
        unfolding p
        using \<tau> \<tau>' ground
        by auto

      from less.IH[OF this] show "P \<tau> \<tau>'"
        by simp
    qed
  qed

  from this[of "(t, t')"] show ?thesis
    by simp
qed

lemma type_tower:
  assumes
    "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t' : \<tau>'" "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    "type_preserving_on (dependency_closure \<V> (all_vars t \<union> all_vars t')) \<V> \<V>' \<upsilon>"
  shows
    "\<exists>E. (t, t') \<in> set E \<and> welltyped_equations \<V> E \<and> type_ordered \<V> E \<and>
      equations.vars E \<subseteq> dependency_closure \<V> (all_vars t \<union> all_vars t') \<and>
      (\<forall>\<upsilon>\<^sub>1 \<V>''. t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1 \<longrightarrow>
        type_preserving_on (dependency_closure \<V> (all_vars t \<union> all_vars t')) \<V> \<V>'' \<upsilon>\<^sub>1 \<longrightarrow>
        is_unifier_equations \<upsilon>\<^sub>1 E)"
  using assms
proof (induction t t' arbitrary: \<tau> \<tau>' rule: type_pair_induct[where \<V> = \<V>])
  case (step t t')

  let ?X = "dependency_closure \<V> (all_vars t \<union> all_vars t')"

  have type_eq: "\<tau> \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>' \<cdot>\<tau> \<upsilon>\<^sub>1"
    if "t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1" and "type_preserving_on ?X \<V> \<V>'' \<upsilon>\<^sub>1" for \<upsilon>\<^sub>1 \<V>''
  proof (rule type_subst_eq_if_type_preserving_unifier[OF step.prems(1, 2) that(1)])

    show "type_preserving_on (all_vars t \<union> all_vars t') \<V> \<V>'' \<upsilon>\<^sub>1"
      using that(2) subset_dependency_closure
      by blast
  qed

  have X: "all_vars t \<union> all_vars t' \<subseteq> ?X"
    by (rule subset_dependency_closure)

  show ?case
  proof (cases "\<tau> = \<tau>'")
    case True

    have "type_ordered \<V> [(t, t')]"
      using step.prems(1, 2)
      unfolding True
      by (rule type_ordered_single)

    moreover have "welltyped_equations \<V> [(t, t')]"
      using step.prems(1, 2)
      by auto

    moreover have "equations.vars [(t, t')] \<subseteq> ?X"
      using X
      by simp

    moreover have "is_unifier_equations \<upsilon>\<^sub>1 [(t, t')]" if "t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1" for \<upsilon>\<^sub>1
      using that
      by simp

    ultimately show ?thesis
      by (intro exI[of _ "[(t, t')]"]) simp
  next
    case False

    obtain \<tau>\<^sub>2 \<tau>\<^sub>2' where \<tau>: "\<tau> = Inr \<tau>\<^sub>2" and \<tau>': "\<tau>' = Inr \<tau>\<^sub>2'"
      using type_eq[OF step.prems(3, 4)] False
      by (cases \<tau>; cases \<tau>') auto

    have t_\<tau>\<^sub>2: "\<V> \<turnstile> t : Inr \<tau>\<^sub>2" and t'_\<tau>\<^sub>2': "\<V> \<turnstile> t' : Inr \<tau>\<^sub>2'"
      using step.prems(1, 2)
      unfolding \<tau> \<tau>'
      by simp_all

    have \<tau>\<^sub>2: "\<tau>\<^sub>2 \<cdot>t \<upsilon> = \<tau>\<^sub>2' \<cdot>t \<upsilon>"
      using type_eq[OF step.prems(3, 4)]
      unfolding \<tau> \<tau>'
      by simp

    have ground: "\<not> is_ground \<tau>\<^sub>2 \<or> \<not> is_ground \<tau>\<^sub>2'"
      using \<tau>\<^sub>2 False
      unfolding \<tau> \<tau>'
      by auto

    obtain \<kappa> \<kappa>' where \<kappa>: "\<V> \<turnstile> \<tau>\<^sub>2 : \<kappa>" and \<kappa>': "\<V> \<turnstile> \<tau>\<^sub>2' : \<kappa>'"
      using welltyped_type[OF t_\<tau>\<^sub>2] welltyped_type[OF t'_\<tau>\<^sub>2']
      by blast

    have "all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2' \<subseteq> ?X"
      using type_vars_dependency_closure[OF t_\<tau>\<^sub>2] type_vars_dependency_closure[OF t'_\<tau>\<^sub>2']
      by auto

    then have X_\<tau>\<^sub>2: "dependency_closure \<V> (all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2') \<subseteq> ?X"
      using dependency_closure_mono[of "all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2'" ?X \<V>]
      by simp

    then have "type_preserving_on (dependency_closure \<V> (all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2')) \<V> \<V>' \<upsilon>"
      using step.prems(4)
      by blast

    then obtain E\<^sub>0 where
      E\<^sub>0: "(\<tau>\<^sub>2, \<tau>\<^sub>2') \<in> set E\<^sub>0" "welltyped_equations \<V> E\<^sub>0" "type_ordered \<V> E\<^sub>0" and
      E0_vars: "equations.vars E\<^sub>0 \<subseteq> dependency_closure \<V> (all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2')" and
      E0_unifiers: "\<And>\<upsilon>\<^sub>1 \<V>''. \<tau>\<^sub>2 \<cdot>t \<upsilon>\<^sub>1 = \<tau>\<^sub>2' \<cdot>t \<upsilon>\<^sub>1 \<Longrightarrow>
        type_preserving_on (dependency_closure \<V> (all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2')) \<V> \<V>'' \<upsilon>\<^sub>1 \<Longrightarrow>
        is_unifier_equations \<upsilon>\<^sub>1 E\<^sub>0"
      using step.IH[OF t_\<tau>\<^sub>2 t'_\<tau>\<^sub>2' ground \<kappa> \<kappa>' \<tau>\<^sub>2]
      by blast

    let ?E = "E\<^sub>0 @ [(t, t')]"

    have "type_ordered \<V> ?E"
    proof (rule type_orderedI)
      fix i \<upsilon>\<^sub>1 \<tau>\<^sub>1 \<tau>\<^sub>1'
      assume
        i: "i < length ?E" and
        \<upsilon>\<^sub>1: "is_unifier_equations \<upsilon>\<^sub>1 (take i ?E)" and
        \<tau>\<^sub>1: "\<V> \<turnstile> fst (?E ! i) : \<tau>\<^sub>1" and
        \<tau>\<^sub>1': "\<V> \<turnstile> snd (?E ! i) : \<tau>\<^sub>1'"

      show "\<tau>\<^sub>1 \<cdot>\<tau> \<upsilon>\<^sub>1 = \<tau>\<^sub>1' \<cdot>\<tau> \<upsilon>\<^sub>1"
      proof (cases "i < length E\<^sub>0")
        case True

        then show ?thesis
          using type_orderedD[OF E\<^sub>0(3) True, of \<upsilon>\<^sub>1 \<tau>\<^sub>1 \<tau>\<^sub>1'] \<upsilon>\<^sub>1 \<tau>\<^sub>1 \<tau>\<^sub>1'
          by (simp add: nth_append)
      next
        case False

        then have "i = length E\<^sub>0"
          using i
          by simp

        then have "\<V> \<turnstile> t : \<tau>\<^sub>1" and "\<V> \<turnstile> t' : \<tau>\<^sub>1'" and \<upsilon>\<^sub>1_E0: "is_unifier_equations \<upsilon>\<^sub>1 E\<^sub>0"
          using \<tau>\<^sub>1 \<tau>\<^sub>1' \<upsilon>\<^sub>1
          by simp_all

        then have "\<tau>\<^sub>1 = Inr \<tau>\<^sub>2" and "\<tau>\<^sub>1' = Inr \<tau>\<^sub>2'"
          using t_\<tau>\<^sub>2 t'_\<tau>\<^sub>2' right_uniqueD
          by blast+

        moreover have "\<tau>\<^sub>2 \<cdot>t \<upsilon>\<^sub>1 = \<tau>\<^sub>2' \<cdot>t \<upsilon>\<^sub>1"
          using \<upsilon>\<^sub>1_E0 E\<^sub>0(1)
          unfolding is_unifier_set_set_prod_iff
          by fastforce

        ultimately show ?thesis
          by simp
      qed
    qed

    moreover have "welltyped_equations \<V> ?E"
      using E\<^sub>0(2) step.prems(1, 2)
      by auto

    moreover have "equations.vars ?E \<subseteq> ?X"
      using E0_vars X_\<tau>\<^sub>2 X
      by auto

    moreover have "is_unifier_equations \<upsilon>\<^sub>1 ?E"
      if "t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1" and "type_preserving_on ?X \<V> \<V>'' \<upsilon>\<^sub>1" for \<upsilon>\<^sub>1 \<V>''
    proof -

      have "\<tau>\<^sub>2 \<cdot>t \<upsilon>\<^sub>1 = \<tau>\<^sub>2' \<cdot>t \<upsilon>\<^sub>1"
        using type_eq[OF that]
        unfolding \<tau> \<tau>'
        by simp

      moreover have
        "type_preserving_on (dependency_closure \<V> (all_vars \<tau>\<^sub>2 \<union> all_vars \<tau>\<^sub>2')) \<V> \<V>'' \<upsilon>\<^sub>1"
        using that(2) X_\<tau>\<^sub>2
        by blast

      ultimately have "is_unifier_equations \<upsilon>\<^sub>1 E\<^sub>0"
        by (rule E0_unifiers)

      then show ?thesis
        using that(1)
        by simp
    qed

    moreover have "(t, t') \<in> set ?E"
      by simp

    ultimately show ?thesis
      by blast
  qed
qed


subsection \<open>Typed IMGUs\<close>

text \<open>The algorithm computes a typed IMGU of two expressions from equations that contain theirs,
  satisfy the invariant and are unified by every type-preserving unifier of the expressions.\<close>

lemma unify_is_typed_imgu:
  assumes
    \<mu>: "unify E id_subst = Some \<mu>" and
    E: "(t, t') \<in> set E" and
    typed: "typed_equations \<V> \<upsilon> \<V>' E" and
    welltyped_env: "welltyped_env_on (all_vars t \<union> all_vars t') \<V>" and
    unifiers: "\<And>\<upsilon>\<^sub>1 \<V>''. t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1 \<Longrightarrow>
      type_preserving_on (dependency_closure \<V> (all_vars t \<union> all_vars t')) \<V> \<V>'' \<upsilon>\<^sub>1 \<Longrightarrow>
      is_unifier_equations \<upsilon>\<^sub>1 E"
  shows "is_typed_imgu \<V> \<mu> {{t, t'}}"
proof -

  let ?X = "dependency_closure \<V> (all_vars t \<union> all_vars t')"

  have imgu: "is_imgu_equations \<mu> E"
    using \<mu>
    by (rule unify_sound)

  have "type_preserving \<V> (\<V> \<cdot>\<V> id_subst) id_subst"
    by simp

  moreover have "typed_equations (\<V> \<cdot>\<V> id_subst) \<upsilon> \<V>' E"
    using typed
    by simp

  ultimately have \<mu>_type: "type_preserving \<V> (\<V> \<cdot>\<V> \<mu>) \<mu>"
    by (rule unify_type_preserving[OF \<mu>])

  have unifier_\<mu>: "is_unifier_set \<mu> {{t, t'}}"
    using imgu E
    unfolding is_imgu_def is_unifier_set_set_prod_iff
    by fastforce

  have type_\<mu>: "\<forall>t\<^sub>0 \<in> \<Union>{{t, t'}}. \<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on t\<^sub>0"
    using welltyped_env \<mu>_type
    by auto

  have scope_\<mu>:
    "\<forall>t\<^sub>0 \<sigma> \<V>''. \<V> \<turnstile> \<sigma> : \<V>'' on t\<^sub>0 \<longrightarrow>
      \<V> \<turnstile> \<mu> : \<V> \<cdot>\<V> \<mu> on t\<^sub>0"
    using \<mu>_type
    by blast

  have absorb_\<mu>:
    "\<forall>\<upsilon>\<^sub>1 \<V>''. is_unifier_set \<upsilon>\<^sub>1 {{t, t'}} \<and>
      (\<forall>t\<^sub>0 \<in> \<Union>{{t, t'}}. \<V> \<turnstile> \<upsilon>\<^sub>1 : \<V>'' on t\<^sub>0) \<longrightarrow> \<mu> \<odot> \<upsilon>\<^sub>1 = \<upsilon>\<^sub>1"
  proof (intro allI impI)
    fix \<upsilon>\<^sub>1 \<V>''
    assume
      "is_unifier_set \<upsilon>\<^sub>1 {{t, t'}} \<and>
        (\<forall>t\<^sub>0 \<in> \<Union>{{t, t'}}. \<V> \<turnstile> \<upsilon>\<^sub>1 : \<V>'' on t\<^sub>0)"

    then have "t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1" and "type_preserving_on ?X \<V> \<V>'' \<upsilon>\<^sub>1"
      by simp_all

    then have "is_unifier_equations \<upsilon>\<^sub>1 E"
      by (rule unifiers)

    then show "\<mu> \<odot> \<upsilon>\<^sub>1 = \<upsilon>\<^sub>1"
      using imgu
      unfolding is_imgu_def
      by blast
  qed

  show ?thesis
    unfolding is_typed_imgu_def
    by (intro conjI unifier_\<mu> type_\<mu> scope_\<mu> absorb_\<mu>)
qed

sublocale_ext base_exists_typed_imgu_range_vars
  via base_typed_substitution
proof unfold_locales
  fix \<V> \<V>' \<upsilon> t t'
  assume
    "type_preserving_unifier \<V> \<V>' \<upsilon> t t'"
    "is_welltyped \<V> t"
    "is_welltyped \<V> t'"

  let ?X = "dependency_closure \<V> (all_vars t \<union> all_vars t')"

  have welltyped_env: "welltyped_env_on (all_vars t \<union> all_vars t') \<V>" and
    \<upsilon>: "type_preserving_on ?X \<V> \<V>' \<upsilon>" and unifier: "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    using \<open>type_preserving_unifier \<V> \<V>' \<upsilon> t t'\<close>
    by simp_all

  obtain \<tau> \<tau>' where \<tau>: "\<V> \<turnstile> t : \<tau>" and \<tau>': "\<V> \<turnstile> t' : \<tau>'"
    using \<open>is_welltyped \<V> t\<close> \<open>is_welltyped \<V> t'\<close>
    by blast

  obtain E where
    E: "(t, t') \<in> set E" "welltyped_equations \<V> E" "type_ordered \<V> E" and
    vars: "equations.vars E \<subseteq> ?X" and
    unifiers: "\<And>\<upsilon>\<^sub>1 \<V>''. t \<cdot>t \<upsilon>\<^sub>1 = t' \<cdot>t \<upsilon>\<^sub>1 \<Longrightarrow> type_preserving_on ?X \<V> \<V>'' \<upsilon>\<^sub>1 \<Longrightarrow>
      is_unifier_equations \<upsilon>\<^sub>1 E"
    using type_tower[OF \<tau> \<tau>' unifier \<upsilon>]
    by blast

  have \<upsilon>_E: "is_unifier_equations \<upsilon> E"
    using unifier \<upsilon>
    by (rule unifiers)

  then obtain \<mu> where \<mu>: "unify E id_subst = Some \<mu>"
    by (rule unify_complete)

  have "dependency_closure \<V> (equations.vars E) \<subseteq> ?X"
    using dependency_closure_mono[of _ _ \<V>, OF vars]
    by simp

  then have "type_preserving_on (dependency_closure \<V> (equations.vars E)) \<V> \<V>' \<upsilon>"
    using \<upsilon>
    by blast

  then have typed: "typed_equations \<V> \<upsilon> \<V>' E"
    using E \<upsilon>_E
    by simp

  have "is_typed_imgu \<V> \<mu> {{t, t'}}"
    using \<mu> E(1) typed welltyped_env unifiers
    by (rule unify_is_typed_imgu)

  moreover have "range_vars \<mu> \<subseteq> ?X"
    using unify_sound_gen[OF \<mu>] vars
    by auto

  ultimately show "\<exists>\<mu>. is_typed_imgu \<V> \<mu> {{t, t'}} \<and> range_vars \<mu> \<subseteq> ?X"
    by blast
qed


subsection \<open>Degenerate cases\<close>

lemma type_subst_env_if_ground_types:
  assumes "\<And>x \<tau>. \<V> x = Some \<tau> \<Longrightarrow> type.is_ground \<tau>"
  shows "\<V> \<cdot>\<V> \<sigma> = \<V>"
proof (rule ext)
  fix x

  show "(\<V> \<cdot>\<V> \<sigma>) x = \<V> x"
    using assms
    by (cases "\<V> x") simp_all
qed

lemma mgu_is_typed_imgu:
  assumes
    "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t' : \<tau>"
    "\<V> \<turnstile> \<upsilon> : \<V>' on t"
    "\<V> \<turnstile> \<upsilon> : \<V>' on t'"
    "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    "mgu t t' = Some \<mu>"
  shows "is_typed_imgu \<V> \<mu> {{t, t'}}"
proof (rule unify_is_typed_imgu[where E = "[(t, t')]" and \<upsilon> = \<upsilon> and \<V>' = \<V>'])

  show "unify [(t, t')] id_subst = Some \<mu>"
    using assms(6)
    unfolding mgu_def .
next

  show "typed_equations \<V> \<upsilon> \<V>' [(t, t')]"
    using type_ordered_single[OF assms(1, 2)] assms(1-5)
    by auto
next

  show "welltyped_env_on (all_vars t \<union> all_vars t') \<V>"
    using assms(3, 4)
    by (simp add: ball_Un)
qed simp_all

corollary mgu_is_typed_imgu_if_ground_types:
  assumes
    "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t' : \<tau>'" "type.is_ground \<tau>" "type.is_ground \<tau>'"
    "\<V> \<turnstile> \<upsilon> : \<V>' on t"
    "\<V> \<turnstile> \<upsilon> : \<V>' on t'"
    "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    "mgu t t' = Some \<mu>"
  shows "is_typed_imgu \<V> \<mu> {{t, t'}}"
proof -

  have "type_preserving_on (dependency_closure \<V> (all_vars t \<union> all_vars t')) \<V> \<V>' \<upsilon>"
    using assms(5, 6)
    by simp

  then have "type_preserving_on (all_vars t \<union> all_vars t') \<V> \<V>' \<upsilon>"
    using subset_dependency_closure
    by blast

  then have "\<tau> \<cdot>\<tau> \<upsilon> = \<tau>' \<cdot>\<tau> \<upsilon>"
    by (rule type_subst_eq_if_type_preserving_unifier[OF assms(1, 2, 7)])

  then have "\<tau> = \<tau>'"
    using assms(3, 4)
    by simp

  then show ?thesis
    using mgu_is_typed_imgu[OF assms(1) _ assms(5-8)] assms(2)
    by simp
qed

end


section \<open>Welltyped signatures\<close>

locale sorted_free_term_welltyped_declarations =
  sorted_free_term_type_system +
  assumes
    sig_result_welltyped:
      "\<And>sh xs As b. (xs, As, Inr b) \<in> sig sh \<Longrightarrow> is_welltyped (map_of (zip xs As) \<circ> Some) b"
begin

lemma declares_result_welltyped:
  assumes
    args: "list_all2 (welltyped \<V>) (node_args n) \<tau>s" and
    declares: "declares n \<tau>s (Inr b)"
  shows "is_welltyped \<V> b"
proof -

  obtain xs As B \<sigma> where
    declared: "(xs, As, B) \<in> sig (node_shape n)" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As" and
    b: "Inr b = B \<cdot>\<tau> \<sigma>"
    using declares
    unfolding declares_def
    by blast

  obtain a where B: "B = Inr a" and b_a: "b = a \<cdot>t \<sigma>"
    using b
    by (cases B) auto

  obtain \<kappa> where a: "map_of (zip xs As) \<circ> Some \<turnstile> a : \<kappa>"
    using sig_result_welltyped declared
    unfolding B
    by blast

  have "type_preserving_on (all_vars a) (map_of (zip xs As) \<circ> Some) \<V> \<sigma>"
  proof (intro ballI allI impI)
    fix x \<tau>
    assume x: "x \<in> all_vars a" and x_\<tau>: "map_of (zip xs As) \<circ> Some \<turnstile> x \<cdot>v id_subst : \<tau>"

    have vars_exist
      using x occurs_var_vars_exist
      unfolding all_vars_def
      by blast

    then have "map_of (zip xs As) (Some x) = Some \<tau>"
      using x_\<tau> exists_nonground_iff_vars_exist welltyped_id_subst_type
      by simp

    then have "(Some x, \<tau>) \<in> set (zip xs As)"
      by (rule map_of_SomeD)

    then obtain i where
      i: "i < length xs" "i < length As" and x_i: "xs ! i = Some x" and \<tau>_i: "As ! i = \<tau>"
      unfolding in_set_zip
      by auto

    have "\<V> \<turnstile> node_args n ! i : \<tau>s ! i"
      using args \<sigma> i
      by (simp add: list_all2_conv_all_nth)

    moreover have "node_args n ! i = x \<cdot>v \<sigma>"
      using list_all2_nthD[OF \<sigma> i(1)] x_i
      by simp

    moreover have "\<tau>s ! i = \<tau> \<cdot>\<tau> \<sigma>"
      using \<tau>s i \<tau>_i
      by simp

    ultimately show "\<V> \<turnstile> x \<cdot>v \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
      by simp
  qed

  with a have "\<V> \<turnstile> a \<cdot>t \<sigma> : \<kappa> \<cdot>\<tau> \<sigma>"
    by (rule welltyped_subst_if_type_preserving)

  then show "is_welltyped \<V> b"
    unfolding b_a
    by (rule exI)
qed

end

locale sorted_free_term_welltyped_signature =
  sorted_free_term_welltyped_declarations +
  sorted_free_term_unification +
  assumes wfp_type_sort: "wfp (\<lambda>s' s. type_sort s = Some s')"
begin

sublocale sorted_free_term_typed_unification
proof unfold_locales
  fix \<V> n \<tau>s b
  assume "list_all2 (welltyped \<V>) (node_args n) \<tau>s" "declares n \<tau>s (Inr b)"

  then show "is_welltyped \<V> b"
    by (rule declares_result_welltyped)
next
  fix \<V>

  show "wfp (\<lambda>\<tau> t. \<V> \<turnstile> t : Inr \<tau> \<and> \<not> is_ground \<tau>)"
  proof (rule wfp_if_convertible_to_wfp[OF wfp_type_sort])
    fix \<tau> t
    assume "\<V> \<turnstile> t : Inr \<tau> \<and> \<not> is_ground \<tau>"

    then have "fits (term_sort t) (Inr \<tau>)"
      by (blast intro: welltyped_fits)

    then show "type_sort (term_sort t) = Some (term_sort \<tau>)"
      by (simp add: fits_def)
  qed
qed

end

locale sorted_free_term_ranked_signature =
  sorted_free_term_welltyped_declarations where term_sort = term_sort +
  sorted_free_term_unification where term_sort = term_sort
  for term_sort :: "'t \<Rightarrow> 'sort" +
  fixes rank :: "'sort \<Rightarrow> nat"
  assumes
    rank_type_sort: "\<And>s s'. type_sort s = Some s' \<Longrightarrow> rank s < rank s'" and
    rank_node_to_set: "\<And>n t. t \<in> node_to_set n \<Longrightarrow> rank (node_sort n) \<le> rank (term_sort t)"
begin

lemma rank_all_vars:
  assumes "x \<in> all_vars t"
  shows "rank (term_sort t) \<le> rank (var_sort x)"
  using assms
proof (induction t rule: term_induct)
  case (return y)

  then show ?case
    by (simp add: all_vars_return)
next
  case (Node n)

  then obtain t where t: "t \<in> node_to_set n" and x: "x \<in> all_vars t"
    unfolding all_vars_Node
    by blast

  have "rank (node_sort n) \<le> rank (term_sort t)"
    using t
    by (rule rank_node_to_set)

  then show ?case
    using Node.IH[OF t x]
    by simp
qed

sublocale sorted_free_term_typed_unification
proof unfold_locales
  fix \<V> n \<tau>s b
  assume "list_all2 (welltyped \<V>) (node_args n) \<tau>s" "declares n \<tau>s (Inr b)"

  then show "is_welltyped \<V> b"
    by (rule declares_result_welltyped)
next
  fix \<V>

  define bound where
    "bound t = Max (insert 0 (rank ` var_sort ` dependency_closure \<V> (all_vars t)))" for t

  show "wfp (\<lambda>\<tau> t. \<V> \<turnstile> t : Inr \<tau> \<and> \<not> is_ground \<tau>)"
  proof (rule wfp_if_convertible_to_nat[where f = "\<lambda>t. bound t - rank (term_sort t)"])
    fix \<tau> t
    assume "\<V> \<turnstile> t : Inr \<tau> \<and> \<not> is_ground \<tau>"

    then have t: "\<V> \<turnstile> t : Inr \<tau>" and "\<not> is_ground \<tau>"
      by simp_all

    then obtain x where x: "x \<in> all_vars \<tau>"
      by blast

    have closure: "all_vars \<tau> \<subseteq> dependency_closure \<V> (all_vars t)"
      using type_vars_dependency_closure[OF t]
      by simp

    have finite: "finite (dependency_closure \<V> (all_vars t))"
      by (intro finite_dependency_closure all.finite_vars)

    have "dependency_closure \<V> (all_vars \<tau>) \<subseteq> dependency_closure \<V> (all_vars t)"
      using dependency_closure_mono[OF closure, of \<V>]
      by simp

    then have "bound \<tau> \<le> bound t"
      unfolding bound_def
      using finite
      by (intro Max_mono) auto

    moreover have "rank (var_sort x) \<le> bound t"
      unfolding bound_def
      using x closure finite
      by (intro Max_ge) auto

    moreover have "rank (term_sort t) < rank (term_sort \<tau>)"
      using welltyped_fits[OF t] rank_type_sort
      by (simp add: fits_def)

    ultimately show "bound \<tau> - rank (term_sort \<tau>) < bound t - rank (term_sort t)"
      using rank_all_vars[OF x]
      by linarith
  qed
qed

end

end
