theory Sorted_Free_Term_Class_Algebra
  imports
    Sorted_Free_Term.Sorted_Free_Term_Algebra
    Sorted_Free_Term.Sorted_Free_Term_Base
    First_Order_Clause_Models.Congruence_Classes
begin


section \<open>The algebra of the classes of a congruence\<close>

text \<open>A congruence on the ground terms of the view of free terms gives the structure of its
  classes (\<^locale>\<open>congruence_classes\<close>). If the nodes realize the \<open>\<Pi>\<close>-signature, that structure
  is given by operations: the operation of a shape takes classes to the class of a node of the
  shape with members of the classes as arguments. The classes are an algebra of the signature
  with the same evaluation of the terms, the same typing of the classes, the same models and
  non-empty types.\<close>

locale_ext sorted_free_term_congruence_classes =
  sorted_free_term_base_pi_typed_substitution +
  sorted_free_term_view_var +
  sorted_free_term_pi_inhabited_type_system +
  sorted_free_term_pi_sort_deciding_type_system +
  all_vars.view: term_entailment
  via all_vars.view: based_subst_update_rewriting
begin

sublocale_ext all_vars.view: congruence_classes where
  welltyped = view_welltyped and base_welltyped = welltyped and type_subst = type.subst and
  type_vars = type.vars and type_is_ground = type.is_ground
  via all_vars.view: term_entailment
  by intro_locales

text \<open>A class is the class of a ground term. A class has a type constant, or a type expression
  as a value, if a member has it.\<close>

definition is_class where
  "is_class A \<longleftrightarrow> (\<exists>u. is_ground u \<and> A = all_vars.view.class_of u)"

definition class_operation where
  "class_operation sh vs =
    all_vars.view.class_of
      (Node (SOME n. node_shape n = sh \<and> list_all2 (\<lambda>t v. t \<in> v) (node_args n) vs))"

definition class_const_elements where
  "class_const_elements c = {A. is_class A \<and> (\<exists>t \<in> A. \<exists>\<V>. \<V> \<turnstile> t : Inl c)}"

definition class_elements where
  "class_elements v = {A. is_class A \<and> (\<exists>t \<in> A. \<exists>\<tau> \<in> v. \<exists>\<V>. \<V> \<turnstile> t : Inr \<tau>)}"

sublocale_ext class_algebra: sorted_free_term_operations where
  sig = "shaped_sig (pi_sig \<F> decl)" and operation = class_operation and
  elements = class_elements and const_elements = class_const_elements
  by unfold_locales

text \<open>Only the terms of the view sort are congruent to other terms.\<close>

lemma class_of_not_view_sort:
  assumes "is_ground u" "term_sort u \<noteq> view_sort"
  shows "all_vars.view.class_of u = {u}"
  using assms
  unfolding all_vars.view.class_of_def
  by fast

lemma not_view_sort_if_less:
  assumes "sort_less s s'"
  shows "s \<noteq> view_sort"
  using assms view_sort_maximal
  by blast

lemma exists_nonground: exists_nonground
  using vars_exist exists_nonground_iff_vars_exist
  by simp

lemma sort_if_in_class_of:
  assumes "t \<in> all_vars.view.class_of u"
  shows "term_sort t = term_sort u"
  using assms
  unfolding all_vars.view.in_class_of_iff
  by meson

text \<open>A node with ground arguments keeps its class when an argument of the view sort is replaced
  by a member of its class: both nodes are instances of the node with a variable there.\<close>

lemma class_of_node_update:
  assumes
    ground: "is_ground (Node m)" and
    i: "i < length (node_args m)" and
    sort: "term_sort (node_args m ! i) = view_sort" and
    t': "t' \<in> all_vars.view.class_of (node_args m ! i)"
  shows "all_vars.view.class_of (Node (node_update m i t')) = all_vars.view.class_of (Node m)"
proof -

  obtain x where x: "var_sort x = view_sort"
    using
      all_vars.view.exists_view_var apply_subst_id_subst[OF vars_exist] sort_return[OF vars_exist]
    by force

  have return_sort: "term_sort (return x) = term_sort (node_args m ! i)"
    using sort_return[OF vars_exist, of x] x sort
    by simp

  have t'_sort: "term_sort t' = term_sort (node_args m ! i)"
    by (rule sort_if_in_class_of[OF t'])

  have args_ground: "is_ground t" if "t \<in> set (node_args m)" for t
    using ground that
    unfolding all_vars_Node to_set_node_args
    by blast

  define m0 where "m0 = node_update m i (return x)"

  have m0: "node_shape m0 = node_shape m" "node_args m0 = (node_args m)[i := return x]"
    unfolding m0_def
    using i return_sort
    by simp_all

  obtain \<gamma> where \<gamma>: "\<And>y. y \<cdot>vs \<gamma> = (if y \<in> {x} \<and> is_sorted_update y (node_args m ! i)
    then node_args m ! i else y \<cdot>vs id_subst)"
    using exists_subst_updates[OF exists_nonground, of "{x}" "\<lambda>_. node_args m ! i" id_subst]
    by blast

  then have \<gamma>_x: "x \<cdot>vs \<gamma> = node_args m ! i"
    using x sort
    by simp

  obtain \<gamma>' where
    \<gamma>': "\<And>y. y \<cdot>vs \<gamma>' = (if y \<in> {x} \<and> is_sorted_update y t' then t' else y \<cdot>vs id_subst)"
    using exists_subst_updates[OF exists_nonground, of "{x}" "\<lambda>_. t'" id_subst]
    by blast

  then have \<gamma>'_x: "x \<cdot>vs \<gamma>' = t'"
    using x sort t'_sort
    by simp

  have vars: "all_vars (Node m0) \<subseteq> {x}"
  proof
    fix y
    assume "y \<in> all_vars (Node m0)"

    then obtain t where t: "t \<in> set ((node_args m)[i := return x])" "y \<in> all_vars t"
      unfolding all_vars_Node to_set_node_args[of m0] m0
      by blast

    then show "y \<in> {x}"
      using set_update_subset_insert[of "node_args m" i "return x"] args_ground
        all_vars_return[OF vars_exist]
      by blast
  qed

  have map_ground: "map (\<lambda>t. t \<cdot>ts \<sigma>) (node_args m) = node_args m" for \<sigma>
    using args_ground
    by simp

  have "Node m0 \<cdot>ts \<gamma> = Node m"
  proof -

    have "m0 \<cdot>n \<gamma> = m"
      using node_eq_iff[of "m0 \<cdot>n \<gamma>" m] map_ground \<gamma>_x subst_return[OF vars_exist] i
      unfolding node_shape_subst node_args_subst m0 map_update
      by simp

    then show ?thesis
      by simp
  qed

  moreover have "Node m0 \<cdot>ts \<gamma>' = Node (node_update m i t')"
  proof -

    have "m0 \<cdot>n \<gamma>' = node_update m i t'"
      using node_eq_iff[of "m0 \<cdot>n \<gamma>'" "node_update m i t'"] map_ground \<gamma>'_x
        subst_return[OF vars_exist] i t'_sort
      unfolding node_shape_subst node_args_subst m0 map_update
      by simp

    then show ?thesis
      by simp
  qed

  moreover have
    "all_vars.view.class_of (Node m0 \<cdot>ts \<gamma>') = all_vars.view.class_of (Node m0 \<cdot>ts \<gamma>)"
  proof (rule all_vars.view.class_of_subst_cong[OF all_vars.view.exists_nonground_view])
    fix y
    assume "y \<in> all_vars (Node m0)"

    then have "y = x"
      using vars
      by blast

    then show "is_ground (y \<cdot>vs \<gamma>) \<and> is_sorted_update y (y \<cdot>vs \<gamma>)"
      using \<gamma>_x args_ground[of "node_args m ! i"] i x sort
      by auto
  next
    fix y
    assume "y \<in> all_vars (Node m0)"

    then have "y = x"
      using vars
      by blast

    then show "y \<cdot>vs \<gamma>' \<in> all_vars.view.class_of (y \<cdot>vs \<gamma>) \<and> is_sorted_update y (y \<cdot>vs \<gamma>')"
      using \<gamma>_x \<gamma>'_x x sort t' t'_sort
      by simp
  qed

  ultimately show ?thesis
    by simp
qed

text \<open>Nodes of a shape whose arguments are members of the classes of the arguments of a ground node
  have its class: the arguments are replaced one at a time.\<close>

lemma class_of_Node_eq:
  assumes
    ground: "is_ground (Node n)" and
    shape: "node_shape n' = node_shape n" and
    args: "list_all2 (\<lambda>t v. t \<in> v) (node_args n') (map all_vars.view.class_of (node_args n))"
  shows "all_vars.view.class_of (Node n') = all_vars.view.class_of (Node n)"
proof -

  have length: "length (node_args n') = length (node_args n)"
    using list_all2_lengthD[OF args]
    by simp

  have member: "node_args n' ! i \<in> all_vars.view.class_of (node_args n ! i)"
    if "i < length (node_args n)" for i
    using list_all2_nthD[OF args, of i] that length
    by simp

  have args_ground: "is_ground t" if "t \<in> set (node_args n)" for t
    using ground that
    unfolding all_vars_Node to_set_node_args
    by blast

  have args'_ground: "is_ground (node_args n' ! i)" if "i < length (node_args n)" for i
    using member[OF that] all_vars.view.in_class_of_iff
    by blast

  have
    "\<exists>m. node_shape m = node_shape n \<and>
      node_args m = take k (node_args n') @ drop k (node_args n) \<and>
      all_vars.view.class_of (Node m) = all_vars.view.class_of (Node n)"
    if "k \<le> length (node_args n)" for k
    using that
  proof (induction k)
    case 0

    show ?case
      by auto
  next
    case (Suc k)

    then obtain m where
      m: "node_shape m = node_shape n"
        "node_args m = take k (node_args n') @ drop k (node_args n)"
        "all_vars.view.class_of (Node m) = all_vars.view.class_of (Node n)"
      by auto

    have k: "k < length (node_args m)" "k < length (node_args n)"
      using Suc.prems length
      unfolding m(2)
      by simp_all

    have m_k: "node_args m ! k = node_args n ! k"
      using k length
      unfolding m(2) nth_append
      by simp

    have updated: "(node_args m)[k := node_args n' ! k] =
      take (Suc k) (node_args n') @ drop (Suc k) (node_args n)"
    proof -

      have "drop k (node_args n) = node_args n ! k # drop (Suc k) (node_args n)"
        using k(2)
        by (rule Cons_nth_drop_Suc[symmetric])

      moreover have "take (Suc k) (node_args n') = take k (node_args n') @ [node_args n' ! k]"
        using k(2) length take_Suc_conv_app_nth[of k "node_args n'"]
        by simp

      ultimately show ?thesis
        using k length list_update_append[of "take k (node_args n')"]
        unfolding m(2)
        by simp
    qed

    show ?case
    proof (cases "term_sort (node_args n ! k) = view_sort")
      case True

      have "is_ground t" if t: "t \<in> set (node_args m)" for t
      proof -

        consider "t \<in> set (take k (node_args n'))" | "t \<in> set (drop k (node_args n))"
          using t
          unfolding m(2)
          by auto

        then show ?thesis
        proof cases
          case 1

          then have "t \<in> set (node_args n')"
            by (rule in_set_takeD)

          then obtain i where "i < length (node_args n)" "t = node_args n' ! i"
            using length
            unfolding in_set_conv_nth
            by auto

          then show ?thesis
            using args'_ground
            by simp
        next
          case 2

          then show ?thesis
            by (rule args_ground[OF in_set_dropD])
        qed
      qed

      then have ground_m: "is_ground (Node m)"
        unfolding all_vars_Node to_set_node_args[of m]
        by blast

      have sort: "term_sort (node_args n' ! k) = term_sort (node_args m ! k)"
        using sort_if_in_class_of[OF member[OF k(2)]] m_k
        by simp

      show ?thesis
      proof (intro exI conjI)

        show "node_shape (node_update m k (node_args n' ! k)) = node_shape n"
          using k sort m(1)
          by simp

        show
          "node_args (node_update m k (node_args n' ! k)) =
            take (Suc k) (node_args n') @ drop (Suc k) (node_args n)"
          using k sort updated
          by simp

        show
          "all_vars.view.class_of (Node (node_update m k (node_args n' ! k))) =
            all_vars.view.class_of (Node n)"
          using class_of_node_update[OF ground_m k(1)] True member[OF k(2)] m_k m(3)
          by simp
      qed
    next
      case False

      have "node_args n' ! k = node_args n ! k"
        using member[OF k(2)] class_of_not_view_sort[OF args_ground False] k(2)
        by force

      then have "node_args m = take (Suc k) (node_args n') @ drop (Suc k) (node_args n)"
        using updated m_k list_update_id[of "node_args m" k]
        by simp

      then show ?thesis
        using m(1,3)
        by blast
    qed
  qed

  then obtain m where
    "node_shape m = node_shape n" "node_args m = node_args n'"
    "all_vars.view.class_of (Node m) = all_vars.view.class_of (Node n)"
    using length
    by force

  moreover have "m = n'"
    using calculation(1,2) shape node_eq_iff
    by simp

  ultimately show ?thesis
    by simp
qed

text \<open>The operation of the shape of a ground node takes the classes of its arguments to its class.\<close>

lemma class_operation_Node:
  assumes "is_ground (Node n)"
  shows
    "class_operation (node_shape n) (map all_vars.view.class_of (node_args n)) =
      all_vars.view.class_of (Node n)"
proof -

  define n' where
    "n' = (SOME n'. node_shape n' = node_shape n \<and>
      list_all2 (\<lambda>t v. t \<in> v) (node_args n') (map all_vars.view.class_of (node_args n)))"

  have "list_all2 (\<lambda>t v. t \<in> v) (node_args n) (map all_vars.view.class_of (node_args n))"
    unfolding list.rel_map
  proof (rule list.rel_refl_strong)
    fix t
    assume "t \<in> set (node_args n)"

    then have "is_ground t"
      using assms
      unfolding all_vars_Node to_set_node_args[of n]
      by blast

    then show "t \<in> all_vars.view.class_of t"
      using all_vars.view.in_class_of_iff
      by blast
  qed

  then have
    "\<exists>n'. node_shape n' = node_shape n \<and>
      list_all2 (\<lambda>t v. t \<in> v) (node_args n') (map all_vars.view.class_of (node_args n))"
    by blast

  then have
    "node_shape n' = node_shape n \<and>
      list_all2 (\<lambda>t v. t \<in> v) (node_args n') (map all_vars.view.class_of (node_args n))"
    unfolding n'_def
    by (rule someI_ex)

  then show ?thesis
    using class_of_Node_eq[OF assms]
    unfolding class_operation_def n'_def[symmetric]
    by blast
qed

text \<open>The value of a term in the algebra is its value in the class structure, when its variables
  have valid values: both are the class of its instance by representatives of the values.\<close>

lemma class_algebra_eval_eq:
  assumes valid: "\<And>x. x \<in> all_vars t \<Longrightarrow> all_vars.view.class_is_valid_value x (\<alpha> x)"
  shows "class_algebra.eval t \<alpha> = all_vars.view.class_eval t \<alpha>"
proof -

  obtain \<gamma> where \<gamma>: "\<And>x. x \<in> all_vars t \<Longrightarrow> x \<cdot>vs \<gamma> \<in> \<alpha> x"
    using all_vars.view.obtain_representatives[OF all_vars.view.exists_nonground_view _ valid]
    by blast

  have "class_algebra.eval s \<alpha> = all_vars.view.class_of (s \<cdot>ts \<gamma>) \<and> is_ground (s \<cdot>ts \<gamma>)"
    if "all_vars s \<subseteq> all_vars t" for s
    using that
  proof (induction s rule: term_induct)
    case (return x)

    then have x: "x \<in> all_vars t"
      using all_vars_return[OF vars_exist]
      by simp

    show ?case
      using
        all_vars.view.valid_class_member[OF all_vars.view.exists_nonground_view valid[OF x] \<gamma>[OF x]]
        subst_return[OF vars_exist] vars_exist
      by simp
  next
    case (Node n)

    have args: "class_algebra.eval s \<alpha> = all_vars.view.class_of (s \<cdot>ts \<gamma>) \<and> is_ground (s \<cdot>ts \<gamma>)"
      if s: "s \<in> set (node_args n)" for s
    proof (rule Node.IH)

      show "s \<in> node_to_set n"
        using s to_set_node_args
        by simp

      show "all_vars s \<subseteq> all_vars t"
        using Node.prems s
        unfolding all_vars_Node to_set_node_args[of n]
        by blast
    qed

    have ground: "is_ground (Node (n \<cdot>n \<gamma>))"
      using args
      unfolding all_vars_Node to_set_node_args[of "n \<cdot>n \<gamma>"] node_args_subst
      by auto

    have map_eq: "map (\<lambda>s. class_algebra.eval s \<alpha>) (node_args n) =
      map (\<lambda>s. all_vars.view.class_of (s \<cdot>ts \<gamma>)) (node_args n)"
      using args
      by simp

    have
      "class_algebra.eval (Node n) \<alpha> =
        class_operation (node_shape (n \<cdot>n \<gamma>)) (map all_vars.view.class_of (node_args (n \<cdot>n \<gamma>)))"
      unfolding class_algebra.eval_Node node_shape_subst node_args_subst map_map comp_def map_eq
      by (rule refl)

    then show ?case
      using class_operation_Node[OF ground] ground
      by simp
  qed

  then show ?thesis
    using all_vars.view.class_eval_eq[OF all_vars.view.exists_nonground_view valid \<gamma>]
    by simp
qed

lemma is_class_member_ground:
  assumes "is_class A" "t \<in> A"
  shows "is_ground t"
  using assms all_vars.view.in_class_of_iff
  unfolding is_class_def
  by meson

lemma is_class_member_class_of:
  assumes "is_class A" "t \<in> A"
  shows "A = all_vars.view.class_of t"
  using assms all_vars.view.class_of_eq_if_in
  unfolding is_class_def
  by blast

lemma not_view_sort_if_typed:
  assumes "\<V> \<turnstile> t : Inr \<tau>"
  shows "term_sort \<tau> \<noteq> view_sort"
  using welltyped_fits[OF assms] type_sort_less not_view_sort_if_less
  unfolding fits_def
  by auto

lemma binder_not_view_sort:
  assumes "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh" "Some y \<in> set xs"
  shows "var_sort y \<noteq> view_sort"
  using sig_binder_type_sort[OF assms] type_sort_less not_view_sort_if_less
  by fast

text \<open>The sort of a binder is the only sort that fits its type.\<close>

lemma sig_binder_sort:
  assumes
    "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh"
    "i < length xs"
    "xs ! i = Some y"
    "fits s (As ! i)"
  shows "s = var_sort y"
  using fits_unique[OF assms(4) sig_binder_fits[OF assms(1-3)]] .

text \<open>A class of a type expression is its singleton: a typed member of a class of the
  instance of a type is the instance.\<close>

lemma typed_in_class_of_eq:
  assumes "\<V> \<turnstile> t : Inr \<tau>" "\<tau> \<in> all_vars.view.class_of \<tau>'"
  shows "\<tau> = \<tau>'"
  using assms(2) not_view_sort_if_typed[OF assms(1)]
  unfolding all_vars.view.in_class_of_iff
  by meson

text \<open>The value of an expression, when its variables have the singleton classes of the ground
  expressions that a substitution gives, and are not viewable, is the class of its instance.\<close>

lemma class_algebra_eval_singletons:
  assumes
    "\<And>x. x \<in> all_vars A \<Longrightarrow>
      \<alpha> x = {x \<cdot>vs \<sigma>} \<and> is_ground (x \<cdot>vs \<sigma>) \<and> var_sort x \<noteq> view_sort"
  shows "class_algebra.eval A \<alpha> = all_vars.view.class_of (A \<cdot>ts \<sigma>)"
proof -

  have valid: "all_vars.view.class_is_valid_value x (\<alpha> x)" if "x \<in> all_vars A" for x
    using assms[OF that] is_valid_update_apply_subst[OF exists_nonground, of x \<sigma>]
      class_of_not_view_sort[of "x \<cdot>vs \<sigma>"]
    unfolding all_vars.view.class_is_valid_value_def
    by auto

  have "class_algebra.eval A \<alpha> = all_vars.view.class_eval A \<alpha>"
    using valid
    by (rule class_algebra_eval_eq)

  also have "\<dots> = all_vars.view.class_of (A \<cdot>ts \<sigma>)"
    using all_vars.view.class_eval_eq[OF all_vars.view.exists_nonground_view valid] assms
    by blast

  finally show ?thesis .
qed

text \<open>The operations respect the signature: for arguments of the argument types, a node of the
  shape exists, and its class is a value of the result type.\<close>

sublocale_ext class_algebra: sorted_free_term_algebra where
  sig = "shaped_sig (pi_sig \<F> decl)" and operation = class_operation and
  elements = class_elements and const_elements = class_const_elements
proof unfold_locales
  fix sh xs As B vs \<alpha>
  assume
    sig: "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh" and
    binders: "list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs" and
    args: "list_all2 (\<lambda>A v. v \<in> class_algebra.type_elements A \<alpha>) As vs"

  have length: "length xs = length As" "length vs = length As"
    using list_all2_lengthD[OF binders] list_all2_lengthD[OF args]
    by simp_all

  have binder_value: "\<alpha> y = vs ! i" if "i < length As" "xs ! i = Some y" for i y
    using list_all2_nthD[OF binders, of i] that length
    by simp

  have arg_value: "vs ! i \<in> class_algebra.type_elements (As ! i) \<alpha>" if "i < length As" for i
    using list_all2_nthD[OF args, of i] that length
    by blast

  have is_class: "is_class (vs ! i)" if "i < length As" for i
  proof (cases "As ! i")
    case (Inl c)

    show ?thesis
      using arg_value[OF that]
      unfolding Inl class_algebra.type_elements_Inl class_const_elements_def
      by blast
  next
    case (Inr A)

    show ?thesis
      using arg_value[OF that]
      unfolding Inr class_algebra.type_elements_Inr class_elements_def
      by blast
  qed

  define Y where "Y = \<Union> (set_option ` set xs)"

  define f where "f y = the_elem (\<alpha> y)" for y

  obtain \<sigma> where
    \<sigma>: "\<And>x. x \<cdot>vs \<sigma> = (if x \<in> Y \<and> var_sort x = term_sort (f x) then f x else x \<cdot>vs id_subst)"
    using exists_subst_updates[OF exists_nonground, of Y f id_subst]
    unfolding Y_def
    by blast

  text \<open>By induction on the positions: a binder has the singleton class of its instance, and a value
  has a member of the instance of its type.\<close>

  have claim:
    "(\<forall>y. xs ! i = Some y \<longrightarrow> \<alpha> y = {y \<cdot>vs \<sigma>} \<and> is_ground (y \<cdot>vs \<sigma>)) \<and>
      (\<exists>t \<in> vs ! i. \<exists>\<V>. \<V> \<turnstile> t : As ! i \<cdot>\<tau> \<sigma>)"
    if "i < length As" for i
    using that
  proof (induction i rule: less_induct)
    case (less i)

    have earlier: "\<alpha> x = {x \<cdot>vs \<sigma>} \<and> is_ground (x \<cdot>vs \<sigma>) \<and> var_sort x \<noteq> view_sort"
      if "x \<in> type.vars (As ! i)" for x
    proof -

      have "x \<in> \<Union> (set_option ` set (take i xs))"
        using sig_arg_vars[OF sig less.prems] that
        by blast

      then obtain j where j: "j < i" "xs ! j = Some x"
        using less.prems length
        unfolding set_conv_nth
        by force

      have "Some x \<in> set xs"
        using j less.prems length nth_mem[of j xs]
        by simp

      then show ?thesis
        using less.IH[of j] j less.prems binder_not_view_sort[OF sig]
        by force
    qed

    have typed: "\<exists>t \<in> vs ! i. \<exists>\<V>. \<V> \<turnstile> t : As ! i \<cdot>\<tau> \<sigma>"
    proof (cases "As ! i")
      case (Inl c)

      show ?thesis
        using arg_value[OF less.prems]
        unfolding Inl class_algebra.type_elements_Inl class_const_elements_def
        by auto
    next
      case (Inr A)

      have "\<And>x. x \<in> all_vars A \<Longrightarrow> \<alpha> x = {x \<cdot>vs \<sigma>} \<and> is_ground (x \<cdot>vs \<sigma>) \<and> var_sort x \<noteq> view_sort"
        using earlier
        unfolding Inr
        by force

      then have eval: "class_algebra.eval A \<alpha> = all_vars.view.class_of (A \<cdot>ts \<sigma>)"
        by (rule class_algebra_eval_singletons)

      obtain t \<tau> \<V> where
        "t \<in> vs ! i" "\<tau> \<in> all_vars.view.class_of (A \<cdot>ts \<sigma>)" "\<V> \<turnstile> t : Inr \<tau>"
        using arg_value[OF less.prems]
        unfolding Inr class_algebra.type_elements_Inr eval class_elements_def
        by blast

      then show ?thesis
        using typed_in_class_of_eq Inr
        by force
    qed

    moreover have "\<alpha> y = {y \<cdot>vs \<sigma>} \<and> is_ground (y \<cdot>vs \<sigma>)" if y: "xs ! i = Some y" for y
    proof -

      obtain t \<V> where t: "t \<in> vs ! i" "\<V> \<turnstile> t : As ! i \<cdot>\<tau> \<sigma>"
        using typed
        by blast

      have sort: "term_sort t = var_sort y"
        using sig_binder_sort[OF sig _ y] welltyped_fits[OF t(2)] less.prems length
        by force

      have y_in: "Some y \<in> set xs"
        using y less.prems length nth_mem[of i xs]
        by presburger

      have "y \<in> Y"
        using y_in
        unfolding Y_def
        by blast

      have ground: "is_ground t"
        by (rule is_class_member_ground[OF is_class[OF less.prems] t(1)])

      have "vs ! i = all_vars.view.class_of t"
        by (rule is_class_member_class_of[OF is_class[OF less.prems] t(1)])

      also have "\<dots> = {t}"
        using class_of_not_view_sort[OF ground] binder_not_view_sort[OF sig y_in] sort
        by argo

      finally have "\<alpha> y = {t}"
        using binder_value[OF less.prems y]
        by simp

      then show ?thesis
        using \<sigma>[of y] sort \<open>y \<in> Y\<close> ground
        unfolding f_def
        by auto
    qed

    ultimately show ?case
      by blast
  qed

  define ts where
    "ts = map (\<lambda>i. SOME t. t \<in> vs ! i \<and> (\<exists>\<V>. \<V> \<turnstile> t : As ! i \<cdot>\<tau> \<sigma>)) [0..<length As]"

  have ts_length: "length ts = length As"
    unfolding ts_def
    by simp

  have ts: "ts ! i \<in> vs ! i \<and> (\<exists>\<V>. \<V> \<turnstile> ts ! i : As ! i \<cdot>\<tau> \<sigma>)" if "i < length As" for i
    using claim[OF that] someI_ex[of "\<lambda>t. t \<in> vs ! i \<and> (\<exists>\<V>. \<V> \<turnstile> t : As ! i \<cdot>\<tau> \<sigma>)"] that
    unfolding ts_def
    by auto

  have ts_ground: "is_ground (ts ! i)" if "i < length As" for i
    using is_class_member_ground[OF is_class[OF that]] ts[OF that]
    by blast

  have vs: "vs = map all_vars.view.class_of ts"
  proof (rule nth_equalityI)

    show "length vs = length (map all_vars.view.class_of ts)"
      using ts_length length
      by simp
  next
    fix i
    assume "i < length vs"

    then show "vs ! i = map all_vars.view.class_of ts ! i"
      using is_class_member_class_of[OF is_class] ts ts_length length
      by simp
  qed

  have binders_ts: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>vs \<sigma> = t) x) xs ts"
  proof (rule list_all2_all_nthI)

    show "length xs = length ts"
      using ts_length length
      by simp
  next
    fix i
    assume i: "i < length xs"

    show "pred_option (\<lambda>y. y \<cdot>vs \<sigma> = ts ! i) (xs ! i)"
    proof (cases "xs ! i")
      case None

      then show ?thesis
        by simp
    next
      case (Some y)

      then show ?thesis
        using claim[of i] binder_value[of i y] ts[of i] i length
        by simp
    qed
  qed

  have typed_ts: "list_all2 (welltyped \<V>) ts (map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As)" for \<V>
  proof (rule list_all2_all_nthI)

    show "length ts = length (map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As)"
      using ts_length
      by simp
  next
    fix i
    assume i: "i < length ts"

    then have i_As: "i < length As"
      using ts_length
      by simp

    then obtain \<V>' where typed: "\<V>' \<turnstile> ts ! i : As ! i \<cdot>\<tau> \<sigma>"
      using ts
      by blast

    show "\<V> \<turnstile> ts ! i : map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As ! i"
      using welltyped_if_is_ground[OF typed ts_ground[OF i_As]] i_As
      by simp
  qed

  have "list_all2 (\<lambda>t A. fits (term_sort t) A) ts As"
  proof (rule list.rel_mono_strong)

    show "list_all2 (\<lambda>t A. \<V> \<turnstile> t : A \<cdot>\<tau> \<sigma>) ts As" for \<V>
      using typed_ts
      unfolding list.rel_map .
  next
    fix t A
    assume "\<V> \<turnstile> t : A \<cdot>\<tau> \<sigma>"

    then show "fits (term_sort t) A"
      using welltyped_fits
      by force
  qed

  then obtain n where n: "node_shape n = sh" "node_args n = ts"
    using sig_node[OF sig]
    by blast

  have ground_n: "is_ground (Node n)"
    unfolding is_ground_Node
  proof (rule ballI)
    fix t
    assume "t \<in> node_to_set n"

    then obtain i where "i < length As" "t = ts ! i"
      using ts_length
      unfolding to_set_node_args n in_set_conv_nth
      by auto

    then show "is_ground t"
      using ts_ground
      by simp
  qed

  have typed_n: "\<V> \<turnstile> Node n : B \<cdot>\<tau> \<sigma>" for \<V>
    using sig binders_ts typed_ts
    unfolding welltyped_Node_iff declares_def n
    by fast

  have operation: "class_operation sh vs = all_vars.view.class_of (Node n)"
    using class_operation_Node[OF ground_n]
    unfolding n vs .

  have in_class: "Node n \<in> all_vars.view.class_of (Node n)"
    using ground_n all_vars.view.in_class_of_iff
    by blast

  have is_class_n: "is_class (all_vars.view.class_of (Node n))"
    using ground_n
    unfolding is_class_def
    by blast

  show "class_operation sh vs \<in> class_algebra.type_elements B \<alpha>"
  proof (cases B)
    case (Inl c)

    show ?thesis
      using is_class_n in_class typed_n
      unfolding Inl class_algebra.type_elements_Inl operation class_const_elements_def
      by auto
  next
    case (Inr B')

    have "\<alpha> x = {x \<cdot>vs \<sigma>} \<and> is_ground (x \<cdot>vs \<sigma>) \<and> var_sort x \<noteq> view_sort" if "x \<in> all_vars B'"
      for x
    proof -

      have x: "Some x \<in> set xs"
        using sig_result_vars[OF sig] that
        unfolding Inr
        by auto

      then obtain i where "i < length xs" "xs ! i = Some x"
        unfolding in_set_conv_nth
        by blast

      then show ?thesis
        using claim[of i] length binder_not_view_sort[OF sig x]
        by simp
    qed

    then have eval: "class_algebra.eval B' \<alpha> = all_vars.view.class_of (B' \<cdot>ts \<sigma>)"
      by (rule class_algebra_eval_singletons)

    have "is_ground (B' \<cdot>ts \<sigma>)"
      using type_is_ground_if_is_ground[OF typed_n ground_n]
      unfolding Inr
      by simp

    then have "B' \<cdot>ts \<sigma> \<in> all_vars.view.class_of (B' \<cdot>ts \<sigma>)"
      using all_vars.view.in_class_of_iff
      by blast

    moreover have "\<V> \<turnstile> Node n : Inr (B' \<cdot>ts \<sigma>)" for \<V>
      using typed_n
      unfolding Inr
      by simp

    ultimately show ?thesis
      using is_class_n in_class
      unfolding Inr class_algebra.type_elements_Inr operation eval class_elements_def
      by blast
  qed
qed

text \<open>A class is a value of a type in the algebra if and only if it has the type in the class
  structure, when the variables of the type have valid values.\<close>

lemma class_algebra_type_elements_iff:
  assumes
    A: "is_class A" and
    \<alpha>: "\<And>x. x \<in> type.vars \<tau> \<Longrightarrow> all_vars.view.class_is_valid_value x (\<alpha> x)"
  shows "A \<in> class_algebra.type_elements \<tau> \<alpha> \<longleftrightarrow> all_vars.view.class_has_type \<alpha> A \<tau>"
proof (cases \<tau>)
  case (Inl c)

  show ?thesis
    using A
    unfolding Inl all_vars.view.class_has_type_def class_const_elements_def
      class_algebra.type_elements_Inl
    by simp
next
  case (Inr \<tau>')

  have \<alpha>': "all_vars.view.class_is_valid_value x (\<alpha> x)" if "x \<in> all_vars \<tau>'" for x
    using \<alpha> that
    unfolding Inr
    by simp

  obtain \<gamma> where \<gamma>: "\<And>x. x \<in> all_vars \<tau>' \<Longrightarrow> x \<cdot>vs \<gamma> \<in> \<alpha> x"
    using all_vars.view.obtain_representatives[OF all_vars.view.exists_nonground_view _ \<alpha>']
    by blast

  have eval: "class_algebra.eval \<tau>' \<alpha> = all_vars.view.class_of (\<tau>' \<cdot>ts \<gamma>)"
    using class_algebra_eval_eq[OF \<alpha>']
      all_vars.view.class_eval_eq[OF all_vars.view.exists_nonground_view \<alpha>' \<gamma>]
    by simp

  show ?thesis
  proof
    assume "A \<in> class_algebra.type_elements \<tau> \<alpha>"

    then obtain t \<tau>\<^sub>0 \<V> where t: "t \<in> A" "\<tau>\<^sub>0 \<in> all_vars.view.class_of (\<tau>' \<cdot>ts \<gamma>)" "\<V> \<turnstile> t : Inr \<tau>\<^sub>0"
      unfolding Inr class_algebra.type_elements_Inr eval class_elements_def
      by blast

    have "\<tau>\<^sub>0 = \<tau>' \<cdot>ts \<gamma>"
      by (rule typed_in_class_of_eq[OF t(3) t(2)])

    then show "all_vars.view.class_has_type \<alpha> A \<tau>"
      using t \<gamma>
      unfolding Inr all_vars.view.class_has_type_def
      by auto
  next
    assume "all_vars.view.class_has_type \<alpha> A \<tau>"

    then obtain t \<gamma>' \<V> where
      t: "t \<in> A" and
      \<gamma>': "\<And>x. x \<in> all_vars \<tau>' \<Longrightarrow> x \<cdot>vs \<gamma>' \<in> \<alpha> x" and
      typed: "\<V> \<turnstile> t : Inr (\<tau>' \<cdot>ts \<gamma>')"
      unfolding Inr all_vars.view.class_has_type_def
      by auto

    have "\<tau>' \<cdot>ts \<gamma>' \<in> class_algebra.eval \<tau>' \<alpha>"
      using all_vars.view.in_class_eval[OF all_vars.view.exists_nonground_view \<alpha>' \<gamma>']
        class_algebra_eval_eq[OF \<alpha>']
      by simp

    then show "A \<in> class_algebra.type_elements \<tau> \<alpha>"
      using A t typed
      unfolding Inr class_algebra.type_elements_Inr class_elements_def
      by blast
  qed
qed

lemma is_class_if_type_element:
  assumes "A \<in> class_algebra.type_elements \<tau> \<alpha>"
  shows "is_class A"
proof (cases \<tau>)
  case (Inl c)

  show ?thesis
    using assms
    unfolding Inl class_algebra.type_elements_Inl class_const_elements_def
    by simp
next
  case (Inr \<tau>')

  show ?thesis
    using assms
    unfolding Inr class_algebra.type_elements_Inr class_elements_def
    by simp
qed

text \<open>A value of the type of a variable in the algebra is a valid value of the variable in the
  class structure, when the variables of the type have valid values: a member of the value has an
  instance of the type, so it has the sort of the variable.\<close>

lemma class_is_valid_value_if_type_element:
  assumes
    x: "\<V> \<turnstile> x \<cdot>vs id_subst : \<tau>" and
    \<alpha>: "\<And>y. y \<in> type.vars \<tau> \<Longrightarrow> all_vars.view.class_is_valid_value y (\<alpha> y)" and
    A: "A \<in> class_algebra.type_elements \<tau> \<alpha>"
  shows "all_vars.view.class_is_valid_value x A"
proof -

  have A_class: "is_class A"
    using A
    by (rule is_class_if_type_element)

  obtain t \<gamma> \<V>' where t: "t \<in> A" and typed: "\<V>' \<turnstile> t : \<tau> \<cdot>\<tau> \<gamma>"
    using class_algebra_type_elements_iff[OF A_class \<alpha>] A
    unfolding all_vars.view.class_has_type_def
    by blast

  have "term_sort t = var_sort x"
    using welltyped_fits[OF typed] welltyped_fits[OF x] fits_unique
    unfolding fits_type_subst apply_subst_id_subst[OF vars_exist] sort_return[OF vars_exist]
    by blast

  then show ?thesis
    using is_class_member_ground[OF A_class t] is_class_member_class_of[OF A_class t]
    unfolding all_vars.view.class_is_valid_value_def
    by fastforce
qed

text \<open>The algebra agrees with the class structure (\<^locale>\<open>typed_evaluation_agreement\<close>): the
  operations evaluate an expression as the classes do, and a typed valuation of the algebra on the
  dependencies of variables with types is a typed valuation of the class structure. By induction
  along the dependencies of a variable, the variables of the type of a variable have valid values
  first.\<close>

sublocale_ext class_algebra: typed_evaluation_agreement
  via
    class_algebra: typed_valuation \<mapsto> typed_valuation,
    all_vars.view.class: typed_valuation \<mapsto> other: typed_valuation
proof unfold_locales
  fix X \<V> \<alpha>
  assume
    env: "welltyped_env_on X \<V>" and
    \<alpha>: "class_algebra.typed_valuation_on (dependency_closure \<V> X) \<V> \<alpha>"

  have type_element: "\<alpha> x \<in> class_algebra.type_elements \<tau> \<alpha>"
    if "x \<in> dependency_closure \<V> X" "\<V> \<turnstile> x \<cdot>vs id_subst : \<tau>" for x \<tau>
    using \<alpha> that
    unfolding class_algebra.typed_valuation_on_def class_algebra.has_type_def
    by blast

  have type_vars_closure: "y \<in> dependency_closure \<V> X"
    if "x \<in> dependency_closure \<V> X" "\<V> \<turnstile> x \<cdot>vs id_subst : \<tau>" "y \<in> type.vars \<tau>" for x y \<tau>
    using dependency_closure_closed that
    unfolding depends_on_def
    by blast

  have valid: "all_vars.view.class_is_valid_value x (\<alpha> x)" if x: "x \<in> dependency_closure \<V> X" for x
  proof -

    define C where "C = dependency_closure \<V> {x}"

    have finite_C: "finite C"
      unfolding C_def
      using finite_dependency_closure[of "{x}"]
      by blast

    have C_subset: "C \<subseteq> dependency_closure \<V> X"
      unfolding C_def
      using dependency_closure_mono[of "{x}" "dependency_closure \<V> X" \<V>] x
      by simp

    have "all_vars.view.class_is_valid_value y (\<alpha> y)" if "y \<in> C" for y
      using that
    proof (induction y rule: wf_induct_rule[OF wf_dependencies[OF finite_C, of \<V>]])
      case (1 y)

      have y: "y \<in> dependency_closure \<V> X"
        using "1.prems" C_subset
        by blast

      obtain \<tau> where \<tau>: "\<V> \<turnstile> y \<cdot>vs id_subst : \<tau>"
        using env y
        by fast

      show ?case
      proof (rule class_is_valid_value_if_type_element[OF \<tau> _ type_element[OF y \<tau>]])
        fix z
        assume z: "z \<in> type.vars \<tau>"

        then have "z \<in> C"
          using dependency_closure_closed[of y \<V> "{x}" z] "1.prems" \<tau>
          unfolding C_def depends_on_def
          by blast

        then show "all_vars.view.class_is_valid_value z (\<alpha> z)"
          using "1.IH" "1.prems" \<tau> z
          unfolding depends_on_def
          by blast
      qed
    qed

    then show ?thesis
      using subset_dependency_closure
      unfolding C_def
      by blast
  qed

  show "all_vars.view.class.typed_valuation_on (dependency_closure \<V> X) \<V> \<alpha>"
    unfolding all_vars.view.class.typed_valuation_on_def
  proof (intro ballI conjI allI impI)
    fix x \<tau>
    assume x: "x \<in> dependency_closure \<V> X" and \<tau>: "\<V> \<turnstile> x \<cdot>vs id_subst : \<tau>"

    show "all_vars.view.class_has_type \<alpha> (\<alpha> x) \<tau>"
      using class_algebra_type_elements_iff[OF is_class_if_type_element[OF type_element[OF x \<tau>]]]
        valid type_vars_closure[OF x \<tau>] type_element[OF x \<tau>]
      by blast
  next
    fix x
    assume "x \<in> dependency_closure \<V> X"

    then show "all_vars.view.class_is_valid_value x (\<alpha> x)"
      by (rule valid)
  qed
next
  fix e \<alpha>
  assume "\<And>x. x \<in> all_vars e \<Longrightarrow> all_vars.view.class_is_valid_value x (\<alpha> x)"

  then show "class_algebra.eval e \<alpha> = all_vars.view.class_eval e \<alpha>"
    by (rule class_algebra_eval_eq)
qed

text \<open>The algebra has non-empty types, as the class structure has them.\<close>

lemma class_algebra_nonempty_types: class_algebra.nonempty_types
proof (rule class_algebra.nonempty_typesI)
  fix \<V> x \<tau> \<alpha>
  assume
    x: "\<V> \<turnstile> x \<cdot>vs id_subst : \<tau>" and
    \<alpha>: "class_algebra.typed_valuation_on (dependency_closure \<V> (type.vars \<tau>)) \<V> \<alpha>"

  have env: "welltyped_env_on (type.vars \<tau>) \<V>"
    using
      all_vars.view.base.type_vars_subset_dependency_closure[OF exists_nonground x]
      welltyped_env_on_if_welltyped[OF x]
    by (rule welltyped_env_on_subset)

  have class_\<alpha>: "all_vars.view.class.typed_valuation_on (dependency_closure \<V> (type.vars \<tau>)) \<V> \<alpha>"
    using env \<alpha>
    by (rule class_algebra.typed_valuation_on_other)

  obtain a where a: "all_vars.view.class_is_valid_value x a" "all_vars.view.class_has_type \<alpha> a \<tau>"
    using all_vars.view.class_nonempty_types[OF all_vars.view.exists_nonground_view] x class_\<alpha>
    unfolding all_vars.view.class.nonempty_types_def
    by blast

  have "is_class a"
    using a(1)
    unfolding is_class_def all_vars.view.class_is_valid_value_def
    by fast

  moreover have "all_vars.view.class_is_valid_value y (\<alpha> y)" if "y \<in> type.vars \<tau>" for y
    using class_\<alpha> subset_dependency_closure that
    unfolding all_vars.view.class.typed_valuation_on_def
    by blast

  ultimately show "\<exists>a. class_algebra.is_valid_value x a \<and> class_algebra.has_type \<alpha> a \<tau>"
    using class_algebra_type_elements_iff a(2)
    unfolding class_algebra.is_valid_value_def class_algebra.has_type_def
    by blast
qed

end

end
