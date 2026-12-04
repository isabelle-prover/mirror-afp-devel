theory Rigid_Sorted_Free_Term
  imports
    Sorted_Free_Term
    "HOL-Library.Multiset"
begin


section \<open>Rigid sorted free terms\<close>

text \<open>An indexed free term over a rigid node layer. Substituting into a node keeps its shape, and
  the children of the substituted node are the substituted children. Unification and the positional
  vocabulary build on this locale.\<close>

locale rigid_sorted_free_term =
  sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst +
  rigid_node_functor where
    map_node = map_node and term_sort = term_sort and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

lemma node_shape_subst [simp]: "node_shape (n \<cdot>n \<sigma>) = node_shape n"
  using sort_subst
  by (rule node_shape_map)

lemma node_args_subst [simp]: "node_args (n \<cdot>n \<sigma>) = map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n)"
  using sort_subst
  by (rule node_args_map)

definition term_args :: "'t \<Rightarrow> 't list" where
  "term_args t = (case out t of Inl _ \<Rightarrow> [] | Inr n \<Rightarrow> node_args n)"

lemma term_args_Node [simp]: "term_args (Node n) = node_args n"
  unfolding term_args_def
  by simp

lemma term_args_return [simp]: "vars_exist \<Longrightarrow> term_args (return x) = []"
  unfolding term_args_def
  by simp

lemma term_args_lengthE:
  assumes "i < length (term_args t)"
  obtains n where "t = Node n" and "term_args t = node_args n"
  using assms
  by (cases t rule: term_cases) auto

lemma term_args_child:
  assumes "t' \<in> set (term_args t)"
  shows "(t', t) \<in> child"
  using assms
  by (cases t rule: term_cases) (auto simp: to_set_node_args)


subsection \<open>Structural recursion in polynomial form\<close>

text \<open>In the polynomial form of \<open>F\<close> (see @{locale rigid_node_functor}) an algebra on a carrier \<open>'b\<close>
  is a map \<open>alg s bs\<close> that combines the results \<open>bs\<close> for the arguments of a node of shape \<open>s\<close>. Such
  an algebra only looks at the children of a node, so @{const term_rec} solves its recursion
  equation along \<open>out\<close>, and the solution is unique (\<open>term_recursion\<close>). \<open>term_fold\<close> is defined as
  this solution rather than as an instance of @{const term_rec}, so that it does not depend on
  \<open>node_to_set\<close>, which the simplifier rewrites in this locale. \<open>term_initial\<close> is the universal
  property of the free algebra over the variables.\<close>

lemma term_recursion:
  "\<exists>!f. \<forall>t. f t =
    (case out t of
      Inl x \<Rightarrow> v x
    | Inr n \<Rightarrow> alg (node_shape n) (map f (node_args n)))"
proof (intro ex1I allI)
  fix t

  have map_cut:
    "map (Wfrec.cut (term_rec v (\<lambda>n h. alg (node_shape n) (map h (node_args n)))) child t)
      (node_args n) =
      map (term_rec v (\<lambda>n h. alg (node_shape n) (map h (node_args n)))) (node_args n)"
    if "out t = Inr n" for n
  proof -

    have t: "t = Node n"
      using that out_inverse[of t]
      by simp

    show ?thesis
      unfolding t cut_child_Node
      by (simp add: to_set_node_args cong: map_cong)
  qed

  show
    "term_rec v (\<lambda>n h. alg (node_shape n) (map h (node_args n))) t =
      (case out t of
        Inl x \<Rightarrow> v x
      | Inr n \<Rightarrow> alg (node_shape n)
          (map (term_rec v (\<lambda>n h. alg (node_shape n) (map h (node_args n)))) (node_args n)))"
  proof (cases "out t")
    case (Inl x)

    then show ?thesis
      unfolding term_rec_unfold[of v _ t]
      by simp
  next
    case (Inr n)

    show ?thesis
      unfolding term_rec_unfold[of v _ t] Inr sum.case map_cut[OF Inr] ..
  qed
next
  fix f
  assume f:
    "\<forall>t. f t =
      (case out t of
        Inl x \<Rightarrow> v x
      | Inr n \<Rightarrow> alg (node_shape n) (map f (node_args n)))"

  show "f = term_rec v (\<lambda>n h. alg (node_shape n) (map h (node_args n)))"
  proof (rule term_rec_unique)
    fix t

    have map_cut: "map (Wfrec.cut f child t) (node_args n) = map f (node_args n)"
      if "out t = Inr n" for n
    proof -

      have t: "t = Node n"
        using that out_inverse[of t]
        by simp

      show ?thesis
        unfolding t cut_child_Node
        by (simp add: to_set_node_args cong: map_cong)
    qed

    show
      "f t =
        (case out t of
          Inl x \<Rightarrow> v x
        | Inr n \<Rightarrow> alg (node_shape n) (map (Wfrec.cut f child t) (node_args n)))"
      by (auto simp: f map_cut split: sum.splits)
  qed
qed

definition term_fold :: "('v \<Rightarrow> 'b) \<Rightarrow> ('shape \<Rightarrow> 'b list \<Rightarrow> 'b) \<Rightarrow> 't \<Rightarrow> 'b" where
  "term_fold v alg =
    (THE f. \<forall>t. f t =
      (case out t of
        Inl x \<Rightarrow> v x
      | Inr n \<Rightarrow> alg (node_shape n) (map f (node_args n))))"

lemma term_fold_unfold:
  "term_fold v alg t =
    (case out t of
      Inl x \<Rightarrow> v x
    | Inr n \<Rightarrow> alg (node_shape n) (map (term_fold v alg) (node_args n)))"
  using theI'[OF term_recursion[of v alg]]
  unfolding term_fold_def
  by blast

lemma term_fold_return [simp]:
  assumes vars_exist
  shows "term_fold v alg (return x) = v x"
  using assms term_fold_unfold[of v alg "return x"]
  by simp

lemma term_fold_Node [simp]:
  "term_fold v alg (Node n) = alg (node_shape n) (map (term_fold v alg) (node_args n))"
  using term_fold_unfold[of v alg "Node n"]
  by simp

lemma term_fold_unique:
  assumes
    "\<And>t. f t =
      (case out t of
        Inl x \<Rightarrow> v x
      | Inr n \<Rightarrow> alg (node_shape n) (map f (node_args n)))"
  shows "f = term_fold v alg"
  unfolding term_fold_def
  by (rule the1_equality[OF term_recursion, symmetric]) (use assms in blast)

lemma expr_initial:
  "\<exists>!f. (vars_exist \<longrightarrow> (\<forall>x. f (return x) = v x)) \<and>
    (\<forall>n. f (Node n) = alg (node_shape n) (map f (node_args n)))"
proof (rule ex1I)

  show
    "(vars_exist \<longrightarrow> (\<forall>x. term_fold v alg (return x) = v x)) \<and>
      (\<forall>n. term_fold v alg (Node n) = alg (node_shape n) (map (term_fold v alg) (node_args n)))"
    by simp
next
  fix f
  assume f: "(vars_exist \<longrightarrow> (\<forall>x. f (return x) = v x)) \<and>
    (\<forall>n. f (Node n) = alg (node_shape n) (map f (node_args n)))"

  show "f = term_fold v alg"
  proof (rule term_fold_unique)
    fix t

    show
      "f t =
        (case out t of
          Inl x \<Rightarrow> v x
        | Inr n \<Rightarrow> alg (node_shape n) (map f (node_args n)))"
    proof (cases "out t")
      case (Inl x)

      then have t: "t = return x"
        using out_inverse[of t]
        by simp

      have vars_exist
        using Inl
        by blast

      then show ?thesis
        using f Inl
        unfolding t
        by simp
    next
      case (Inr n)

      then have t: "t = Node n"
        using out_inverse[of t]
        by simp

      show ?thesis
        using f Inr
        unfolding t
        by simp
    qed
  qed
qed


subsection \<open>Variables with multiplicities\<close>

text \<open>The multiset of the variables of an expression counts each occurrence. It is the polynomial
  fold that sums the multisets of the arguments.\<close>

definition vars_ms :: "'t \<Rightarrow> 'v multiset" where
  "vars_ms = term_fold (\<lambda>x. {#x#}) (\<lambda>_. sum_list)"

lemma vars_ms_return [simp]: "vars_exist \<Longrightarrow> vars_ms (return x) = {#x#}"
  unfolding vars_ms_def
  by simp

lemma vars_ms_Node [simp]: "vars_ms (Node n) = sum_list (map vars_ms (node_args n))"
  unfolding vars_ms_def
  by simp

lemma vars_ms_arg_subseteq:
  assumes "t \<in> set (node_args n)"
  shows "vars_ms t \<subseteq># vars_ms (Node n)"
proof -

  obtain ts ts' where "node_args n = ts @ t # ts'"
    using assms split_list
    by metis

  then have
    "vars_ms (Node n) = vars_ms t + (sum_list (map vars_ms ts) + sum_list (map vars_ms ts'))"
    by (simp add: ac_simps)

  then show ?thesis
    by simp
qed

lemma set_mset_vars_ms [simp]: "set_mset (vars_ms t) = all_vars t"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    using all_vars_return
    by simp
next
  case (Node n)

  then show ?case
    unfolding all_vars_Node
    by (simp add: to_set_node_args[of n])
qed

lemma vars_ms_empty_iff [simp]: "vars_ms t = {#} \<longleftrightarrow> is_ground t"
  unfolding set_mset_eq_empty_iff[symmetric]
  by simp

lemma sum_mset_image_mset_sum_list:
  "\<Sum>\<^sub># (image_mset f (sum_list Ms)) = sum_list (map (\<lambda>M. \<Sum>\<^sub># (image_mset f M)) Ms)"
  by (induction Ms) simp_all

lemma vars_ms_subst:
  "vars_ms (t \<cdot>t \<sigma>) = \<Sum>\<^sub># (image_mset (\<lambda>x. vars_ms (x \<cdot>v \<sigma>)) (vars_ms t))"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by (simp add: subst_return)
next
  case (Node n)

  then show ?case
    by (simp add: sum_mset_image_mset_sum_list to_set_node_args[of n] comp_def cong: map_cong)
qed

lemma vars_ms_subst_mono:
  assumes "vars_ms t \<subseteq># vars_ms t'"
  shows "vars_ms (t \<cdot>t \<sigma>) \<subseteq># vars_ms (t' \<cdot>t \<sigma>)"
proof -

  obtain M where "vars_ms t' = vars_ms t + M"
    using assms
    unfolding mset_subset_eq_exists_conv
    by blast

  then show ?thesis
    unfolding vars_ms_subst
    by simp
qed

end

end
