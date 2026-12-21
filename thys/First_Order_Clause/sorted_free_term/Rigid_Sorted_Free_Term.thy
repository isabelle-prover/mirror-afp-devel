theory Rigid_Sorted_Free_Term
  imports
    Sorted_Free_Term
    Monoid_Action.Multiset_Extra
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

definition term_size :: "'t \<Rightarrow> nat" where
  "term_size = term_fold (\<lambda>_. 1) (\<lambda>_ sizes. 2 + sum_list sizes)"

lemma term_size_return [simp]: "vars_exist \<Longrightarrow> term_size (return x) = 1"
  unfolding term_size_def
  by simp

lemma term_size_Node [simp]: "term_size (Node n) = 2 + sum_list (map term_size (node_args n))"
  unfolding term_size_def
  by simp

lemma one_le_term_size: "1 \<le> term_size t"
  by (cases t rule: term_cases) simp_all

text \<open>Only variables have size one.\<close>

lemma term_size_eq_one_imp_return:
  assumes "term_size t = 1"
  obtains x where "t = return x" and vars_exist
  using assms
  by (cases t rule: term_cases) simp_all

lemma size_vars_ms_le_term_size: "size (vars_ms t) \<le> term_size t"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by simp
next
  case (Node n)

  have
    "sum_list (map (\<lambda>t. size (vars_ms t)) (node_args n)) \<le>
      sum_list (map term_size (node_args n))"
    using Node to_set_node_args[of n]
    by (intro sum_list_mono) auto

  then show ?case
    by (simp add: size_sum_list_mset comp_def)
qed

text \<open>A substitution adds the sizes of the instances of the variables, each instead of the one of
  the variable.\<close>

lemma term_size_subst:
  "term_size (t \<cdot>t \<sigma>) + size (vars_ms t) =
    term_size t + \<Sum>\<^sub># (image_mset (\<lambda>x. term_size (x \<cdot>v \<sigma>)) (vars_ms t))"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by (simp add: subst_return)
next
  case (Node n)

  have
    "sum_list (map (\<lambda>t. term_size (t \<cdot>t \<sigma>) + size (vars_ms t)) (node_args n)) =
      sum_list (map (\<lambda>t. term_size t + \<Sum>\<^sub># (image_mset (\<lambda>x. term_size (x \<cdot>v \<sigma>)) (vars_ms t)))
        (node_args n))"
    using Node to_set_node_args[of n]
    by (intro arg_cong[where f = sum_list] map_cong) auto

  then show ?case
    by (simp add: sum_list_addf size_sum_list_mset sum_mset_image_mset_sum_list comp_def)
qed

lemma size_le_sum_term_size: "size M \<le> \<Sum>\<^sub># (image_mset (\<lambda>x. term_size (x \<cdot>v \<sigma>)) M)"
  unfolding size_eq_sum_mset
  by (rule sum_mset_mono) (rule one_le_term_size)

sublocale base_generalization_size where
  subst = "(\<cdot>t)" and is_ground = is_ground and vars = all_vars and expr_size = term_size
proof unfold_locales
  fix t \<sigma>

  show "term_size t \<le> term_size (t \<cdot>t \<sigma>)"
    using term_size_subst[of t \<sigma>] size_le_sum_term_size[of "vars_ms t" \<sigma>]
    by linarith
next
  fix t \<sigma> x
  assume term_size: "term_size (t \<cdot>t \<sigma>) = term_size t" and x: "x \<in> all_vars t"

  have "term_size (x \<cdot>v \<sigma>) = 1"
  proof (rule ccontr)
    assume "term_size (x \<cdot>v \<sigma>) \<noteq> 1"

    then have x_\<sigma>: "1 < term_size (x \<cdot>v \<sigma>)"
      using one_le_term_size[of "x \<cdot>v \<sigma>"]
      by linarith

    obtain M where M: "vars_ms t = add_mset x M"
      using x multi_member_split[of x "vars_ms t"]
      by auto

    have "size (vars_ms t) < \<Sum>\<^sub># (image_mset (\<lambda>x. term_size (x \<cdot>v \<sigma>)) (vars_ms t))"
      using x_\<sigma> size_le_sum_term_size[of M \<sigma>]
      unfolding M
      by simp

    then show False
      using term_size term_size_subst[of t \<sigma>]
      by linarith
  qed

  then obtain y where "x \<cdot>v \<sigma> = return y" and vars_exist
    by (rule term_size_eq_one_imp_return)

  then show "base.is_Var (x \<cdot>v \<sigma>)"
    unfolding exists_nonground_iff_vars_exist
    by (metis apply_subst_id_subst)
next
  fix t

  show "card (all_vars t) \<le> term_size t"
    using card_set_mset_le_size[of "vars_ms t"] size_vars_ms_le_term_size[of t]
    by simp
qed

end


subsection \<open>Homomorphisms of free terms\<close>

text \<open>A homomorphism of free terms maps the expressions over one node layer to the expressions over
  another one, with the same variables and sorts. It keeps the variables, and it maps a node to a
  node, along a homomorphism of the node functors (\<^locale>\<open>rigid_node_functor_homomorphism\<close>): the
  shape of the image is the image of the shape, and its arguments are the images of the arguments.
  A map of the substitutions accompanies it, such that the value of a variable under the image of a
  substitution is the image of its value.\<close>

locale sorted_free_term_homomorphism =
  rigid_sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  target: rigid_sorted_free_term where
    node_sort = node_sort' and apply_arrow = apply_arrow' and id_arrow = id_arrow' and
    comp_arrow = comp_arrow' and out = out' and Node = Node' and apply_subst = apply_subst' and
    comp_subst = comp_subst' and node_to_set = node_to_set' and return = return' and
    subst_arrow = subst_arrow' and node_args = node_args' and map_node = map_node' and
    term_sort = term_sort' and var_sort = var_sort and id_subst = id_subst' and
    node_shape = node_shape' +
  rigid_node_functor_homomorphism where
    node_to_set = node_to_set and map_node = map_node and node_shape = node_shape and
    node_args = node_args and term_sort = term_sort and map_node' = map_node' and
    node_shape' = node_shape' and term_sort' = term_sort'
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    map_node' :: "'node' \<Rightarrow> 'arrow' \<Rightarrow> 'node'" and
    term_sort' :: "'t' \<Rightarrow> 'sort" and
    id_subst' :: "'subst'" and
    node_shape' :: "'node' \<Rightarrow> 'shape'" and
    out' Node' apply_subst' comp_subst' return' subst_arrow' +
  fixes
    subst_embed :: "'subst \<Rightarrow> 'subst'"
  assumes
    out_embed: "\<And>t. out' (embed t) = map_sum (\<lambda>x. x) node_embed (out t)" and
    target_vars_exist: "target.vars_exist \<Longrightarrow> vars_exist" and
    term_sort_embed: "\<And>t. term_sort' (embed t) = term_sort t" and
    apply_subst_embed:
      "\<And>x \<sigma>. vars_exist \<Longrightarrow> apply_subst' x (subst_embed \<sigma>) = embed (x \<cdot>v \<sigma>)"
begin

abbreviation type_embed :: "'const + 't \<Rightarrow> 'const + 't'" where
  "type_embed \<equiv> map_sum (\<lambda>c. c) embed"

lemma vars_exist_iff: "target.vars_exist \<longleftrightarrow> vars_exist"
  using target_vars_exist out_embed
  by (metis map_sum.simps(1))

lemma embed_return:
  assumes vars_exist
  shows "embed (return x) = return' x"
  using assms out_embed[of "return x"] target.out_Inl_imp_return
  by simp

lemma embed_Node: "embed (Node n) = Node' (node_embed n)"
  using out_embed[of "Node n"] target.out_Inr_imp_Node
  by simp

text \<open>The map commutes with the substitutions.\<close>

lemma node_embed_subst:
  assumes "\<And>t. t \<in> node_to_set n \<Longrightarrow> embed (t \<cdot>t \<sigma>) = target.subst (embed t) (subst_embed \<sigma>)"
  shows "node_embed (n \<cdot>n \<sigma>) = target.node_subst (node_embed n) (subst_embed \<sigma>)"
proof (rule node.embed_map_if)

  show "keep_sorts (subst_arrow \<sigma>) (subst_arrow' (subst_embed \<sigma>))"
    unfolding keep_sorts_def
    by simp
qed (rule assms)

lemma embed_subst: "embed (t \<cdot>t \<sigma>) = target.subst (embed t) (subst_embed \<sigma>)"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by
      (simp add:
        subst_return embed_return target.subst_return apply_subst_embed vars_exist_iff)
next
  case (Node n)

  then show ?case
    by (simp add: embed_Node node_embed_subst)
qed

text \<open>The map keeps the variables, and it is injective.\<close>

lemma all_vars_embed: "target.all_vars (embed t) = all_vars t"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by (simp add: embed_return all_vars_return target.all_vars_return vars_exist_iff)
next
  case (Node n)

  then show ?case
    by (simp add: embed_Node all_vars_Node target.all_vars_Node node.to_set'_embed)
qed

lemma is_ground_embed: "target.is_ground (embed t) \<longleftrightarrow> is_ground t"
  by (simp add: all_vars_embed)

lemma embed_eq_imp_eq:
  assumes "embed t = embed t'"
  shows "t = t'"
  using assms
proof (induction t arbitrary: t' rule: term_induct)
  case x: (return x)

  show ?case
  proof (cases t' rule: term_cases)
    case (return y)

    with x show ?thesis
      by (simp add: embed_return vars_exist_iff)
  next
    case (Node m)

    with x show ?thesis
      by (simp add: embed_return embed_Node vars_exist_iff)
  qed
next
  case n: (Node n)

  show ?case
  proof (cases t' rule: term_cases)
    case (return y)

    with n.prems show ?thesis
      using target.return_neq_Node[of y "node_embed n"]
      by (simp add: embed_return embed_Node vars_exist_iff)
  next
    case t': (Node m)

    have "node_embed n = node_embed m"
      using n.prems
      unfolding t' embed_Node
      by simp

    then have "n = m"
      using n.IH
      by (rule node_embed_eq_imp_eq)

    then show ?thesis
      unfolding t' Node_inject .
  qed
qed

lemma inj_embed: "inj embed"
  using embed_eq_imp_eq
  by (rule injI)

lemma inj_type_embed: "inj type_embed"
  using inj_embed
  by (simp add: sum.inj_map)

text \<open>So it is a homomorphism of the substitutions. Its laws are registered under their own
  qualifier: some of them have the names of the lemmas above.\<close>

sublocale_ext subst: base_substitution_homomorphism
  via
    base: base_substitution \<mapsto> base_substitution,
    target.base: base_substitution \<mapsto> target: base_substitution
proof unfold_locales

  show "target.is_ground (embed t) \<longleftrightarrow> is_ground t" for t
    by (rule is_ground_embed)

  show "target.all_vars (embed t) = all_vars t" for t
    by (rule all_vars_embed)

  show "embed (t \<cdot>t \<sigma>) = target.subst (embed t) (subst_embed \<sigma>)" for t \<sigma>
    by (rule embed_subst)
next
  fix x
  assume exists_nonground

  then have vars_exist
    unfolding exists_nonground_iff_vars_exist .

  then show "embed (x \<cdot>v id_subst) = apply_subst' x id_subst'"
    using vars_exist_iff
    by (simp add: apply_subst_id_subst target.apply_subst_id_subst embed_return)
qed

end

end
