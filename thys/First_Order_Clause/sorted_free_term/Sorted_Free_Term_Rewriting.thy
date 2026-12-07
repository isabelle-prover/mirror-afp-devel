theory Sorted_Free_Term_Rewriting
  imports
    Sorted_Free_Term_Positions
    "Abstract-Rewriting.Abstract_Rewriting"
begin


section \<open>Rewriting over sorted free terms\<close>

context sorted_free_term_structure
begin

definition sorted_trs :: "'t rel \<Rightarrow> bool" where
  "sorted_trs R \<longleftrightarrow> (\<forall>(l, r) \<in> R. term_sort r = term_sort l)"

lemma sorted_trsD: "sorted_trs R \<Longrightarrow> (l, r) \<in> R \<Longrightarrow> term_sort r = term_sort l"
  unfolding sorted_trs_def
  by fastforce

end

context sorted_free_term_functions
begin

definition root_rewrite :: "'t rel \<Rightarrow> 't rel" where
  "root_rewrite R = {(l \<cdot>t \<sigma>, r \<cdot>t \<sigma>) | l r \<sigma>. (l, r) \<in> R}"

lemma root_rewriteI:
  assumes "(l, r) \<in> R" "t = l \<cdot>t \<sigma>" "s = r \<cdot>t \<sigma>"
  shows "(t, s) \<in> root_rewrite R"
  using assms
  unfolding root_rewrite_def
  by auto

end

context sorted_free_term
begin

lemma subset_root_rewrite: "R \<subseteq> root_rewrite R"
proof (rule subsetI)
  fix z
  assume z: "z \<in> R"

  obtain l r where z_def: "z = (l, r)"
    by fastforce

  have "(l \<cdot>t id_subst, r \<cdot>t id_subst) \<in> root_rewrite R"
    using z_def root_rewriteI z
    by blast

  then show "z \<in> root_rewrite R"
    unfolding z_def
    by simp
qed

end

context sorted_free_term_positions
begin

definition rewrite :: "'t rel \<Rightarrow> 't rel" where
  "rewrite R = {(t, t\<lbrakk>p \<leftarrow> r \<cdot>t \<sigma>\<rbrakk>) | t p l r \<sigma>.
    (l, r) \<in> R \<and> p \<in> positions t \<and> t !\<^sub>t p = l \<cdot>t \<sigma>}"

lemma rewriteI:
  assumes
    "(l, r) \<in> R"
    "p \<in> positions t"
    "t !\<^sub>t p = l \<cdot>t \<sigma>"
    "s = t\<lbrakk>p \<leftarrow> r \<cdot>t \<sigma>\<rbrakk>"
  shows "(t, s) \<in> rewrite R"
  using assms
  unfolding rewrite_def
  by auto

lemma rewriteE:
  assumes "(t, s) \<in> rewrite R"
  obtains p l r \<sigma> where
    "(l, r) \<in> R"
    "p \<in> positions t"
    "t !\<^sub>t p = l \<cdot>t \<sigma>"
    "s = t\<lbrakk>p \<leftarrow> r \<cdot>t \<sigma>\<rbrakk>"
  using assms
  unfolding rewrite_def
  by auto

lemma root_rewrite_subset_rewrite: "root_rewrite R \<subseteq> rewrite R"
proof (rule subsetI)
  fix z
  assume "z \<in> root_rewrite R"

  then obtain l r \<sigma> where lr: "(l, r) \<in> R" and z: "z = (l \<cdot>t \<sigma>, r \<cdot>t \<sigma>)"
    unfolding root_rewrite_def
    by auto

  have "(l \<cdot>t \<sigma>, r \<cdot>t \<sigma>) \<in> rewrite R"
    by (metis Nil_in_positions lr replace_at.simps(1) rewriteI subterm_at_Nil)

  then show "z \<in> rewrite R"
    unfolding z .
qed

lemma rewrite_sort:
  assumes "sorted_trs R" "(t, s) \<in> rewrite R"
  shows "term_sort s = term_sort t"
  using assms rewrite_def sorted_trsD
  by fastforce

lemma rewrites_sort:
  assumes "sorted_trs R" "(t, s) \<in> (rewrite R)\<^sup>*"
  shows "term_sort s = term_sort t"
  using assms(2, 1) rewrite_sort
  by (induction rule: rtrancl_induct) auto


subsection \<open>Closure properties\<close>

lemma rewrite_in_context:
  assumes
    "sorted_trs R"
    "(s, s') \<in> rewrite R"
    "p \<in> positions t"
    "t !\<^sub>t p = s"
  shows "(t, t\<lbrakk>p \<leftarrow> s'\<rbrakk>) \<in> rewrite R"
proof -

  obtain q l r \<sigma> where
    lr: "(l, r) \<in> R" and
    q: "q \<in> positions s" and
    sub: "s !\<^sub>t q = l \<cdot>t \<sigma>" and
    s': "s' = s\<lbrakk>q \<leftarrow> r \<cdot>t \<sigma>\<rbrakk>"
    using rewriteE[OF assms(2)]
    by metis

  have pq: "p @ q \<in> positions t"
    using assms(3,4) positions_append q
    by presburger

  have sub': "t !\<^sub>t (p @ q) = l \<cdot>t \<sigma>"
    using assms(3,4) sub subterm_at_append
    by simp

  have repl: "t\<lbrakk>p @ q \<leftarrow> r \<cdot>t \<sigma>\<rbrakk> = t\<lbrakk>p \<leftarrow> s'\<rbrakk>"
    using assms(3,4) replace_at_append s'
    by presburger

  show ?thesis
    by (metis lr pq repl rewriteI sub')
qed

lemma rewrites_in_context:
  assumes
    "sorted_trs R"
    "(s, s') \<in> (rewrite R)\<^sup>*"
    "p \<in> positions t"
    "t !\<^sub>t p = s"
  shows "(t, t\<lbrakk>p \<leftarrow> s'\<rbrakk>) \<in> (rewrite R)\<^sup>*"
  using assms(2)
proof (induction rule: rtrancl_induct)
  case base

  show ?case
    using assms(3,4)
    by force
next
  case (step u u')

  have sort_u: "term_sort u = term_sort (t !\<^sub>t p)"
    using assms(1,4) rewrites_sort step.hyps(1)
    by presburger

  have sort_u': "term_sort u' = term_sort (t !\<^sub>t p)"
    using assms(1) rewrite_sort sort_u step.hyps(2)
    by presburger

  have "p \<in> positions (t\<lbrakk>p \<leftarrow> u\<rbrakk>)"
    using assms(3) positions_replace_at sort_u
    by presburger

  moreover have "t\<lbrakk>p \<leftarrow> u\<rbrakk> !\<^sub>t p = u"
    using assms(3) sort_u
    by simp

  ultimately have "(t\<lbrakk>p \<leftarrow> u\<rbrakk>, t\<lbrakk>p \<leftarrow> u\<rbrakk>\<lbrakk>p \<leftarrow> u'\<rbrakk>) \<in> rewrite R"
    using assms(1) rewrite_in_context step.hyps(2)
    by blast

  moreover have "t\<lbrakk>p \<leftarrow> u\<rbrakk>\<lbrakk>p \<leftarrow> u'\<rbrakk> = t\<lbrakk>p \<leftarrow> u'\<rbrakk>"
    using assms(3) sort_u sort_u'
    by simp

  ultimately show ?case
    using step.IH
    by (metis rtrancl.rtrancl_into_rtrancl)
qed

lemma rewrites_replace_at:
  assumes
    sorted: "sorted_trs R" and
    steps: "(s, s') \<in> (rewrite R)\<^sup>*" and
    p: "p \<in> positions t" and
    sort: "term_sort s = term_sort (t !\<^sub>t p)"
  shows "(t\<lbrakk>p \<leftarrow> s\<rbrakk>, t\<lbrakk>p \<leftarrow> s'\<rbrakk>) \<in> (rewrite R)\<^sup>*"
proof -

  have "(t\<lbrakk>p \<leftarrow> s\<rbrakk>, t\<lbrakk>p \<leftarrow> s\<rbrakk>\<lbrakk>p \<leftarrow> s'\<rbrakk>) \<in> (rewrite R)\<^sup>*"
  proof (rule rewrites_in_context[OF sorted steps])

    show "p \<in> positions (t\<lbrakk>p \<leftarrow> s\<rbrakk>)"
      using p sort
      by (rule positions_replace_at)

    show "t\<lbrakk>p \<leftarrow> s\<rbrakk> !\<^sub>t p = s"
      using p sort
      by (rule subterm_at_replace_at)
  qed

  moreover have "term_sort s' = term_sort (t !\<^sub>t p)"
    using rewrites_sort[OF sorted steps] sort
    by simp

  ultimately show ?thesis
    using p sort
    by simp
qed

lemma rewrite_subst:
  assumes "sorted_trs R" "(s, s') \<in> rewrite R"
  shows "(s \<cdot>t \<sigma>, s' \<cdot>t \<sigma>) \<in> rewrite R"
proof -

  obtain p l r \<tau> where
    lr: "(l, r) \<in> R" and
    p: "p \<in> positions s" and
    sub: "s !\<^sub>t p = l \<cdot>t \<tau>" and
    s': "s' = s\<lbrakk>p \<leftarrow> r \<cdot>t \<tau>\<rbrakk>"
    using rewriteE[OF assms(2)]
    by metis

  have sort_r: "term_sort (r \<cdot>t \<tau>) = term_sort (s !\<^sub>t p)"
    using assms(1) lr sorted_trsD sub
    by auto

  have p\<sigma>: "p \<in> positions (s \<cdot>t \<sigma>)"
    using p positions_subst
    by blast

  have sub\<sigma>: "(s \<cdot>t \<sigma>) !\<^sub>t p = l \<cdot>t \<tau> \<odot> \<sigma>"
    using p sub subterm_at_subst
    by simp

  have s'\<sigma>: "s' \<cdot>t \<sigma> = (s \<cdot>t \<sigma>)\<lbrakk>p \<leftarrow> r \<cdot>t \<tau> \<odot> \<sigma>\<rbrakk>"
    using p replace_at_subst sort_r s'
    by force

  show ?thesis
    using lr p\<sigma> rewriteI sub\<sigma> s'\<sigma>
    by blast
qed

lemma rewrites_subst:
  assumes "sorted_trs R" "(s, s') \<in> (rewrite R)\<^sup>*"
  shows "(s \<cdot>t \<sigma>, s' \<cdot>t \<sigma>) \<in> (rewrite R)\<^sup>*"
  using assms(2)
proof (induction rule: rtrancl_induct)
  case base

  show ?case ..
next
  case (step u u')

  then show ?case
    by (meson assms(1) rewrite_subst rtrancl.rtrancl_into_rtrancl)
qed

lemma parallel_rewrite:
  assumes
    "sorted_trs R"
    "p \<bottom> q"
    "p \<in> positions t"
    "q \<in> positions t"
    "t !\<^sub>t q = l \<cdot>t \<sigma>"
    "(l, r) \<in> R"
    "term_sort s = term_sort (t !\<^sub>t p)"
  shows "(t\<lbrakk>p \<leftarrow> s\<rbrakk>, t\<lbrakk>p \<leftarrow> s\<rbrakk>\<lbrakk>q \<leftarrow> r \<cdot>t \<sigma>\<rbrakk>) \<in> rewrite R"
  using assms(2-7) parallel_positions_replace_at parallel_subterm_at_replace_at rewriteI
  by presburger


subsection \<open>Rewriting below a substitution\<close>

lemma rewrites_into_args:
  assumes
    sorted: "sorted_trs R" and
    len: "length ts = length (node_args m)" and
    steps: "\<And>i. i < length ts \<Longrightarrow> (node_args m ! i, ts ! i) \<in> (rewrite R)\<^sup>*"
  obtains m' where
    "node_shape m' = node_shape m"
    "node_args m' = ts"
    "(Node m, Node m') \<in> (rewrite R)\<^sup>*"
proof -

  have key: "\<exists>m'. node_shape m' = node_shape m \<and>
    node_args m' = take k ts @ drop k (node_args m) \<and>
    (Node m, Node m') \<in> (rewrite R)\<^sup>*"
    if "k \<le> length ts" for k
    using that
  proof (induction k)
    case 0

    show ?case
      using rtrancl.rtrancl_refl
      by auto
  next
    case (Suc k)

    obtain m' where
      shape_m': "node_shape m' = node_shape m" and
      args_m': "node_args m' = take k ts @ drop k (node_args m)" and
      steps_m': "(Node m, Node m') \<in> (rewrite R)\<^sup>*"
      using Suc.IH Suc.prems Suc_leD
      by blast

    have k: "k < length ts"
      using Suc.prems
      by linarith

    have len_m': "length (node_args m') = length (node_args m)"
      using node_shape_arity shape_m'
      by blast

    have k_nth: "node_args m' ! k = node_args m ! k"
      using args_m' k len len_m'
      by (metis append_eq_conv_conj append_take_drop_id hd_drop_conv_nth length_take)

    have k_pos: "[k] \<in> positions (Node m')"
      using k len len_m'
      by simp

    have k_sub: "Node m' !\<^sub>t [k] = node_args m ! k"
      using k len len_m' k_nth
      by simp

    have child: "(node_args m ! k, ts ! k) \<in> (rewrite R)\<^sup>*"
      using steps k
      by blast

    have "context": "(Node m', Node m'\<lbrakk>[k] \<leftarrow> ts ! k\<rbrakk>) \<in> (rewrite R)\<^sup>*"
      using sorted child k_pos k_sub rewrites_in_context
      by blast

    have replace: "Node m'\<lbrakk>[k] \<leftarrow> ts ! k\<rbrakk> = Node (node_update m' k (ts ! k))"
      by simp

    have sort_fit: "term_sort (ts ! k) = term_sort (node_args m' ! k)"
      using sorted child k_nth rewrites_sort
      by simp

    have shape: "node_shape (node_update m' k (ts ! k)) = node_shape m"
      using shape_m' k len len_m' sort_fit
      by simp

    have args:
      "node_args (node_update m' k (ts ! k)) = take (Suc k) ts @ drop (Suc k) (node_args m)"
      using args_m' k len len_m' sort_fit
      by (simp add: take_Suc_conv_app_nth upd_conv_take_nth_drop)

    show ?case
      using shape args steps_m' "context" replace rtrancl_trans
      by metis
  qed

  obtain m' where
    "node_shape m' = node_shape m"
    "node_args m' = ts"
    "(Node m, Node m') \<in> (rewrite R)\<^sup>*"
    using key[of "length ts"] len
    by auto

  then show thesis
    by (rule that)
qed

lemma rewrites_node_chain:
  assumes
    sorted: "sorted_trs R" and
    steps: "\<And>t. t \<in> node_to_set n \<Longrightarrow> (t \<cdot>t \<sigma>, t \<cdot>t \<tau>) \<in> (rewrite R)\<^sup>*"
  shows "(Node (n \<cdot>n \<sigma>), Node (n \<cdot>n \<tau>)) \<in> (rewrite R)\<^sup>*"
proof -

  have len: "length (node_args (n \<cdot>n \<tau>)) = length (node_args (n \<cdot>n \<sigma>))"
    by simp

  have "(node_args (n \<cdot>n \<sigma>) ! i, node_args (n \<cdot>n \<tau>) ! i) \<in> (rewrite R)\<^sup>*"
    if "i < length (node_args (n \<cdot>n \<tau>))" for i
    using that steps
    by (simp add: to_set_node_args)

  then obtain m where
    shape: "node_shape m = node_shape (n \<cdot>n \<sigma>)" and
    args: "node_args m = node_args (n \<cdot>n \<tau>)" and
    steps_m: "(Node (n \<cdot>n \<sigma>), Node m) \<in> (rewrite R)\<^sup>*"
    using rewrites_into_args[OF sorted len]
    by blast

  have "m = n \<cdot>n \<tau>"
    unfolding node_eq_iff
    using shape args
    by simp

  then show ?thesis
    using steps_m
    by blast
qed

lemma subst_rewrites_imp_rewrites:
  assumes
    "sorted_trs R"
    "\<And>x. x \<in> all_vars t \<Longrightarrow> (x \<cdot>v \<sigma>, x \<cdot>v \<tau>) \<in> (rewrite R)\<^sup>*"
  shows "(t \<cdot>t \<sigma>, t \<cdot>t \<tau>) \<in> (rewrite R)\<^sup>*"
  using assms(2)
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by (metis all_vars_return insert_iff subst_return)
next
  case (Node n)

  have "(Node (n \<cdot>n \<sigma>), Node (n \<cdot>n \<tau>)) \<in> (rewrite R)\<^sup>*"
  proof (rule rewrites_node_chain[OF assms(1)])
    fix t
    assume "t \<in> node_to_set n"

    then show "(t \<cdot>t \<sigma>, t \<cdot>t \<tau>) \<in> (rewrite R)\<^sup>*"
      using Node.IH Node.prems all_vars_Node
      by blast
  qed

  then show ?case
    unfolding subst_Node .
qed

end


subsection \<open>Substitution updates\<close>

locale sorted_free_term_positions_update =
  sorted_free_term_positions +
  sorted_free_term_update
begin

lemma subst_update_rewrite_steps:
  assumes "is_ground (t \<cdot>t \<gamma>)" "is_ground u" "x \<in> all_vars t" "var_sort x = term_sort u"
  shows "(t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>, t \<cdot>t \<gamma>) \<in> (rewrite {(u, x \<cdot>v \<gamma>)})\<^sup>+"
proof -

  have occurs: "occurs_var x t"
    using all_vars_def assms(3)
    by blast

  have vars_exist
    using occurs occurs_var_vars_exist
    by blast

  have x_grounding: "is_ground (x \<cdot>v \<gamma>)"
    using all_vars.vars_grounded_if_is_grounding assms(1,3)
    by blast

  have sort_x: "term_sort (x \<cdot>v \<gamma>) = term_sort u"
    using \<open>vars_exist\<close> apply_subst.sort_apply_subst assms(4)
    by simp

  have update_x: "x \<cdot>v \<gamma>\<lbrakk>x := u\<rbrakk> = u"
    using \<open>vars_exist\<close> apply_subst.subst_update_same assms(4)
    by simp

  have steps: "(t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>, t \<cdot>t \<gamma>) \<in> (rewrite {(u, x \<cdot>v \<gamma>)})\<^sup>*"
  proof (rule subst_rewrites_imp_rewrites)

    show "sorted_trs {(u, x \<cdot>v \<gamma>)}"
      using sort_x
      by (simp add: sorted_trs_def)
  next
    fix y
    assume "y \<in> all_vars t"

    show "(y \<cdot>v \<gamma>\<lbrakk>x := u\<rbrakk>, y \<cdot>v \<gamma>) \<in> (rewrite {(u, x \<cdot>v \<gamma>)})\<^sup>*"
      using \<open>vars_exist\<close> apply_subst.subst_update_other root_rewrite_subset_rewrite
        subset_root_rewrite update_x
      by (metis r_into_rtrancl rtrancl.rtrancl_refl singletonI subset_eq)
  qed

  show ?thesis
  proof (cases "t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk> = t \<cdot>t \<gamma>")
    case True

    obtain p where p: "p \<in> positions t" and t_p: "t !\<^sub>t p = return x"
      using occurs occurs_var_position
      by blast

    have p_\<gamma>: "p \<in> positions (t \<cdot>t \<gamma>)"
      by (simp add: p positions_subst)

    have "(t \<cdot>t \<gamma>) !\<^sub>t p = x \<cdot>v \<gamma>"
      by (simp add: \<open>vars_exist\<close> p subterm_at_subst t_p subst_return)

    moreover have "(t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>) !\<^sub>t p = u"
      by (simp add: \<open>vars_exist\<close> p subterm_at_subst t_p subst_return update_x)

    ultimately have u: "u = x \<cdot>v \<gamma>"
      using True
      by argo

    have "(t \<cdot>t \<gamma>, t \<cdot>t \<gamma>) \<in> rewrite {(u, x \<cdot>v \<gamma>)}"
      using \<open>t \<cdot>t \<gamma> !\<^sub>t p = x \<cdot>v \<gamma>\<close> p_\<gamma> u x_grounding all_subst_ident_if_ground
        replace_at_subterm_at rewriteI
      by (metis singletonI)

    then show ?thesis
      using True
      by auto
  next
    case False

    then show ?thesis
      using steps
      by (meson rtranclD)
  qed
qed

end

end
