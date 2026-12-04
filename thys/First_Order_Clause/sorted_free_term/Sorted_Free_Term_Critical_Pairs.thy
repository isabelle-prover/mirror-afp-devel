theory Sorted_Free_Term_Critical_Pairs
  imports
    Sorted_Free_Term_Rewriting
    Sorted_Free_Term_Renaming_Apart
begin


section \<open>Critical pairs for sorted free terms\<close>

text \<open>The critical-pair theorem, ported from \<^emph>\<open>First\_Order\_Rewriting.Critical\_Pairs\<close> to sorted
  free terms. Contexts are replaced by positions and @{term replace_at}; the unifier @{term
  mgu_renamed_apart} renames the second rule apart from the first. All rewriting happens over
  sort-preserving systems (@{term sorted_trs}), which keeps every law of @{term replace_at}
  applicable.\<close>

locale sorted_free_term_critical_pairs =
  sorted_free_term_positions where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_renaming_apart where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin


subsection \<open>Critical peaks and critical pairs\<close>

text \<open>A critical peak records the whole local divergence: the middle component is the overlapped
  instance of the left-hand side of the first rule, the outer components are the two one-step
  reducts.  Overlaps of a rule with itself at the root are kept, so no well-formedness of the
  rewrite system is needed.

  The second rule is renamed apart from the first.  No renaming is singled out: every renaming
  that renames the variables of the second rule apart from those of the first contributes its
  overlap, so the critical peaks are closed under such variants.\<close>

abbreviation rule_vars :: "'t \<Rightarrow> 't \<Rightarrow> 'v set" where
  "rule_vars l r \<equiv> all_vars l \<union> all_vars r"

definition critical_peaks :: "'t rel \<Rightarrow> 't rel \<Rightarrow> ('t \<times> 't \<times> 't) set" where
  "critical_peaks P R =
    {((l \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>t \<mu>\<^sub>2\<rbrakk>, l \<cdot>t \<mu>\<^sub>1, r \<cdot>t \<mu>\<^sub>1) | l r l' r' p \<rho> \<mu>\<^sub>1 \<mu>\<^sub>2.
      (l, r) \<in> P \<and> (l', r') \<in> R \<and> p \<in> positions l \<and> \<not> is_var (l !\<^sub>t p) \<and>
      renames_apart \<rho> (rule_vars l r) (rule_vars l' r') \<and>
      mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)}"

definition critical_pairs :: "'t rel \<Rightarrow> 't rel \<Rightarrow> (bool \<times> 't \<times> 't) set" where
  "critical_pairs P R =
    {(p = [], (l \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>t \<mu>\<^sub>2\<rbrakk>, r \<cdot>t \<mu>\<^sub>1) | l r l' r' p \<rho> \<mu>\<^sub>1 \<mu>\<^sub>2.
      (l, r) \<in> P \<and> (l', r') \<in> R \<and> p \<in> positions l \<and> \<not> is_var (l !\<^sub>t p) \<and>
      renames_apart \<rho> (rule_vars l r) (rule_vars l' r') \<and>
      mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)}"

lemma critical_peaksI:
  assumes
    "(l, r) \<in> P"
    "(l', r') \<in> R"
    "p \<in> positions l"
    "\<not> is_var (l !\<^sub>t p)"
    "renames_apart \<rho> (rule_vars l r) (rule_vars l' r')"
    "mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)"
    "s = (l \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>t \<mu>\<^sub>2\<rbrakk>"
    "m = l \<cdot>t \<mu>\<^sub>1"
    "u = r \<cdot>t \<mu>\<^sub>1"
  shows "(s, m, u) \<in> critical_peaks P R"
  using assms
  unfolding critical_peaks_def
  by blast

lemma critical_pairsI:
  assumes
    "(l, r) \<in> P"
    "(l', r') \<in> R"
    "p \<in> positions l"
    "\<not> is_var (l !\<^sub>t p)"
    "renames_apart \<rho> (rule_vars l r) (rule_vars l' r')"
    "mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)"
    "s = (l \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>t \<mu>\<^sub>2\<rbrakk>"
    "u = r \<cdot>t \<mu>\<^sub>1"
    "b = (p = [])"
  shows "(b, s, u) \<in> critical_pairs P R"
  using assms
  unfolding critical_pairs_def
  by blast

lemma critical_pairs_mono:
  assumes "P' \<subseteq> P" "R' \<subseteq> R"
  shows "critical_pairs P' R' \<subseteq> critical_pairs P R"
  using assms
  unfolding critical_pairs_def
  by blast

lemma critical_peak_to_pair:
  assumes "(s, m, u) \<in> critical_peaks P R"
  shows "\<exists>b. (b, s, u) \<in> critical_pairs P R"
  using assms
  unfolding critical_peaks_def critical_pairs_def
  by blast


subsection \<open>The variable-overlap case\<close>

text \<open>The reduced position falls into the substitution below a variable of the first rule, so
  replacing the reduct at that position rewrites into the instance under the updated substitution.\<close>

lemma variable_overlap_rewrites:
  assumes
    sorted: "sorted_trs R" and
    q: "q \<in> positions l" and
    x: "out (l !\<^sub>t q) = Inl x" and
    fit: "term_sort t' = term_sort ((l \<cdot>t \<sigma>) !\<^sub>t q)" and
    x_\<sigma>': "x \<cdot>v \<sigma>' = t'" and
    others: "\<And>y. y \<in> all_vars l \<Longrightarrow> (y \<cdot>v \<sigma>, y \<cdot>v \<sigma>') \<in> (rewrite R)\<^sup>*"
  shows "((l \<cdot>t \<sigma>)\<lbrakk>q \<leftarrow> t'\<rbrakk>, l \<cdot>t \<sigma>') \<in> (rewrite R)\<^sup>*"
  using q x fit others
proof (induction q arbitrary: l)
  case Nil

  have l: "l = return x"
    using Nil.prems(2) out_Inl_imp_return
    by simp

  have vars_exist
    using Nil.prems(2)
    by fast

  then have "l \<cdot>t \<sigma>' = t'"
    using l subst_return x_\<sigma>'
    by blast

  then show ?case
    using rtrancl.rtrancl_refl replace_at.simps(1)
    by metis
next
  case (Cons i q)

  have i_args: "i < length (term_args l)" and q_args: "q \<in> positions (term_args l ! i)"
    using Cons.prems(1) Cons_in_positions
    by blast+

  obtain n where l: "l = Node n" and args: "term_args l = node_args n"
    using i_args term_args_lengthE
    by blast

  have i: "i < length (node_args n)"
    using i_args args
    by simp

  have q_i: "q \<in> positions (node_args n ! i)"
    using q_args args
    by simp

  have x_i: "out ((node_args n ! i) !\<^sub>t q) = Inl x"
    using Cons.prems(2) args subterm_at_Cons i_args
    by simp

  have "node_args n ! i \<in> node_to_set n"
    using i to_set_node_args
    by auto

  then have vars_i: "all_vars (node_args n ! i) \<subseteq> all_vars l"
    using all_vars_Node l
    by blast

  have sub_i: "(l \<cdot>t \<sigma>) !\<^sub>t (i # q) = (node_args n ! i \<cdot>t \<sigma>) !\<^sub>t q"
    using i l q_i subterm_at_subst
    by simp

  have fit_i: "term_sort t' = term_sort ((node_args n ! i \<cdot>t \<sigma>) !\<^sub>t q)"
    using Cons.prems(3) sub_i
    by presburger

  have IH: "((node_args n ! i \<cdot>t \<sigma>)\<lbrakk>q \<leftarrow> t'\<rbrakk>, node_args n ! i \<cdot>t \<sigma>') \<in> (rewrite R)\<^sup>*"
    using Cons.IH q_i x_i fit_i vars_i Cons.prems(4)
    by blast

  define m where "m = node_update (n \<cdot>n \<sigma>) i ((node_args n ! i \<cdot>t \<sigma>)\<lbrakk>q \<leftarrow> t'\<rbrakk>)"

  define ts where "ts = map (\<lambda>t. t \<cdot>t \<sigma>') (node_args n)"

  have fit_child:
    "term_sort ((node_args n ! i \<cdot>t \<sigma>)\<lbrakk>q \<leftarrow> t'\<rbrakk>) = term_sort (node_args n ! i \<cdot>t \<sigma>)"
    using fit_i q_i positions_subst sort_replace_at
    by blast

  have args_m:
    "node_args m = (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n))[i := (node_args n ! i \<cdot>t \<sigma>)\<lbrakk>q \<leftarrow> t'\<rbrakk>]"
    unfolding m_def
    using i fit_child
    by simp

  have shape_m: "node_shape m = node_shape n"
    unfolding m_def
    using i fit_child
    by simp

  have len_ts: "length ts = length (node_args m)"
    unfolding ts_def args_m
    by simp

  have replace: "(l \<cdot>t \<sigma>)\<lbrakk>i # q \<leftarrow> t'\<rbrakk> = Node m"
    unfolding l m_def
    using i
    by simp

  have steps_ts: "(node_args m ! j, ts ! j) \<in> (rewrite R)\<^sup>*" if j: "j < length ts" for j
  proof (cases "j = i")
    case True

    show ?thesis
      unfolding True
      using args_m ts_def IH i
      by simp
  next
    case False

    have nth_m: "node_args m ! j = node_args n ! j \<cdot>t \<sigma>"
      using args_m False i j ts_def
      by simp

    have nth_ts: "ts ! j = node_args n ! j \<cdot>t \<sigma>'"
      using ts_def j
      by simp

    have "all_vars (node_args n ! j) \<subseteq> all_vars l"
      using all_vars_Node l to_set_node_args ts_def j
      by force

    then show ?thesis
      unfolding nth_m nth_ts
      using subst_rewrites_imp_rewrites[OF sorted] Cons.prems(4)
      by blast
  qed

  obtain m' where
    shape_m': "node_shape m' = node_shape m" and
    args_m': "node_args m' = ts" and
    steps_m': "(Node m, Node m') \<in> (rewrite R)\<^sup>*"
    using rewrites_into_args[OF sorted len_ts steps_ts]
    by blast

  have "m' = n \<cdot>n \<sigma>'"
    unfolding node_eq_iff
    using shape_m' args_m' shape_m ts_def
    by simp

  then have "(Node m, Node (n \<cdot>n \<sigma>')) \<in> (rewrite R)\<^sup>*"
    using steps_m'
    by blast

  then show ?case
    using replace l subst_Node
    by metis
qed


subsection \<open>The peak analysis\<close>

lemma critical_peaks_main:
  assumes
    sorted_P: "sorted_trs P" and
    sorted_R: "sorted_trs R" and
    tu: "(t, u) \<in> root_rewrite P" and
    ts: "(t, s) \<in> rewrite R"
  shows
    "(s, u) \<in> (rewrite R)\<^sup>* O root_rewrite P O ((rewrite R)\<^sup>*)\<inverse> \<or>
      (\<exists>l m r \<rho>. s = l \<cdot>t \<rho> \<and> t = m \<cdot>t \<rho> \<and> u = r \<cdot>t \<rho> \<and> (l, m, r) \<in> critical_peaks P R)"
proof -

  obtain l\<^sub>1 r\<^sub>1 \<sigma>\<^sub>1 where
    lr\<^sub>1: "(l\<^sub>1, r\<^sub>1) \<in> P" and
    t: "t = l\<^sub>1 \<cdot>t \<sigma>\<^sub>1" and
    u: "u = r\<^sub>1 \<cdot>t \<sigma>\<^sub>1"
    using tu
    unfolding root_rewrite_def
    by blast

  obtain p l\<^sub>2 r\<^sub>2 \<sigma>\<^sub>2 where
    lr\<^sub>2: "(l\<^sub>2, r\<^sub>2) \<in> R" and
    p: "p \<in> positions t" and
    sub: "t !\<^sub>t p = l\<^sub>2 \<cdot>t \<sigma>\<^sub>2" and
    s: "s = t\<lbrakk>p \<leftarrow> r\<^sub>2 \<cdot>t \<sigma>\<^sub>2\<rbrakk>"
    using rewriteE[OF ts]
    by metis

  show ?thesis
  proof (cases "p \<in> positions l\<^sub>1 \<and> \<not> is_var (l\<^sub>1 !\<^sub>t p)")
    case True

    then have p_l\<^sub>1: "p \<in> positions l\<^sub>1" and nonvar: "\<not> is_var (l\<^sub>1 !\<^sub>t p)"
      by blast+

    have unifier: "(l\<^sub>1 !\<^sub>t p) \<cdot>t \<sigma>\<^sub>1 = l\<^sub>2 \<cdot>t \<sigma>\<^sub>2"
      using sub t p_l\<^sub>1 subterm_at_subst
      by simp

    have
      "finite (all_vars (l\<^sub>1 !\<^sub>t p) \<union> all_vars l\<^sub>1 \<union> all_vars r\<^sub>1)"
      "finite (all_vars l\<^sub>2 \<union> all_vars r\<^sub>2)"
      using finite_vars
      by blast+

    then obtain \<rho> where apart':
      "renames_apart \<rho>
        (all_vars (l\<^sub>1 !\<^sub>t p) \<union> all_vars l\<^sub>1 \<union> all_vars r\<^sub>1) (all_vars l\<^sub>2 \<union> all_vars r\<^sub>2)"
      by (rule obtain_renames_apart)

    have apart: "renames_apart \<rho> (rule_vars l\<^sub>1 r\<^sub>1) (rule_vars l\<^sub>2 r\<^sub>2)"
      by (rule renames_apart_mono[OF apart']) blast+

    obtain \<mu>\<^sub>1 \<mu>\<^sub>2 \<delta> where
      mgu: "mgu_renamed_apart \<rho> (l\<^sub>1 !\<^sub>t p) l\<^sub>2 = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)" and
      agree\<^sub>1: "\<And>x. x \<in> all_vars (l\<^sub>1 !\<^sub>t p) \<union> all_vars l\<^sub>1 \<union> all_vars r\<^sub>1 \<Longrightarrow>
        exists_nonground \<Longrightarrow> x \<cdot>v \<mu>\<^sub>1 \<odot> \<delta> = x \<cdot>v \<sigma>\<^sub>1" and
      agree\<^sub>2: "\<And>x. x \<in> all_vars l\<^sub>2 \<union> all_vars r\<^sub>2 \<Longrightarrow>
        exists_nonground \<Longrightarrow> x \<cdot>v \<mu>\<^sub>2 \<odot> \<delta> = x \<cdot>v \<sigma>\<^sub>2"
      using
        mgu_renamed_apart_complete[where
          V = "all_vars (l\<^sub>1 !\<^sub>t p) \<union> all_vars l\<^sub>1 \<union> all_vars r\<^sub>1" and
          W = "all_vars l\<^sub>2 \<union> all_vars r\<^sub>2" and
          s = "l\<^sub>1 !\<^sub>t p" and t = l\<^sub>2 and \<rho> = \<rho> and \<sigma> = \<sigma>\<^sub>1 and \<tau> = \<sigma>\<^sub>2]
        finite_vars unifier apart'
      by blast

    have l\<^sub>1_\<delta>: "l\<^sub>1 \<cdot>t \<mu>\<^sub>1 \<cdot>t \<delta> = l\<^sub>1 \<cdot>t \<sigma>\<^sub>1"
      using subst_subst_eq_subst agree\<^sub>1
      by blast

    have r\<^sub>1_\<delta>: "r\<^sub>1 \<cdot>t \<mu>\<^sub>1 \<cdot>t \<delta> = r\<^sub>1 \<cdot>t \<sigma>\<^sub>1"
      using subst_subst_eq_subst agree\<^sub>1
      by blast

    have r\<^sub>2_\<delta>: "r\<^sub>2 \<cdot>t \<mu>\<^sub>2 \<cdot>t \<delta> = r\<^sub>2 \<cdot>t \<sigma>\<^sub>2"
      using subst_subst_eq_subst agree\<^sub>2
      by blast

    have critical_peak:
      "((l\<^sub>1 \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r\<^sub>2 \<cdot>t \<mu>\<^sub>2\<rbrakk>, l\<^sub>1 \<cdot>t \<mu>\<^sub>1, r\<^sub>1 \<cdot>t \<mu>\<^sub>1) \<in> critical_peaks P R"
      using critical_peaksI[OF lr\<^sub>1 lr\<^sub>2 p_l\<^sub>1 nonvar apart mgu]
      by blast

    have p_\<mu>\<^sub>1: "p \<in> positions (l\<^sub>1 \<cdot>t \<mu>\<^sub>1)"
      using p_l\<^sub>1 positions_subst
      by blast

    have sort_fit: "term_sort (r\<^sub>2 \<cdot>t \<mu>\<^sub>2) = term_sort ((l\<^sub>1 \<cdot>t \<mu>\<^sub>1) !\<^sub>t p)"
      using
        mgu_renamed_apart_sound[OF mgu] p_l\<^sub>1 subterm_at_subst sort_subst
        sorted_trsD[OF sorted_R lr\<^sub>2]
      by simp

    have "(l\<^sub>1 \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r\<^sub>2 \<cdot>t \<mu>\<^sub>2\<rbrakk> \<cdot>t \<delta> = s"
      unfolding replace_at_subst[OF p_\<mu>\<^sub>1 sort_fit] l\<^sub>1_\<delta> r\<^sub>2_\<delta> s t ..

    then show ?thesis
      using l\<^sub>1_\<delta> r\<^sub>1_\<delta> t u critical_peak
      by metis
  next
    case False

    have p_\<sigma>\<^sub>1: "p \<in> positions (l\<^sub>1 \<cdot>t \<sigma>\<^sub>1)"
      using p t
      by blast

    obtain q q' x where
      p_q: "p = q @ q'" and
      q: "q \<in> positions l\<^sub>1" and
      x: "out (l\<^sub>1 !\<^sub>t q) = Inl x"
      using pos_into_subst[OF p_\<sigma>\<^sub>1] False
      by blast

    have vars_exist: vars_exist
      using x
      by fast

    have sub_q: "t !\<^sub>t q = x \<cdot>v \<sigma>\<^sub>1"
      using t q subterm_at_subst x out_Inl_imp_return subst_return vars_exist
      by metis

    have q'_pos: "q' \<in> positions (x \<cdot>v \<sigma>\<^sub>1)"
      using p p_q positions_append sub_q q t positions_subst
      by simp

    have sub_q': "(x \<cdot>v \<sigma>\<^sub>1) !\<^sub>t q' = l\<^sub>2 \<cdot>t \<sigma>\<^sub>2"
      using sub p_q subterm_at_append sub_q q t positions_subst
      by simp

    define t' where "t' = (x \<cdot>v \<sigma>\<^sub>1)\<lbrakk>q' \<leftarrow> r\<^sub>2 \<cdot>t \<sigma>\<^sub>2\<rbrakk>"

    define \<sigma>' where "\<sigma>' = \<sigma>\<^sub>1\<lbrakk>x := t'\<rbrakk>"

    have step_x: "(x \<cdot>v \<sigma>\<^sub>1, t') \<in> rewrite R"
      unfolding t'_def
      using rewriteI[OF lr\<^sub>2 q'_pos sub_q']
      by blast

    have sort_t': "term_sort t' = term_sort (x \<cdot>v \<sigma>\<^sub>1)"
      unfolding t'_def
      using q'_pos sub_q' sort_replace_at sort_subst sorted_trsD[OF sorted_R lr\<^sub>2]
      by simp

    have x_\<sigma>': "x \<cdot>v \<sigma>' = t'"
      unfolding \<sigma>'_def
      using
        apply_subst.subst_update_same[OF vars_exist] sort_t'
        apply_subst.sort_apply_subst[OF vars_exist]
      by simp

    have others: "(y \<cdot>v \<sigma>\<^sub>1, y \<cdot>v \<sigma>') \<in> (rewrite R)\<^sup>*" for y
    proof (cases "y = x")
      case True

      show ?thesis
        unfolding True
        using step_x x_\<sigma>'
        by blast
    next
      case False

      have "y \<cdot>v \<sigma>' = y \<cdot>v \<sigma>\<^sub>1"
        unfolding \<sigma>'_def
        using apply_subst.subst_update_other[OF vars_exist] False
        by simp

      then show ?thesis
        by simp
    qed

    have u_steps: "(u, r\<^sub>1 \<cdot>t \<sigma>') \<in> (rewrite R)\<^sup>*"
      unfolding u
      using subst_rewrites_imp_rewrites[OF sorted_R] others
      by blast

    have root: "(l\<^sub>1 \<cdot>t \<sigma>', r\<^sub>1 \<cdot>t \<sigma>') \<in> root_rewrite P"
      using root_rewriteI[OF lr\<^sub>1]
      by blast

    have s_replace: "s = (l\<^sub>1 \<cdot>t \<sigma>\<^sub>1)\<lbrakk>q \<leftarrow> t'\<rbrakk>"
      unfolding s t p_q t'_def
      using replace_at_append q positions_subst sub_q t
      by simp

    have fit: "term_sort t' = term_sort ((l\<^sub>1 \<cdot>t \<sigma>\<^sub>1) !\<^sub>t q)"
      using sort_t' sub_q t
      by simp

    have s_steps: "(s, l\<^sub>1 \<cdot>t \<sigma>') \<in> (rewrite R)\<^sup>*"
      unfolding s_replace
      using variable_overlap_rewrites[OF sorted_R q x fit x_\<sigma>' others]
      by blast

    show ?thesis
      using s_steps root u_steps
      by blast
  qed
qed

lemma critical_peaks_main_root:
  assumes
    sorted: "sorted_trs R" and
    tu: "(t, u) \<in> root_rewrite R" and
    ts: "(t, s) \<in> rewrite R"
  shows
    "(s, u) \<in> (rewrite R)\<^sup>\<down> \<or>
      (\<exists>l m r \<rho>. s = l \<cdot>t \<rho> \<and> t = m \<cdot>t \<rho> \<and> u = r \<cdot>t \<rho> \<and> (l, m, r) \<in> critical_peaks R R)"
proof -

  have "(rewrite R)\<^sup>* O root_rewrite R O ((rewrite R)\<^sup>*)\<inverse> \<subseteq> (rewrite R)\<^sup>\<down>"
  proof (rule subsetI)
    fix z
    assume "z \<in> (rewrite R)\<^sup>* O root_rewrite R O ((rewrite R)\<^sup>*)\<inverse>"

    then obtain a c w\<^sub>1 w\<^sub>2 where
      z: "z = (a, c)" and
      a_w\<^sub>1: "(a, w\<^sub>1) \<in> (rewrite R)\<^sup>*" and
      w\<^sub>1_w\<^sub>2: "(w\<^sub>1, w\<^sub>2) \<in> root_rewrite R" and
      c_w\<^sub>2: "(c, w\<^sub>2) \<in> (rewrite R)\<^sup>*"
      by blast

    have "(a, w\<^sub>2) \<in> (rewrite R)\<^sup>*"
      using a_w\<^sub>1 w\<^sub>1_w\<^sub>2 root_rewrite_subset_rewrite rtrancl_into_rtrancl subsetD
      by meson

    then show "z \<in> (rewrite R)\<^sup>\<down>"
      unfolding z
      using c_w\<^sub>2 joinI
      by blast
  qed

  then show ?thesis
    using critical_peaks_main[OF sorted sorted tu ts]
    by blast
qed

text \<open>Joinability lifts into a surrounding term: rewrite both replaced subterms to the common reduct
  in place.\<close>

lemma join_lift:
  assumes
    sorted: "sorted_trs R" and
    p: "p \<in> positions t" and
    sort_s: "term_sort s = term_sort (t !\<^sub>t p)" and
    sort_s': "term_sort s' = term_sort (t !\<^sub>t p)" and
    join: "(s, s') \<in> (rewrite R)\<^sup>\<down>"
  shows "(t\<lbrakk>p \<leftarrow> s\<rbrakk>, t\<lbrakk>p \<leftarrow> s'\<rbrakk>) \<in> (rewrite R)\<^sup>\<down>"
proof -

  obtain u where "(s, u) \<in> (rewrite R)\<^sup>*" and "(s', u) \<in> (rewrite R)\<^sup>*"
    using join
    by blast

  then have
    "(t\<lbrakk>p \<leftarrow> s\<rbrakk>, t\<lbrakk>p \<leftarrow> u\<rbrakk>) \<in> (rewrite R)\<^sup>*"
    "(t\<lbrakk>p \<leftarrow> s'\<rbrakk>, t\<lbrakk>p \<leftarrow> u\<rbrakk>) \<in> (rewrite R)\<^sup>*"
    using rewrites_replace_at[OF sorted _ p] sort_s sort_s'
    by blast+

  then show ?thesis
    by (rule joinI)
qed

lemma critical_peaks_main_step:
  assumes
    sorted: "sorted_trs R" and
    tu: "(t, u) \<in> rewrite R" and
    ts: "(t, s) \<in> rewrite R"
  shows
    "(s, u) \<in> (rewrite R)\<^sup>\<down> \<or>
      (\<exists>p l m r \<rho>. p \<in> positions t \<and> t !\<^sub>t p = m \<cdot>t \<rho> \<and>
         s = t\<lbrakk>p \<leftarrow> l \<cdot>t \<rho>\<rbrakk> \<and> u = t\<lbrakk>p \<leftarrow> r \<cdot>t \<rho>\<rbrakk> \<and>
         ((l, m, r) \<in> critical_peaks R R \<or> (r, m, l) \<in> critical_peaks R R))"
proof -

  obtain p\<^sub>1 l\<^sub>1 r\<^sub>1 \<omega>\<^sub>1 where
    lr\<^sub>1: "(l\<^sub>1, r\<^sub>1) \<in> R" and
    p\<^sub>1: "p\<^sub>1 \<in> positions t" and
    sub\<^sub>1: "t !\<^sub>t p\<^sub>1 = l\<^sub>1 \<cdot>t \<omega>\<^sub>1" and
    u: "u = t\<lbrakk>p\<^sub>1 \<leftarrow> r\<^sub>1 \<cdot>t \<omega>\<^sub>1\<rbrakk>"
    using rewriteE[OF tu]
    by metis

  obtain p\<^sub>2 l\<^sub>2 r\<^sub>2 \<omega>\<^sub>2 where
    lr\<^sub>2: "(l\<^sub>2, r\<^sub>2) \<in> R" and
    p\<^sub>2: "p\<^sub>2 \<in> positions t" and
    sub\<^sub>2: "t !\<^sub>t p\<^sub>2 = l\<^sub>2 \<cdot>t \<omega>\<^sub>2" and
    s: "s = t\<lbrakk>p\<^sub>2 \<leftarrow> r\<^sub>2 \<cdot>t \<omega>\<^sub>2\<rbrakk>"
    using rewriteE[OF ts]
    by metis

  consider
    (below) q where "p\<^sub>2 = p\<^sub>1 @ q" |
    (above) q where "p\<^sub>1 = p\<^sub>2 @ q" |
    (parallel) "p\<^sub>1 \<bottom> p\<^sub>2"
    using pos_cases prefix_def strict_prefix_def
    by meson

  then show ?thesis
  proof cases
    case (below q)

    let ?t' = "t !\<^sub>t p\<^sub>1"
    let ?u' = "r\<^sub>1 \<cdot>t \<omega>\<^sub>1"
    let ?s' = "?t'\<lbrakk>q \<leftarrow> r\<^sub>2 \<cdot>t \<omega>\<^sub>2\<rbrakk>"

    have q: "q \<in> positions ?t'"
      using below p\<^sub>1 p\<^sub>2 positions_append
      by blast

    have sub_q: "?t' !\<^sub>t q = l\<^sub>2 \<cdot>t \<omega>\<^sub>2"
      using below p\<^sub>1 sub\<^sub>2 subterm_at_append
      by simp

    have tu': "(?t', ?u') \<in> root_rewrite R"
      using root_rewriteI[OF lr\<^sub>1 sub\<^sub>1]
      by blast

    have ts': "(?t', ?s') \<in> rewrite R"
      using rewriteI[OF lr\<^sub>2 q sub_q]
      by blast

    have s_replace: "s = t\<lbrakk>p\<^sub>1 \<leftarrow> ?s'\<rbrakk>"
      unfolding s below
      using replace_at_append p\<^sub>1
      by simp

    from critical_peaks_main_root[OF sorted tu' ts'] show ?thesis
    proof
      assume join: "(?s', ?u') \<in> (rewrite R)\<^sup>\<down>"

      have "term_sort ?s' = term_sort ?t'"
        using rewrite_sort[OF sorted ts'] .

      moreover have "term_sort ?u' = term_sort ?t'"
        using rewrite_sort[OF sorted] tu' root_rewrite_subset_rewrite
        by blast

      ultimately have "(t\<lbrakk>p\<^sub>1 \<leftarrow> ?s'\<rbrakk>, t\<lbrakk>p\<^sub>1 \<leftarrow> ?u'\<rbrakk>) \<in> (rewrite R)\<^sup>\<down>"
        using join_lift[OF sorted p\<^sub>1 _ _ join]
        by blast

      then show ?thesis
        using s_replace u
        by simp
    next
      assume
        "\<exists>l m r \<rho>. ?s' = l \<cdot>t \<rho> \<and> ?t' = m \<cdot>t \<rho> \<and> ?u' = r \<cdot>t \<rho> \<and>
          (l, m, r) \<in> critical_peaks R R"

      then show ?thesis
        using p\<^sub>1 s_replace u
        by metis
    qed
  next
    case (above q)

    let ?t' = "t !\<^sub>t p\<^sub>2"
    let ?s' = "r\<^sub>2 \<cdot>t \<omega>\<^sub>2"
    let ?u' = "?t'\<lbrakk>q \<leftarrow> r\<^sub>1 \<cdot>t \<omega>\<^sub>1\<rbrakk>"

    have q: "q \<in> positions ?t'"
      using above p\<^sub>1 p\<^sub>2 positions_append
      by blast

    have sub_q: "?t' !\<^sub>t q = l\<^sub>1 \<cdot>t \<omega>\<^sub>1"
      using above p\<^sub>2 sub\<^sub>1 subterm_at_append
      by simp

    have ts': "(?t', ?s') \<in> root_rewrite R"
      using root_rewriteI[OF lr\<^sub>2 sub\<^sub>2]
      by blast

    have tu': "(?t', ?u') \<in> rewrite R"
      using rewriteI[OF lr\<^sub>1 q sub_q]
      by blast

    have u_replace: "u = t\<lbrakk>p\<^sub>2 \<leftarrow> ?u'\<rbrakk>"
      unfolding u above
      using replace_at_append p\<^sub>2
      by simp

    from critical_peaks_main_root[OF sorted ts' tu'] show ?thesis
    proof
      assume join: "(?u', ?s') \<in> (rewrite R)\<^sup>\<down>"

      have "term_sort ?s' = term_sort ?t'"
        using rewrite_sort[OF sorted] ts' root_rewrite_subset_rewrite
        by blast

      moreover have "term_sort ?u' = term_sort ?t'"
        using rewrite_sort[OF sorted tu'] .

      moreover have "(?s', ?u') \<in> (rewrite R)\<^sup>\<down>"
        using join
        by (rule join_sym)

      ultimately have "(t\<lbrakk>p\<^sub>2 \<leftarrow> ?s'\<rbrakk>, t\<lbrakk>p\<^sub>2 \<leftarrow> ?u'\<rbrakk>) \<in> (rewrite R)\<^sup>\<down>"
        using join_lift[OF sorted p\<^sub>2]
        by blast

      then show ?thesis
        using u_replace s
        by simp
    next
      assume
        "\<exists>l m r \<rho>. ?u' = l \<cdot>t \<rho> \<and> ?t' = m \<cdot>t \<rho> \<and> ?s' = r \<cdot>t \<rho> \<and>
          (l, m, r) \<in> critical_peaks R R"

      then show ?thesis
        using p\<^sub>2 u_replace s
        by metis
    qed
  next
    case parallel

    have sort\<^sub>1: "term_sort (r\<^sub>1 \<cdot>t \<omega>\<^sub>1) = term_sort (t !\<^sub>t p\<^sub>1)"
      using sub\<^sub>1 sort_subst sorted_trsD[OF sorted lr\<^sub>1]
      by simp

    have sort\<^sub>2: "term_sort (r\<^sub>2 \<cdot>t \<omega>\<^sub>2) = term_sort (t !\<^sub>t p\<^sub>2)"
      using sub\<^sub>2 sort_subst sorted_trsD[OF sorted lr\<^sub>2]
      by simp

    have "(u, u\<lbrakk>p\<^sub>2 \<leftarrow> r\<^sub>2 \<cdot>t \<omega>\<^sub>2\<rbrakk>) \<in> rewrite R"
      unfolding u
      using parallel_rewrite[OF sorted parallel p\<^sub>1 p\<^sub>2 sub\<^sub>2 lr\<^sub>2 sort\<^sub>1]
      by blast

    moreover have "(s, s\<lbrakk>p\<^sub>1 \<leftarrow> r\<^sub>1 \<cdot>t \<omega>\<^sub>1\<rbrakk>) \<in> rewrite R"
      unfolding s
      using parallel_rewrite[OF sorted _ p\<^sub>2 p\<^sub>1 sub\<^sub>1 lr\<^sub>1 sort\<^sub>2] parallel_pos_sym[OF parallel]
      by blast

    moreover have "u\<lbrakk>p\<^sub>2 \<leftarrow> r\<^sub>2 \<cdot>t \<omega>\<^sub>2\<rbrakk> = s\<lbrakk>p\<^sub>1 \<leftarrow> r\<^sub>1 \<cdot>t \<omega>\<^sub>1\<rbrakk>"
      unfolding u s
      using parallel_replace_at[OF parallel p\<^sub>1 p\<^sub>2 sort\<^sub>1 sort\<^sub>2]
      by blast

    ultimately show ?thesis
      using joinI r_into_rtrancl
      by auto
  qed
qed


subsection \<open>From peaks to pairs\<close>

lemma critical_peak_steps:
  assumes "(s, m, u) \<in> critical_peaks P R"
  shows "(m, s) \<in> rewrite R" and "(m, u) \<in> root_rewrite P" and "(m, u) \<in> rewrite P"
proof -

  obtain l r l' r' p \<rho> \<mu>\<^sub>1 \<mu>\<^sub>2 where
    lr: "(l, r) \<in> P" and
    lr': "(l', r') \<in> R" and
    p: "p \<in> positions l" and
    mgu: "mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)" and
    s: "s = (l \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>t \<mu>\<^sub>2\<rbrakk>" and
    m: "m = l \<cdot>t \<mu>\<^sub>1" and
    u: "u = r \<cdot>t \<mu>\<^sub>1"
    using assms
    unfolding critical_peaks_def
    by blast

  show "(m, u) \<in> root_rewrite P"
    unfolding m u
    using root_rewriteI[OF lr]
    by blast

  then show "(m, u) \<in> rewrite P"
    using root_rewrite_subset_rewrite
    by blast

  have p_\<mu>\<^sub>1: "p \<in> positions (l \<cdot>t \<mu>\<^sub>1)"
    using positions_subst p
    by blast

  have "(l \<cdot>t \<mu>\<^sub>1) !\<^sub>t p = l' \<cdot>t \<mu>\<^sub>2"
    using subterm_at_subst p mgu_renamed_apart_sound[OF mgu]
    by simp

  then show "(m, s) \<in> rewrite R"
    unfolding m s
    using rewriteI[OF lr' p_\<mu>\<^sub>1]
    by blast
qed

lemma critical_pairs_main:
  assumes
    sorted: "sorted_trs R" and
    st\<^sub>1: "(s, t\<^sub>1) \<in> rewrite R" and
    st\<^sub>2: "(s, t\<^sub>2) \<in> rewrite R"
  shows
    "(t\<^sub>1, t\<^sub>2) \<in> (rewrite R)\<^sup>\<down> \<or>
      (\<exists>p b l r \<rho>. p \<in> positions s \<and>
         t\<^sub>1 = s\<lbrakk>p \<leftarrow> l \<cdot>t \<rho>\<rbrakk> \<and> t\<^sub>2 = s\<lbrakk>p \<leftarrow> r \<cdot>t \<rho>\<rbrakk> \<and>
         term_sort (l \<cdot>t \<rho>) = term_sort (s !\<^sub>t p) \<and>
         term_sort (r \<cdot>t \<rho>) = term_sort (s !\<^sub>t p) \<and>
         ((b, l, r) \<in> critical_pairs R R \<or> (b, r, l) \<in> critical_pairs R R))"
proof -

  from critical_peaks_main_step[OF sorted st\<^sub>2 st\<^sub>1] show ?thesis
  proof
    assume "(t\<^sub>1, t\<^sub>2) \<in> (rewrite R)\<^sup>\<down>"

    then show ?thesis
      by blast
  next
    assume
      "\<exists>p l m r \<rho>. p \<in> positions s \<and> s !\<^sub>t p = m \<cdot>t \<rho> \<and>
        t\<^sub>1 = s\<lbrakk>p \<leftarrow> l \<cdot>t \<rho>\<rbrakk> \<and> t\<^sub>2 = s\<lbrakk>p \<leftarrow> r \<cdot>t \<rho>\<rbrakk> \<and>
        ((l, m, r) \<in> critical_peaks R R \<or> (r, m, l) \<in> critical_peaks R R)"

    then obtain p l m r \<rho> where
      p: "p \<in> positions s" and
      sub: "s !\<^sub>t p = m \<cdot>t \<rho>" and
      t\<^sub>1: "t\<^sub>1 = s\<lbrakk>p \<leftarrow> l \<cdot>t \<rho>\<rbrakk>" and
      t\<^sub>2: "t\<^sub>2 = s\<lbrakk>p \<leftarrow> r \<cdot>t \<rho>\<rbrakk>" and
      peak: "(l, m, r) \<in> critical_peaks R R \<or> (r, m, l) \<in> critical_peaks R R"
      by blast

    have sort_l: "term_sort l = term_sort m" and sort_r: "term_sort r = term_sort m"
      using peak critical_peak_steps rewrite_sort[OF sorted]
      by auto

    have "term_sort (l \<cdot>t \<rho>) = term_sort (s !\<^sub>t p)"
      using sort_l sub sort_subst
      by simp

    moreover have "term_sort (r \<cdot>t \<rho>) = term_sort (s !\<^sub>t p)"
      using sort_r sub sort_subst
      by simp

    moreover obtain b where "(b, l, r) \<in> critical_pairs R R \<or> (b, r, l) \<in> critical_pairs R R"
      using peak critical_peak_to_pair
      by blast

    ultimately show ?thesis
      using p t\<^sub>1 t\<^sub>2
      by blast
  qed
qed

lemma critical_pairs_imp_WCR:
  assumes
    sorted: "sorted_trs R" and
    join: "\<And>b l r. (b, l, r) \<in> critical_pairs R R \<Longrightarrow> (l, r) \<in> (rewrite R)\<^sup>\<down>"
  shows "WCR (rewrite R)"
proof -

  have "(t\<^sub>1, t\<^sub>2) \<in> (rewrite R)\<^sup>\<down>"
    if st\<^sub>1: "(s, t\<^sub>1) \<in> rewrite R" and st\<^sub>2: "(s, t\<^sub>2) \<in> rewrite R" for s t\<^sub>1 t\<^sub>2
  proof -

    from critical_pairs_main[OF sorted st\<^sub>1 st\<^sub>2] show ?thesis
    proof
      assume "(t\<^sub>1, t\<^sub>2) \<in> (rewrite R)\<^sup>\<down>"

      then show ?thesis .
    next
      assume
        "\<exists>p b l r \<rho>. p \<in> positions s \<and>
          t\<^sub>1 = s\<lbrakk>p \<leftarrow> l \<cdot>t \<rho>\<rbrakk> \<and> t\<^sub>2 = s\<lbrakk>p \<leftarrow> r \<cdot>t \<rho>\<rbrakk> \<and>
          term_sort (l \<cdot>t \<rho>) = term_sort (s !\<^sub>t p) \<and>
          term_sort (r \<cdot>t \<rho>) = term_sort (s !\<^sub>t p) \<and>
          ((b, l, r) \<in> critical_pairs R R \<or> (b, r, l) \<in> critical_pairs R R)"

      then obtain p b l r \<rho> where
        p: "p \<in> positions s" and
        t\<^sub>1: "t\<^sub>1 = s\<lbrakk>p \<leftarrow> l \<cdot>t \<rho>\<rbrakk>" and
        t\<^sub>2: "t\<^sub>2 = s\<lbrakk>p \<leftarrow> r \<cdot>t \<rho>\<rbrakk>" and
        sort_l: "term_sort (l \<cdot>t \<rho>) = term_sort (s !\<^sub>t p)" and
        sort_r: "term_sort (r \<cdot>t \<rho>) = term_sort (s !\<^sub>t p)" and
        pair: "(b, l, r) \<in> critical_pairs R R \<or> (b, r, l) \<in> critical_pairs R R"
        by blast

      have "(l, r) \<in> (rewrite R)\<^sup>\<down>"
        using pair join join_sym
        by blast

      then obtain w where "(l, w) \<in> (rewrite R)\<^sup>*" and "(r, w) \<in> (rewrite R)\<^sup>*"
        by blast

      then have "(l \<cdot>t \<rho>, r \<cdot>t \<rho>) \<in> (rewrite R)\<^sup>\<down>"
        using rewrites_subst[OF sorted] joinI
        by blast

      then show ?thesis
        unfolding t\<^sub>1 t\<^sub>2
        using join_lift[OF sorted p sort_l sort_r]
        by blast
    qed
  qed

  then show ?thesis
    unfolding WCR_on_def
    by blast
qed

lemma critical_pairs_fork:
  assumes "(b, l, r) \<in> critical_pairs R R"
  shows "(r, l) \<in> (rewrite R)\<inverse> O rewrite R"
proof -

  obtain l\<^sub>0 r\<^sub>0 l' r' p \<rho> \<mu>\<^sub>1 \<mu>\<^sub>2 where
    lr\<^sub>0: "(l\<^sub>0, r\<^sub>0) \<in> R" and
    lr': "(l', r') \<in> R" and
    p: "p \<in> positions l\<^sub>0" and
    nonvar: "\<not> is_var (l\<^sub>0 !\<^sub>t p)" and
    apart: "renames_apart \<rho> (rule_vars l\<^sub>0 r\<^sub>0) (rule_vars l' r')" and
    mgu: "mgu_renamed_apart \<rho> (l\<^sub>0 !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)" and
    l: "l = (l\<^sub>0 \<cdot>t \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>t \<mu>\<^sub>2\<rbrakk>" and
    r: "r = r\<^sub>0 \<cdot>t \<mu>\<^sub>1"
    using assms
    unfolding critical_pairs_def
    by blast

  have "(l, l\<^sub>0 \<cdot>t \<mu>\<^sub>1, r) \<in> critical_peaks R R"
    using critical_peaksI[OF lr\<^sub>0 lr' p nonvar apart mgu l refl r]
    by blast

  then have "(l\<^sub>0 \<cdot>t \<mu>\<^sub>1, l) \<in> rewrite R" and "(l\<^sub>0 \<cdot>t \<mu>\<^sub>1, r) \<in> rewrite R"
    using critical_peak_steps
    by blast+

  then show ?thesis
    by blast
qed

lemma critical_pairs_complete:
  assumes "(b, l, r) \<in> critical_pairs R R" "(l, r) \<notin> (rewrite R)\<^sup>\<down>"
  shows "\<not> WCR (rewrite R)"
proof (rule notI)
  assume "WCR (rewrite R)"

  moreover obtain m where "(m, l) \<in> rewrite R" and "(m, r) \<in> rewrite R"
    using critical_pairs_fork[OF assms(1)]
    by blast

  ultimately have "(l, r) \<in> (rewrite R)\<^sup>\<down>"
    unfolding WCR_on_def
    by blast

  then show False
    using assms(2)
    by blast
qed

theorem critical_pair_lemma:
  assumes "sorted_trs R"
  shows "WCR (rewrite R) \<longleftrightarrow> (\<forall>(b, s, u) \<in> critical_pairs R R. (s, u) \<in> (rewrite R)\<^sup>\<down>)"
proof (rule iffI)
  assume "WCR (rewrite R)"

  then show "\<forall>(b, s, u) \<in> critical_pairs R R. (s, u) \<in> (rewrite R)\<^sup>\<down>"
    using critical_pairs_complete
    by blast
next
  assume "\<forall>(b, s, u) \<in> critical_pairs R R. (s, u) \<in> (rewrite R)\<^sup>\<down>"

  then show "WCR (rewrite R)"
    using critical_pairs_imp_WCR[OF assms]
    by fast
qed

end

end
