theory Sorted_Free_Term_Positions
  imports
    Rigid_Sorted_Free_Term
    First_Order_Terms.Position
begin


section \<open>Positions in sorted free terms\<close>

context rigid_sorted_free_term
begin


subsection \<open>Positions and subterms\<close>

primrec subterm_at_opt :: "'t \<Rightarrow> pos \<Rightarrow> 't option" where
  "subterm_at_opt t [] = Some t"
| "subterm_at_opt t (i # p) =
    (if i < length (term_args t) then subterm_at_opt (term_args t ! i) p else None)"

definition positions :: "'t \<Rightarrow> pos set" where
  "positions t = {p. subterm_at_opt t p \<noteq> None}"

definition subterm_at :: "'t \<Rightarrow> pos \<Rightarrow> 't" (infixl \<open>!\<^sub>t\<close> 64) where
  "t !\<^sub>t p = the (subterm_at_opt t p)"

lemma Nil_in_positions [simp]: "[] \<in> positions t"
  unfolding positions_def
  by simp

lemma Cons_in_positions [simp]:
  "i # p \<in> positions t \<longleftrightarrow> i < length (term_args t) \<and> p \<in> positions (term_args t ! i)"
  unfolding positions_def
  by simp

lemma positions_return:
  assumes vars_exist
  shows "positions (return x) = {[]}"
proof -

  have "p = []" if p: "p \<in> positions (return x)" for p
    using that assms
    by (cases p) (simp_all add: p assms)

  then show ?thesis
    by auto
qed

lemma subterm_at_Nil [simp]: "t !\<^sub>t [] = t"
  unfolding subterm_at_def
  by simp

lemma subterm_at_Cons [simp]:
  "i < length (term_args t) \<Longrightarrow> t !\<^sub>t (i # p) = (term_args t ! i) !\<^sub>t p"
  unfolding subterm_at_def
  by simp

lemma positions_induct [consumes 1, case_names Nil Cons]:
  assumes
    "p \<in> positions t"
    "\<And>t. P t []"
    "\<And>n i p.
      i < length (node_args n) \<Longrightarrow>
      p \<in> positions (node_args n ! i) \<Longrightarrow>
      P (node_args n ! i) p \<Longrightarrow>
      P (Node n) (i # p)"
  shows "P t p"
  using assms(1)
proof (induction p arbitrary: t)
  case Nil

  show ?case
    by (rule assms(2))
next
  case (Cons i p)

  obtain n where t: "t = Node n"
    using Cons.prems term_args_lengthE
    by auto

  have i: "i < length (node_args n)" and p: "p \<in> positions (node_args n ! i)"
    using Cons.prems
    unfolding t
    by simp_all

  show ?case
    unfolding t
    using assms(3)[OF i p Cons.IH[OF p]] .
qed

lemma positions_append:
  "p \<in> positions t \<Longrightarrow> p @ p' \<in> positions t \<longleftrightarrow> p' \<in> positions (t !\<^sub>t p)"
  by (induction p arbitrary: t) simp_all

lemma subterm_at_append:
  "p \<in> positions t \<Longrightarrow> t !\<^sub>t (p @ p') = t !\<^sub>t p !\<^sub>t p'"
  by (induction p arbitrary: t) simp_all

lemma trancl_child_subterm_at:
  assumes "p \<in> positions t" "p \<noteq> []"
  shows "(t !\<^sub>t p, t) \<in> child\<^sup>+"
  using assms
proof (induction p arbitrary: t)
  case Nil

  then show ?case
    by simp
next
  case (Cons i p)

  have p: "p \<in> positions (term_args t ! i)"
    using Cons
    by simp

  have child: "(term_args t ! i, t) \<in> child"
    using term_args_child Cons
    by simp

  show ?case
  proof (cases "p = []")
    case True

    then show ?thesis
      using child Cons(2)
      by fastforce
  next
    case False

    have "(term_args t ! i !\<^sub>t p, t) \<in> child\<^sup>+"
      using Cons.IH[OF p False] child
      by (rule trancl_into_trancl)

    then show ?thesis
      using Cons.prems(1)
      by simp
  qed
qed

lemma occurs_var_position:
  assumes "occurs_var x t"
  shows "\<exists>p \<in> positions t. t !\<^sub>t p = return x"
  using assms
proof (induction rule: occurs_var.induct)
  case (return x)

  show ?case
    using Nil_in_positions subterm_at_Nil
    by blast
next
  case (Node t n x)

  obtain p where p: "p \<in> positions t" and t_p: "t !\<^sub>t p = return x"
    using Node.IH
    by blast

  obtain i where i: "i < length (node_args n)" and t: "node_args n ! i = t"
    using Node.hyps(1) to_set_node_args
    by (metis in_set_conv_nth)

  have "i # p \<in> positions (Node n)"
    by (simp add: i p t)

  moreover have "Node n !\<^sub>t (i # p) = return x"
    by (simp add: i t t_p)

  ultimately show ?case
    by blast
qed

lemma positions_prefix: "p @ p' \<in> positions t \<Longrightarrow> p \<in> positions t"
  by (induction p arbitrary: t) simp_all

lemma parallel_positions_induct [consumes 3, case_names base step]:
  assumes
    "p\<^sub>1 \<bottom> p\<^sub>2"
    "p\<^sub>1 \<in> positions t"
    "p\<^sub>2 \<in> positions t"
    "\<And>n i\<^sub>1 i\<^sub>2 p\<^sub>1 p\<^sub>2.
      i\<^sub>1 \<noteq> i\<^sub>2 \<Longrightarrow>
      i\<^sub>1 < length (node_args n) \<Longrightarrow>
      i\<^sub>2 < length (node_args n) \<Longrightarrow>
      p\<^sub>1 \<in> positions (node_args n ! i\<^sub>1) \<Longrightarrow>
      p\<^sub>2 \<in> positions (node_args n ! i\<^sub>2) \<Longrightarrow>
      P (Node n) (i\<^sub>1 # p\<^sub>1) (i\<^sub>2 # p\<^sub>2)" and
    "\<And>n i p\<^sub>1 p\<^sub>2.
      p\<^sub>1 \<bottom> p\<^sub>2 \<Longrightarrow>
      i < length (node_args n) \<Longrightarrow>
      p\<^sub>1 \<in> positions (node_args n ! i) \<Longrightarrow>
      p\<^sub>2 \<in> positions (node_args n ! i) \<Longrightarrow>
      P (node_args n ! i) p\<^sub>1 p\<^sub>2 \<Longrightarrow>
      P (Node n) (i # p\<^sub>1) (i # p\<^sub>2)"
  shows "P t p\<^sub>1 p\<^sub>2"
  using assms(1-3)
proof (induction p\<^sub>1 arbitrary: t p\<^sub>2)
  case Nil

  then show ?case
    by simp
next
  case (Cons i\<^sub>1 p\<^sub>1)

  obtain i\<^sub>2 p\<^sub>2' where p\<^sub>2: "p\<^sub>2 = i\<^sub>2 # p\<^sub>2'"
    using Cons.prems(1)
    by (cases p\<^sub>2) auto

  obtain n where t: "t = Node n"
    using Cons.prems(2) term_args_lengthE
    by auto

  have i\<^sub>1: "i\<^sub>1 < length (node_args n)" and p\<^sub>1: "p\<^sub>1 \<in> positions (node_args n ! i\<^sub>1)"
    using Cons.prems(2)
    unfolding t
    by simp_all

  have i\<^sub>2: "i\<^sub>2 < length (node_args n)" and p\<^sub>2': "p\<^sub>2' \<in> positions (node_args n ! i\<^sub>2)"
    using Cons.prems(3)
    unfolding t p\<^sub>2
    by simp_all

  show ?case
  proof (cases "i\<^sub>1 = i\<^sub>2")
    case True

    have "p\<^sub>1 \<bottom> p\<^sub>2'"
      using Cons.prems(1)
      unfolding p\<^sub>2 True
      by (rule parallel_cancel)

    then show ?thesis
      using assms(5) Cons.IH i\<^sub>1 p\<^sub>1 p\<^sub>2'
      unfolding t p\<^sub>2 True
      by blast
  next
    case False

    then show ?thesis
      using assms(4) i\<^sub>1 i\<^sub>2 p\<^sub>1 p\<^sub>2'
      unfolding t p\<^sub>2
      by blast
  qed
qed

lemma positions_subst: "p \<in> positions t \<Longrightarrow> p \<in> positions (t \<cdot>t \<sigma>)"
  by (induction t p rule: positions_induct) simp_all

lemma subterm_at_subst: "p \<in> positions t \<Longrightarrow> (t \<cdot>t \<sigma>) !\<^sub>t p = (t !\<^sub>t p) \<cdot>t \<sigma>"
  by (induction t p rule: positions_induct) simp_all

lemma pos_into_subst:
  "p \<in> positions (l \<cdot>t \<sigma>) \<Longrightarrow> \<not> (p \<in> positions l \<and> \<not> is_var (l !\<^sub>t p)) \<Longrightarrow>
    \<exists>q q' x. p = q @ q' \<and> q \<in> positions l \<and> out (l !\<^sub>t q) = Inl x"
proof (induction p arbitrary: l)
  case Nil

  then show ?case
    by (simp add: isl_def)
next
  case (Cons i p)

  show ?case
  proof (cases "out l")
    case (Inl x)

    then show ?thesis
      by fastforce
  next
    case (Inr n)

    then have l: "l = Node n"
      by (rule out_Inr_imp_Node)

    have args_subst: "term_args (l \<cdot>t \<sigma>) = map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n)"
      unfolding l
      by simp

    have i: "i < length (node_args n)"
      by (metis Cons.prems(1) Cons_in_positions args_subst length_map)

    have p\<sigma>: "p \<in> positions (node_args n ! i \<cdot>t \<sigma>)"
      by (metis Cons.prems(1) Cons_in_positions args_subst i nth_map)

    have not_var: "\<not> (p \<in> positions (node_args n ! i) \<and> \<not> is_var ((node_args n ! i) !\<^sub>t p))"
      using Cons.prems(2) i l
      by force

    obtain q q' x where
      q: "p = q @ q'" and
      q_in_positions: "q \<in> positions (node_args n ! i)" and
      q_var: "out ((node_args n ! i) !\<^sub>t q) = Inl x"
      using Cons.IH[OF p\<sigma> not_var]
      by blast

    show ?thesis
      by (metis Cons_in_positions append_Cons term_args_Node i l q q_in_positions q_var
          subterm_at_Cons)
  qed
qed

end

locale sorted_free_term_positions =
  rigid_sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  positioned_node_functor where
    map_node = map_node and term_sort = term_sort and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin


subsection \<open>Replacement\<close>

primrec replace_at :: "'t \<Rightarrow> pos \<Rightarrow> 't \<Rightarrow> 't" (\<open>_\<lbrakk>_ \<leftarrow> _\<rbrakk>\<close> [70, 0, 50] 70) where
  "t\<lbrakk>[] \<leftarrow> t'\<rbrakk> = t'"
| "t\<lbrakk>i # p \<leftarrow> t'\<rbrakk> =
    (case out t of
      Inl _ \<Rightarrow> t
    | Inr n \<Rightarrow> Node (node_update n i ((node_args n ! i)\<lbrakk>p \<leftarrow> t'\<rbrakk>)))"

lemma replace_at_Node [simp]:
  "Node n\<lbrakk>i # p \<leftarrow> t\<rbrakk> = Node (node_update n i ((node_args n ! i)\<lbrakk>p \<leftarrow> t\<rbrakk>))"
  by simp

lemma sort_replace_at [simp]:
  assumes "p \<in> positions t" "term_sort t' = term_sort (t !\<^sub>t p)"
  shows "term_sort (t\<lbrakk>p \<leftarrow> t'\<rbrakk>) = term_sort t"
  using assms
  by (induction t p rule: positions_induct) simp_all

lemma subterm_at_replace_at [simp]:
  assumes "p \<in> positions t" "term_sort t' = term_sort (t !\<^sub>t p)"
  shows "t\<lbrakk>p \<leftarrow> t'\<rbrakk> !\<^sub>t p = t'"
  using assms
  by (induction t p rule: positions_induct) simp_all

lemma replace_at_subterm_at [simp]:
  assumes "p \<in> positions t"
  shows "t\<lbrakk>p \<leftarrow> t !\<^sub>t p\<rbrakk> = t"
  using assms
  by (induction t p rule: positions_induct) (simp_all add: node_eq_iff)

lemma positions_replace_at:
  assumes "p \<in> positions t" "term_sort t' = term_sort (t !\<^sub>t p)"
  shows "p \<in> positions (t\<lbrakk>p \<leftarrow> t'\<rbrakk>)"
  using assms
  by (induction t p rule: positions_induct) simp_all

lemma replace_at_replace_at [simp]:
  assumes
    "p \<in> positions t"
    "term_sort t' = term_sort (t !\<^sub>t p)"
    "term_sort t'' = term_sort (t !\<^sub>t p)"
  shows "t\<lbrakk>p \<leftarrow> t'\<rbrakk>\<lbrakk>p \<leftarrow> t''\<rbrakk> = t\<lbrakk>p \<leftarrow> t''\<rbrakk>"
  using assms
  by (induction t p rule: positions_induct) (simp_all add: node_update_overwrite)

lemma replace_at_append:
  assumes "p \<in> positions t"
  shows "t\<lbrakk>p @ p' \<leftarrow> t'\<rbrakk> = t\<lbrakk>p \<leftarrow> (t !\<^sub>t p)\<lbrakk>p' \<leftarrow> t'\<rbrakk>\<rbrakk>"
  using assms
  by (induction t p rule: positions_induct) simp_all


subsection \<open>Parallel positions\<close>

lemma parallel_positions_replace_at:
  assumes
    p\<^sub>1_p\<^sub>2: "p\<^sub>1 \<bottom> p\<^sub>2" and
    p\<^sub>1_in: "p\<^sub>1 \<in> positions t" and
    p\<^sub>2_in: "p\<^sub>2 \<in> positions t" and
    sort: "term_sort t' = term_sort (t !\<^sub>t p\<^sub>1)"
  shows "p\<^sub>2 \<in> positions (t\<lbrakk>p\<^sub>1 \<leftarrow> t'\<rbrakk>)"
  using assms
  by (induction t p\<^sub>1 p\<^sub>2 rule: parallel_positions_induct) simp_all

lemma parallel_subterm_at_replace_at:
  assumes
    p\<^sub>1_p\<^sub>2: "p\<^sub>1 \<bottom> p\<^sub>2" and
    p\<^sub>1_in: "p\<^sub>1 \<in> positions t" and
    p\<^sub>2_in: "p\<^sub>2 \<in> positions t" and
    sort: "term_sort t' = term_sort (t !\<^sub>t p\<^sub>1)"
  shows "t\<lbrakk>p\<^sub>1 \<leftarrow> t'\<rbrakk> !\<^sub>t p\<^sub>2 = t !\<^sub>t p\<^sub>2"
  using assms
  by (induction t p\<^sub>1 p\<^sub>2 rule: parallel_positions_induct) simp_all

lemma parallel_replace_at:
  assumes
    "p\<^sub>1 \<bottom> p\<^sub>2"
    "p\<^sub>1 \<in> positions t"
    "p\<^sub>2 \<in> positions t"
    "term_sort t' = term_sort (t !\<^sub>t p\<^sub>1)"
    "term_sort t'' = term_sort (t !\<^sub>t p\<^sub>2)"
  shows "t\<lbrakk>p\<^sub>1 \<leftarrow> t'\<rbrakk>\<lbrakk>p\<^sub>2 \<leftarrow> t''\<rbrakk> = t\<lbrakk>p\<^sub>2 \<leftarrow> t''\<rbrakk>\<lbrakk>p\<^sub>1 \<leftarrow> t'\<rbrakk>"
  using assms
  by
    (induction t p\<^sub>1 p\<^sub>2 rule: parallel_positions_induct)
    (simp_all add: node_update_swap node_update_overwrite parallel_positions_replace_at
      parallel_subterm_at_replace_at parallel_commute)

lemma replace_at_subst:
  assumes "p \<in> positions t" "term_sort t' = term_sort (t !\<^sub>t p)"
  shows "t\<lbrakk>p \<leftarrow> t'\<rbrakk> \<cdot>t \<sigma> = (t \<cdot>t \<sigma>)\<lbrakk>p \<leftarrow> t' \<cdot>t \<sigma>\<rbrakk>"
  using assms
  by
    (induction t p rule: positions_induct)
    (simp_all add: node_eq_iff map_update positions_subst subterm_at_subst)

end

end
