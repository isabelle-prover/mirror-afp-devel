theory Sorted_Free_Term_Generalization
  imports
    Rigid_Sorted_Free_Term
    Abstract_Substitution.Wellfounded_Generalization
    Monoid_Action.Multiset_Extra
begin


section \<open>Sizes of free terms\<close>

context rigid_sorted_free_term
begin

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

end
