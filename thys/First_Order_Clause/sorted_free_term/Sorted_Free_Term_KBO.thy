theory Sorted_Free_Term_KBO
  imports
    Sorted_Free_Term_Order
    Abstract_Reduction_Order.Compatible_Preordering
    Knuth_Bendix_Order.Lexicographic_Extension
begin


section \<open>The Knuth--Bendix order on sorted free terms\<close>

text \<open>The Knuth--Bendix order over a rigid node layer, following the formalization of the AFP entry
  Knuth\_Bendix\_Order: with a quasi-precedence and subterm coefficients, and with a strict
  precedence and all subterm coefficients 1 as its instance.\<close>


subsection \<open>Admissible weights\<close>

text \<open>Each shape has a weight and all variables have the same positive weight, which is at most the
  weight of any constant.\<close>

locale sorted_free_term_kbo_weights =
  rigid_sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" +
  fixes
    shape_weight :: "'shape \<Rightarrow> nat" and
    var_weight :: nat
  assumes
    var_weight_pos: "0 < var_weight" and
    var_weight_le_constant:
      "\<And>n. node_args n = [] \<Longrightarrow> var_weight \<le> shape_weight (node_shape n)"


subsection \<open>Quasi-precedences and subterm coefficients\<close>

text \<open>The precedence is a quasi-order \<open>\<preceq>\<^sub>p\<close> on the shapes whose strict part \<open>\<prec>\<^sub>p\<close> is well-founded,
  and in which a unary shape of weight zero is greatest. Each argument position of a shape has a
  positive subterm coefficient.\<close>

locale sorted_free_term_general_kbo =
  sorted_free_term_kbo_weights where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  prec: wellfounded_strict_order where less = less_prec +
  prec: preordering where less = less_prec and less_eq = less_eq_prec
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    less_prec :: "'shape \<Rightarrow> 'shape \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>p\<close> 50) and
    less_eq_prec :: "'shape \<Rightarrow> 'shape \<Rightarrow> bool" (infix \<open>\<preceq>\<^sub>p\<close> 50) +
  fixes
    scf :: "'shape \<Rightarrow> nat \<Rightarrow> nat"
  assumes
    weightless_unary_weakly_greatest:
      "\<And>n s. length (node_args n) = 1 \<Longrightarrow> shape_weight (node_shape n) = 0 \<Longrightarrow>
        s \<preceq>\<^sub>p node_shape n" and
    scf_pos: "\<And>n i. i < length (node_args n) \<Longrightarrow> 0 < scf (node_shape n) i"
begin

definition weight :: "'t \<Rightarrow> nat" where
  "weight =
    term_fold (\<lambda>_. var_weight) (\<lambda>s ws. shape_weight s + (\<Sum>i<length ws. scf s i * ws ! i))"

lemma weight_return [simp]: "vars_exist \<Longrightarrow> weight (return x) = var_weight"
  unfolding weight_def
  by simp

lemma weight_Node [simp]:
  "weight (Node n) =
    shape_weight (node_shape n) +
      (\<Sum>i<length (node_args n). scf (node_shape n) i * weight (node_args n ! i))"
  unfolding weight_def term_fold_Node
  by (intro arg_cong[where f = "\<lambda>x. shape_weight (node_shape n) + x"] sum.cong) simp_all

lemma weight_arg_le:
  assumes "i < length (node_args n)"
  shows "weight (node_args n ! i) \<le> weight (Node n)"
  using
    le_coefficient_sum[where f = "\<lambda>j. weight (node_args n ! j)" and c = "scf (node_shape n)",
      OF assms scf_pos]
  by simp

lemma var_weight_le_weight: "var_weight \<le> weight t"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by simp
next
  case (Node n)

  show ?case
  proof (cases "node_args n")
    case Nil

    then show ?thesis
      using var_weight_le_constant
      by simp
  next
    case (Cons u us)

    then have "var_weight \<le> weight (node_args n ! 0)"
      using Node.IH to_set_node_args[of n]
      by simp

    also have "\<dots> \<le> weight (Node n)"
      using Cons
      by (intro weight_arg_le) simp

    finally show ?thesis .
  qed
qed

lemma weight_pos: "0 < weight t"
  using var_weight_pos var_weight_le_weight
  by (rule less_le_trans)

lemma length_args_le_weight: "length (node_args n) \<le> weight (Node n)"
proof -

  have "length (node_args n) = (\<Sum>i<length (node_args n). 1)"
    by simp

  also have "\<dots> \<le> (\<Sum>i<length (node_args n). scf (node_shape n) i * weight (node_args n ! i))"
    using scf_pos weight_pos
    by (intro sum_mono) (simp add: Suc_le_eq)

  finally show ?thesis
    by simp
qed

text \<open>A node whose weight is at most that of one of its arguments is unary and has a weightless
  shape.\<close>

lemma weightless_unary_if_weight_le_arg:
  assumes i: "i < length (node_args n)" and le: "weight (Node n) \<le> weight (node_args n ! i)"
  shows "length (node_args n) = 1" and "shape_weight (node_shape n) = 0"
proof -

  let ?c = "scf (node_shape n)" and ?w = "\<lambda>j. weight (node_args n ! j)"

  have weight: "weight (Node n) =
    shape_weight (node_shape n) + ?c i * ?w i +
      (\<Sum>j\<in>{..<length (node_args n)} - {i}. ?c j * ?w j)"
    using sum.remove[of "{..<length (node_args n)}" i "\<lambda>j. ?c j * ?w j", OF finite_lessThan] i
    by simp

  have "?w i \<le> ?c i * ?w i"
    using scf_pos[OF i]
    by (cases "?c i") simp_all

  then have shape: "shape_weight (node_shape n) = 0" and
    rest: "(\<Sum>j\<in>{..<length (node_args n)} - {i}. ?c j * ?w j) = 0"
    using weight le
    by linarith+

  have only_i: "j = i" if "j < length (node_args n)" for j
  proof (rule ccontr)
    assume "j \<noteq> i"

    then have "?c j * ?w j = 0"
      using rest that
      by simp

    then show False
      using scf_pos[OF that] weight_pos[of "node_args n ! j"]
      by simp
  qed

  show "length (node_args n) = 1"
    using i only_i[of 0] only_i[of 1]
    by presburger

  show "shape_weight (node_shape n) = 0"
    by (rule shape)
qed

text \<open>A least shape is a constant of variable weight that is at most every other such constant in
  the precedence.\<close>

definition least :: "'shape \<Rightarrow> bool" where
  "least s \<longleftrightarrow> shape_weight s = var_weight \<and>
    (\<forall>m. node_args m = [] \<longrightarrow> shape_weight (node_shape m) = var_weight \<longrightarrow> s \<preceq>\<^sub>p node_shape m)"

text \<open>The variables, each occurrence counted with the subterm coefficients above it.\<close>

definition scf_vars_ms :: "'t \<Rightarrow> 'v multiset" where
  "scf_vars_ms =
    term_fold (\<lambda>x. {#x#}) (\<lambda>s Ms. \<Sum>i<length Ms. repeat_mset (scf s i) (Ms ! i))"

lemma scf_vars_ms_return [simp]: "vars_exist \<Longrightarrow> scf_vars_ms (return x) = {#x#}"
  unfolding scf_vars_ms_def
  by simp

lemma scf_vars_ms_Node [simp]:
  "scf_vars_ms (Node n) =
    (\<Sum>i<length (node_args n). repeat_mset (scf (node_shape n) i) (scf_vars_ms (node_args n ! i)))"
  unfolding scf_vars_ms_def term_fold_Node
  by (intro sum.cong) simp_all

lemma scf_vars_ms_arg_subseteq:
  assumes "i < length (node_args n)"
  shows "scf_vars_ms (node_args n ! i) \<subseteq># scf_vars_ms (Node n)"
  using
    subseteq_coefficient_sum[where M = "\<lambda>j. scf_vars_ms (node_args n ! j)" and
      c = "scf (node_shape n)", OF assms scf_pos]
  by simp

lemma set_mset_scf_vars_ms [simp]: "set_mset (scf_vars_ms t) = all_vars t"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    using all_vars_return
    by simp
next
  case (Node n)

  have
    "set_mset (scf_vars_ms (Node n)) =
      (\<Union>i<length (node_args n). set_mset (scf_vars_ms (node_args n ! i)))"
    unfolding scf_vars_ms_Node
    by (rule set_mset_coefficient_sum) (rule scf_pos)

  also have "\<dots> = (\<Union>i<length (node_args n). all_vars (node_args n ! i))"
    using Node.IH to_set_node_args[of n]
    by (intro SUP_cong) simp_all

  also have "\<dots> = all_vars (Node n)"
    unfolding all_vars_Node to_set_node_args[of n]
    by (auto simp: set_conv_nth)

  finally show ?case .
qed

lemma scf_vars_ms_empty_iff [simp]: "scf_vars_ms t = {#} \<longleftrightarrow> is_ground t"
  unfolding set_mset_eq_empty_iff[symmetric]
  by simp

lemma scf_vars_ms_subst:
  "scf_vars_ms (t \<cdot>t \<sigma>) = \<Sum>\<^sub># (image_mset (\<lambda>x. scf_vars_ms (x \<cdot>v \<sigma>)) (scf_vars_ms t))"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    using subst_return
    by simp
next
  case (Node n)

  let ?c = "scf (node_shape n)"

  have
    "scf_vars_ms (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) ! i) =
      \<Sum>\<^sub># (image_mset (\<lambda>x. scf_vars_ms (x \<cdot>v \<sigma>)) (scf_vars_ms (node_args n ! i)))"
    if "i < length (node_args n)" for i
    using that Node.IH to_set_node_args[of n]
    by simp

  then have
    "(\<Sum>i<length (node_args n).
      repeat_mset (?c i) (scf_vars_ms (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) ! i))) =
     (\<Sum>i<length (node_args n).
      repeat_mset (?c i)
        (\<Sum>\<^sub># (image_mset (\<lambda>x. scf_vars_ms (x \<cdot>v \<sigma>)) (scf_vars_ms (node_args n ! i)))))"
    by (intro sum.cong) simp_all

  then show ?case
    by (simp add: sum_mset_image_coefficient_sum)
qed

lemma scf_vars_ms_subst_mono:
  assumes "scf_vars_ms t \<subseteq># scf_vars_ms t'"
  shows "scf_vars_ms (t \<cdot>t \<sigma>) \<subseteq># scf_vars_ms (t' \<cdot>t \<sigma>)"
proof -

  obtain M where "scf_vars_ms t' = scf_vars_ms t + M"
    using assms
    unfolding mset_subset_eq_exists_conv
    by blast

  then show ?thesis
    unfolding scf_vars_ms_subst
    by simp
qed


subsection \<open>The order\<close>

text \<open>As in the AFP entry Knuth\_Bendix\_Order, the order is computed as a pair of a strict and a
  non-strict comparison, and the arguments of equivalent shapes are compared with the lexicographic
  extension of this pair.\<close>

function kbo :: "'t \<Rightarrow> 't \<Rightarrow> bool \<times> bool" where
  "kbo s t =
    (if scf_vars_ms t \<subseteq># scf_vars_ms s \<and> weight t \<le> weight s then
      if weight t < weight s then (True, True)
      else
        (case out s of
          Inl y \<Rightarrow>
            (False,
              case out t of
                Inl x \<Rightarrow> x = y
              | Inr m \<Rightarrow> node_args m = [] \<and> least (node_shape m))
        | Inr n \<Rightarrow>
            (case out t of
              Inl _ \<Rightarrow> (True, True)
            | Inr m \<Rightarrow>
                if node_shape m \<prec>\<^sub>p node_shape n then (True, True)
                else if node_shape m \<preceq>\<^sub>p node_shape n
                then lex_ext_unbounded kbo (node_args n) (node_args m)
                else (False, False)))
    else (False, False))"
  by auto
termination
proof (relation "inv_image child fst", goal_cases)
  case 1

  show ?case
    using wf_child
    by (rule wf_inv_image)
next
  case (2 s t n m i)

  have "s = Node n"
    using 2 out_Inr_imp_Node
    by blast

  moreover have "node_args n ! i \<in> node_to_set n"
    using 2
    unfolding to_set_node_args
    by simp

  ultimately show ?case
    by auto
qed

declare kbo.simps [simp del]

definition less_kbo :: "'t \<Rightarrow> 't \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>k\<^sub>b\<^sub>o\<close> 50) where
  "t \<prec>\<^sub>k\<^sub>b\<^sub>o s \<longleftrightarrow> fst (kbo s t)"

definition less_eq_kbo :: "'t \<Rightarrow> 't \<Rightarrow> bool" (infix \<open>\<preceq>\<^sub>k\<^sub>b\<^sub>o\<close> 50) where
  "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s \<longleftrightarrow> snd (kbo s t)"

text \<open>The defining equation of @{const kbo} for variables and nodes on either side.\<close>

lemma kbo_return_return [simp]:
  assumes vars_exist
  shows "kbo (return y) (return x) = (False, x = y)"
  using assms
  unfolding kbo.simps[of "return y"]
  by (auto split: if_splits)

lemma kbo_return_Node [simp]:
  assumes vars_exist
  shows "kbo (return y) (Node m) = (False, node_args m = [] \<and> least (node_shape m))"
  using assms var_weight_le_weight[of "Node m"]
  unfolding kbo.simps[of "return y"]
  by (auto simp: least_def split: if_splits)

lemma kbo_Node_return [simp]:
  assumes vars_exist
  shows "kbo (Node n) (return x) = (x \<in> all_vars (Node n), x \<in> all_vars (Node n))"
  using assms var_weight_le_weight[of "Node n"] set_mset_scf_vars_ms[of "Node n"]
  unfolding kbo.simps[of "Node n"]
  by (auto split: if_splits)

lemma kbo_Node_Node [simp]:
  "kbo (Node n) (Node m) =
    (if scf_vars_ms (Node m) \<subseteq># scf_vars_ms (Node n) \<and> weight (Node m) \<le> weight (Node n) then
      if weight (Node m) < weight (Node n) then (True, True)
      else if node_shape m \<prec>\<^sub>p node_shape n then (True, True)
      else if node_shape m \<preceq>\<^sub>p node_shape n
      then lex_ext_unbounded kbo (node_args n) (node_args m)
      else (False, False)
    else (False, False))"
  unfolding kbo.simps[of "Node n"]
  by simp


subsection \<open>Basic properties\<close>

lemma not_less_kbo_return:
  assumes vars_exist
  shows "\<not> t \<prec>\<^sub>k\<^sub>b\<^sub>o return x"
  using assms var_weight_le_weight[of t]
  unfolding less_kbo_def kbo.simps[of "return x"]
  by (auto split: if_splits)

lemma less_eq_kbo_scf_vars_ms:
  assumes "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s"
  shows "scf_vars_ms t \<subseteq># scf_vars_ms s"
  using assms
  unfolding less_eq_kbo_def kbo.simps[of s t]
  by (auto split: if_splits)

lemma less_eq_kbo_weight:
  assumes "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s"
  shows "weight t \<le> weight s"
  using assms
  unfolding less_eq_kbo_def kbo.simps[of s t]
  by (auto split: if_splits)

lemma less_kbo_imp_less_eq_kbo:
  assumes "t \<prec>\<^sub>k\<^sub>b\<^sub>o s"
  shows "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s"
  using assms lex_ext_unbounded_stri_imp_nstri
  unfolding less_kbo_def less_eq_kbo_def kbo.simps[of s t]
  by (auto split: if_splits sum.splits)

lemma less_kbo_Node_if_less_eq_arg:
  assumes "t \<preceq>\<^sub>k\<^sub>b\<^sub>o node_args n ! i" "i < length (node_args n)"
  shows "t \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
  using assms
proof (induction t arbitrary: n i rule: term_induct)
  case (return x)

  have "scf_vars_ms (return x) \<subseteq># scf_vars_ms (node_args n ! i)"
    using return.prems(1)
    by (rule less_eq_kbo_scf_vars_ms)

  then have "x \<in> all_vars (node_args n ! i)"
    using return.hyps
    by simp

  then have "x \<in> all_vars (Node n)"
    using return.prems(2)
    unfolding all_vars_Node to_set_node_args[of n]
    by auto

  then show ?case
    using return.hyps
    unfolding less_kbo_def
    by simp
next
  case (Node m)

  have less_eq: "Node m \<preceq>\<^sub>k\<^sub>b\<^sub>o node_args n ! i" and i: "i < length (node_args n)"
    using Node.prems
    by simp_all

  have vars: "scf_vars_ms (Node m) \<subseteq># scf_vars_ms (Node n)"
    using less_eq_kbo_scf_vars_ms[OF less_eq] scf_vars_ms_arg_subseteq[OF i]
    by (rule subset_mset.order_trans)

  have weight_arg: "weight (node_args n ! i) \<le> weight (Node n)"
    using i
    by (rule weight_arg_le)

  have weight: "weight (Node m) \<le> weight (Node n)"
    using less_eq_kbo_weight[OF less_eq] weight_arg
    by simp

  show ?case
  proof (cases "weight (Node m) < weight (Node n)")
    case True

    then show ?thesis
      using vars
      unfolding less_kbo_def
      by simp
  next
    case False

    then have weight_m: "weight (Node m) = weight (node_args n ! i)" and
      weight_n: "weight (Node n) \<le> weight (node_args n ! i)"
      using weight less_eq_kbo_weight[OF less_eq] weight_arg
      by linarith+

    have unary: "length (node_args n) = 1"
      using i weight_n
      by (rule weightless_unary_if_weight_le_arg(1))

    obtain s where args: "node_args n = [s]"
      using unary
      by (cases "node_args n") auto

    have arg_i: "node_args n ! i = s"
      using i args
      by simp

    have n_weight: "shape_weight (node_shape n) = 0"
      using i weight_n
      by (rule weightless_unary_if_weight_le_arg(2))

    have greatest: "s' \<preceq>\<^sub>p node_shape n" for s'
      using unary n_weight
      by (rule weightless_unary_weakly_greatest)

    show ?thesis
    proof (cases "node_shape m \<prec>\<^sub>p node_shape n")
      case True

      then show ?thesis
        using vars weight
        unfolding less_kbo_def
        by simp
    next
      case False

      then have "node_shape n \<preceq>\<^sub>p node_shape m"
        using greatest prec.strict_iff_not
        by force

      then have greatest_m: "s' \<preceq>\<^sub>p node_shape m" for s'
        using greatest prec.trans
        by blast

      have "fst (lex_ext_unbounded kbo [s] (node_args m))"
      proof (cases "node_args m")
        case Nil

        then show ?thesis
          by (simp add: lex_ext_unbounded.simps)
      next
        case (Cons u us)

        obtain k where s: "s = Node k"
        proof (cases s rule: term_cases)
          case (return y)

          then show ?thesis
            using less_eq Cons
            unfolding arg_i less_eq_kbo_def
            by simp
        next
          case (Node k)

          then show ?thesis
            by (rule that)
        qed

        have "\<not> node_shape m \<prec>\<^sub>p node_shape k"
          using greatest_m prec.strict_iff_not
          by blast

        then have "snd (lex_ext_unbounded kbo (node_args k) (node_args m))"
          using less_eq weight_m
          unfolding arg_i s less_eq_kbo_def
          by (auto split: if_splits)

        then obtain v vs where k_args: "node_args k = v # vs" and "snd (kbo v u) \<or> fst (kbo v u)"
          using Cons
          by (cases "node_args k")
            (auto simp: lex_ext_unbounded.simps case_prod_beta split: if_splits)

        then have "u \<preceq>\<^sub>k\<^sub>b\<^sub>o node_args k ! 0"
          using less_kbo_imp_less_eq_kbo
          unfolding less_eq_kbo_def less_kbo_def
          by auto

        then have "u \<prec>\<^sub>k\<^sub>b\<^sub>o Node k"
          using Node.IH[of u k 0] Cons k_args to_set_node_args[of m]
          by simp

        then show ?thesis
          using Cons
          unfolding s less_kbo_def
          by (simp add: lex_ext_unbounded.simps case_prod_beta)
      qed

      then show ?thesis
        using vars weight False greatest args
        unfolding less_kbo_def
        by simp
    qed
  qed
qed


subsection \<open>Least constants\<close>

lemma less_eq_kbo_returnE:
  assumes vars_exist and "t \<preceq>\<^sub>k\<^sub>b\<^sub>o return x"
  obtains
    "t = return x" |
    m where "t = Node m" and "node_args m = []" and "least (node_shape m)"
proof (cases t rule: term_cases)
  case (return y)

  then show ?thesis
    using that(1) assms
    unfolding less_eq_kbo_def
    by simp
next
  case (Node m)

  then show ?thesis
    using that(2) assms
    unfolding less_eq_kbo_def
    by simp
qed

lemma least_less_eq_kbo:
  assumes least: "least (node_shape m)" and args: "node_args m = []"
  shows "Node m \<preceq>\<^sub>k\<^sub>b\<^sub>o t"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    using assms
    unfolding less_eq_kbo_def
    by simp
next
  case (Node n)

  have weight_m: "weight (Node m) = var_weight"
    using least args
    unfolding least_def
    by simp

  show ?case
  proof (cases "node_args n")
    case Nil

    show ?thesis
    proof (cases "weight (Node m) < weight (Node n)")
      case True

      then show ?thesis
        using args
        unfolding less_eq_kbo_def
        by simp
    next
      case False

      then have weight_eq: "weight (Node m) = weight (Node n)"
        using weight_m var_weight_le_weight[of "Node n"]
        by linarith

      then have "shape_weight (node_shape n) = var_weight"
        using weight_m Nil
        by simp

      then have "node_shape m \<preceq>\<^sub>p node_shape n"
        using least Nil
        unfolding least_def
        by blast

      then show ?thesis
        using args Nil weight_eq
        unfolding less_eq_kbo_def kbo_Node_Node
        by (auto simp: lex_ext_unbounded.simps)
    qed
  next
    case (Cons u us)

    then have "Node m \<preceq>\<^sub>k\<^sub>b\<^sub>o node_args n ! 0"
      using Node.IH to_set_node_args[of n]
      by simp

    then have "Node m \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
      using less_kbo_Node_if_less_eq_arg[of "Node m" n 0] Cons
      by simp

    then show ?thesis
      by (rule less_kbo_imp_less_eq_kbo)
  qed
qed

lemma less_eq_kbo_least:
  assumes
    least: "least (node_shape m)" and
    args: "node_args m = []" and
    less_eq: "t \<preceq>\<^sub>k\<^sub>b\<^sub>o Node m"
  obtains k where "t = Node k" and "node_args k = []" and "least (node_shape k)"
proof (cases t rule: term_cases)
  case (return x)

  then show ?thesis
    using less_eq_kbo_scf_vars_ms[OF less_eq] args
    by simp
next
  case t: (Node k)

  have weight_m: "weight (Node m) = var_weight"
    using least args
    unfolding least_def
    by simp

  have weight_k: "weight (Node k) \<le> var_weight"
    using less_eq_kbo_weight[OF less_eq] weight_m
    unfolding t
    by simp

  have shape_k: "node_shape k \<preceq>\<^sub>p node_shape m" if "weight (Node k) = var_weight"
    using less_eq weight_m that prec.strict_implies_order
    unfolding t less_eq_kbo_def
    by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

  show ?thesis
  proof (cases "node_args k")
    case Nil

    then have weight_k': "shape_weight (node_shape k) = var_weight"
      using weight_k var_weight_le_constant[OF Nil]
      by simp

    then have km: "node_shape k \<preceq>\<^sub>p node_shape m"
      using shape_k Nil
      by simp

    have "least (node_shape k)"
      unfolding least_def
    proof (intro conjI allI impI)

      show "shape_weight (node_shape k) = var_weight"
        by (rule weight_k')
    next
      fix m'
      assume "node_args m' = []" "shape_weight (node_shape m') = var_weight"

      then have "node_shape m \<preceq>\<^sub>p node_shape m'"
        using least
        unfolding least_def
        by blast

      then show "node_shape k \<preceq>\<^sub>p node_shape m'"
        using km prec.trans
        by blast
    qed

    then show ?thesis
      using that t Nil
      by blast
  next
    case (Cons u us)

    have le: "weight (Node k) \<le> weight (node_args k ! 0)"
      using weight_k var_weight_le_weight[of "node_args k ! 0"]
      by simp

    have zero: "0 < length (node_args k)"
      using Cons
      by simp

    have "node_shape m \<preceq>\<^sub>p node_shape k"
      using
        weightless_unary_if_weight_le_arg[OF zero le]
        weightless_unary_weakly_greatest[of k "node_shape m"]
      by simp

    then have "\<not> node_shape k \<prec>\<^sub>p node_shape m"
      by (simp add: prec.strict_iff_not)

    moreover have "weight (Node k) = var_weight"
      using weight_k var_weight_le_weight[of "Node k"]
      by simp

    ultimately have "snd (lex_ext_unbounded kbo (node_args m) (node_args k))"
      using less_eq weight_m
      unfolding t less_eq_kbo_def
      by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

    then show ?thesis
      using args Cons
      by (simp add: lex_ext_unbounded.simps)
  qed
qed

lemma not_less_kbo_least:
  assumes least: "least (node_shape m)" and args: "node_args m = []"
  shows "\<not> t \<prec>\<^sub>k\<^sub>b\<^sub>o Node m"
proof
  assume less: "t \<prec>\<^sub>k\<^sub>b\<^sub>o Node m"

  obtain k where t: "t = Node k" and args_k: "node_args k = []" and least_k: "least (node_shape k)"
    by (rule less_eq_kbo_least[OF least args less_kbo_imp_less_eq_kbo[OF less]])

  have "node_shape m \<preceq>\<^sub>p node_shape k"
    using least least_k args_k
    unfolding least_def
    by blast

  then have "\<not> node_shape k \<prec>\<^sub>p node_shape m"
    using prec.strict_iff_not
    by blast

  moreover have "weight (Node k) = weight (Node m)"
    using least least_k args args_k
    unfolding least_def
    by simp

  ultimately show False
    using less args args_k
    unfolding t less_kbo_def
    by (auto simp: lex_ext_unbounded.simps simp del: weight_Node scf_vars_ms_Node split: if_splits)
qed

sublocale kbo: compatible_preordering where less_eq = "(\<preceq>\<^sub>k\<^sub>b\<^sub>o)" and less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
proof unfold_locales
  fix t

  show "t \<preceq>\<^sub>k\<^sub>b\<^sub>o t"
  proof (induction t rule: term_induct)
    case (return x)

    then show ?case
      unfolding less_eq_kbo_def
      by simp
  next
    case (Node n)

    then have "snd (lex_ext_unbounded kbo (node_args n) (node_args n))"
      unfolding less_eq_kbo_def lex_ext_unbounded_iff to_set_node_args[of n]
      by simp

    then show ?case
      using prec.refl
      unfolding less_eq_kbo_def
      by simp
  qed
next
  fix t t'
  assume "t \<prec>\<^sub>k\<^sub>b\<^sub>o t'"

  then show "t \<preceq>\<^sub>k\<^sub>b\<^sub>o t'"
    by (rule less_kbo_imp_less_eq_kbo)
next

  have trans: "u \<preceq>\<^sub>k\<^sub>b\<^sub>o s \<and> (u \<prec>\<^sub>k\<^sub>b\<^sub>o t \<or> t \<prec>\<^sub>k\<^sub>b\<^sub>o s \<longrightarrow> u \<prec>\<^sub>k\<^sub>b\<^sub>o s)"
    if "u \<preceq>\<^sub>k\<^sub>b\<^sub>o t" and "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s" for s t u
    using that
  proof (induction s arbitrary: t u rule: term_induct)
    case (return x)

    from return.hyps return.prems(2) show ?case
    proof (cases rule: less_eq_kbo_returnE)
      case 1

      then show ?thesis
        using return.prems(1) not_less_kbo_return[OF return.hyps]
        by blast
    next
      case (2 m)

      obtain k where "u = Node k" and "node_args k = []" and "least (node_shape k)"
        by (rule less_eq_kbo_least[OF 2(3,2) return.prems(1)[unfolded 2(1)]])

      then show ?thesis
        using return.hyps not_less_kbo_return[OF return.hyps] not_less_kbo_least[OF 2(3,2)]
        unfolding 2(1) less_eq_kbo_def
        by simp
    qed
  next
    case (Node n)

    have less: ?case if "u \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
      using that less_kbo_imp_less_eq_kbo
      by blast

    have vars: "scf_vars_ms u \<subseteq># scf_vars_ms (Node n)"
      using less_eq_kbo_scf_vars_ms[OF Node.prems(1)] less_eq_kbo_scf_vars_ms[OF Node.prems(2)]
      by (rule subset_mset.order_trans)

    have weight: "weight u \<le> weight (Node n)"
      using less_eq_kbo_weight[OF Node.prems(1)] less_eq_kbo_weight[OF Node.prems(2)]
      by (rule le_trans)

    show ?case
    proof (cases u rule: term_cases)
      case (return z)

      have "u \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
        using vars return
        unfolding less_kbo_def
        by (simp del: scf_vars_ms_Node)

      then show ?thesis
        by (rule less)
    next
      case u: (Node k)

      show ?thesis
      proof (cases t rule: term_cases)
        case (return x)

        note t = return(1) and vars_exist = return(2)

        have "x \<in> all_vars (Node n)"
          using Node.prems(2) vars_exist
          unfolding t less_eq_kbo_def
          by simp

        then have args: "0 < length (node_args n)"
          unfolding all_vars_Node to_set_node_args[of n]
          by (cases "node_args n") auto

        have "least (node_shape k)" and "node_args k = []"
          using Node.prems(1) vars_exist
          unfolding t u less_eq_kbo_def
          by simp_all

        then have "Node k \<preceq>\<^sub>k\<^sub>b\<^sub>o node_args n ! 0"
          by (rule least_less_eq_kbo)

        then have "u \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
          unfolding u
          using args
          by (rule less_kbo_Node_if_less_eq_arg)

        then show ?thesis
          by (rule less)
      next
        case t: (Node m)

        show ?thesis
        proof (cases "weight u < weight (Node n) \<or> node_shape k \<prec>\<^sub>p node_shape n")
          case True

          then have "u \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
            using vars weight
            unfolding u less_kbo_def
            by (auto simp del: weight_Node scf_vars_ms_Node)

          then show ?thesis
            by (rule less)
        next
          case False

          then have not_less: "\<not> weight u < weight (Node n)" and
            not_kn: "\<not> node_shape k \<prec>\<^sub>p node_shape n"
            by simp_all

          have weight_km: "weight (Node k) = weight (Node m)" and
            weight_mn: "weight (Node m) = weight (Node n)"
            using not_less less_eq_kbo_weight[OF Node.prems(1)] less_eq_kbo_weight[OF Node.prems(2)]
            unfolding u t
            by linarith+

          have shape_mn: "node_shape m \<preceq>\<^sub>p node_shape n"
            using Node.prems(2) weight_mn prec.strict_implies_order
            unfolding t less_eq_kbo_def
            by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

          have shape_km: "node_shape k \<preceq>\<^sub>p node_shape m"
            using Node.prems(1) weight_km prec.strict_implies_order
            unfolding t u less_eq_kbo_def
            by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

          have not_mn: "\<not> node_shape m \<prec>\<^sub>p node_shape n"
            using not_kn shape_km prec.strict_trans1
            by blast

          have not_km: "\<not> node_shape k \<prec>\<^sub>p node_shape m"
            using not_kn shape_mn prec.strict_trans2
            by blast

          have kbo_nm: "kbo (Node n) (Node m) = lex_ext_unbounded kbo (node_args n) (node_args m)"
            using Node.prems(2) weight_mn not_mn
            unfolding t less_eq_kbo_def
            by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

          have kbo_mk: "kbo (Node m) (Node k) = lex_ext_unbounded kbo (node_args m) (node_args k)"
            using Node.prems(1) weight_km not_km
            unfolding t u less_eq_kbo_def
            by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

          have kbo_nk: "kbo (Node n) (Node k) = lex_ext_unbounded kbo (node_args n) (node_args k)"
            using vars weight_km weight_mn not_kn prec.trans[OF shape_km shape_mn]
            unfolding u
            by (simp del: weight_Node scf_vars_ms_Node)

          have IH:
            "(snd (kbo s' t') \<and> fst (kbo t' u') \<longrightarrow> fst (kbo s' u')) \<and>
              (fst (kbo s' t') \<and> snd (kbo t' u') \<longrightarrow> fst (kbo s' u')) \<and>
              (snd (kbo s' t') \<and> snd (kbo t' u') \<longrightarrow> snd (kbo s' u')) \<and>
              (fst (kbo s' t') \<and> fst (kbo t' u') \<longrightarrow> fst (kbo s' u'))"
            if "s' \<in> set (node_args n)" for s' t' u'
          proof -

            have "s' \<in> node_to_set n"
              using that to_set_node_args[of n]
              by simp

            then show ?thesis
              using Node.IH less_kbo_imp_less_eq_kbo
              unfolding less_kbo_def less_eq_kbo_def
              by blast
          qed

          let ?b = "length (node_args n) + length (node_args m) + length (node_args k)"

          have lex_nm: "lex_ext kbo ?b (node_args n) (node_args m) =
            lex_ext_unbounded kbo (node_args n) (node_args m)"
            and lex_mk: "lex_ext kbo ?b (node_args m) (node_args k) =
              lex_ext_unbounded kbo (node_args m) (node_args k)"
            and lex_nk: "lex_ext kbo ?b (node_args n) (node_args k) =
              lex_ext_unbounded kbo (node_args n) (node_args k)"
            by (rule lex_ext_to_lex_ext_unbounded; simp)+

          show ?thesis
            using
              lex_ext_compat[of "node_args n" "node_args m" "node_args k" kbo ?b, OF IH,
                unfolded lex_nm lex_mk lex_nk]
              Node.prems
            unfolding u t less_kbo_def less_eq_kbo_def kbo_nm kbo_mk kbo_nk
            by blast
        qed
      qed
    qed
  qed

  show "t\<^sub>1 \<preceq>\<^sub>k\<^sub>b\<^sub>o t\<^sub>3" if "t\<^sub>1 \<preceq>\<^sub>k\<^sub>b\<^sub>o t\<^sub>2" and "t\<^sub>2 \<preceq>\<^sub>k\<^sub>b\<^sub>o t\<^sub>3" for t\<^sub>1 t\<^sub>2 t\<^sub>3
    using trans[OF that]
    by blast

  show "t\<^sub>1 \<prec>\<^sub>k\<^sub>b\<^sub>o t\<^sub>3" if "t\<^sub>1 \<preceq>\<^sub>k\<^sub>b\<^sub>o t\<^sub>2" and "t\<^sub>2 \<prec>\<^sub>k\<^sub>b\<^sub>o t\<^sub>3" for t\<^sub>1 t\<^sub>2 t\<^sub>3
    using trans[OF that(1) less_kbo_imp_less_eq_kbo[OF that(2)]] that(2)
    by blast

  show "t\<^sub>1 \<prec>\<^sub>k\<^sub>b\<^sub>o t\<^sub>3" if "t\<^sub>1 \<prec>\<^sub>k\<^sub>b\<^sub>o t\<^sub>2" and "t\<^sub>2 \<preceq>\<^sub>k\<^sub>b\<^sub>o t\<^sub>3" for t\<^sub>1 t\<^sub>2 t\<^sub>3
    using trans[OF less_kbo_imp_less_eq_kbo[OF that(1)] that(2)] that(1)
    by blast
qed

text \<open>The order contains the child relation, and with it the strict subterm relation.\<close>

sublocale sorted_free_term_child_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
proof unfold_locales

  show "transp (\<prec>\<^sub>k\<^sub>b\<^sub>o)"
    using kbo.strict_trans
    by (rule transpI)
next

  have irrefl: "\<not> t \<prec>\<^sub>k\<^sub>b\<^sub>o t" for t
  proof (induction t rule: term_induct)
    case (return x)

    then show ?case
      by (rule not_less_kbo_return)
  next
    case (Node n)

    then have "\<not> fst (lex_ext_unbounded kbo (node_args n) (node_args n))"
      unfolding less_kbo_def lex_ext_unbounded_iff to_set_node_args[of n]
      by auto

    then show ?case
      using prec.less_irrefl
      unfolding less_kbo_def
      by simp
  qed

  then show "asymp (\<prec>\<^sub>k\<^sub>b\<^sub>o)"
    using kbo.strict_trans
    unfolding asymp_on_def
    by blast
next
  fix t n
  assume "t \<in> node_to_set n"

  then obtain ts ts' where "node_args n = ts @ t # ts'"
    using split_list to_set_node_args[of n]
    by fastforce

  then show "t \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
    using less_kbo_Node_if_less_eq_arg[of t n "length ts"] kbo.refl
    by simp
qed


subsection \<open>Monotonicity\<close>

lemma less_kbo_Node_mono:
  assumes
    less: "t \<prec>\<^sub>k\<^sub>b\<^sub>o t'" and
    shape: "node_shape n = node_shape n'" and
    args: "node_args n = ts @ t # ts'" and
    args': "node_args n' = ts @ t' # ts'"
  shows "Node n \<prec>\<^sub>k\<^sub>b\<^sub>o Node n'"
proof -

  have less_eq: "t \<preceq>\<^sub>k\<^sub>b\<^sub>o t'"
    using less
    by (simp add: kbo.strict_implies_order)

  have length_n': "length (node_args n') = length (node_args n)"
    unfolding args args'
    by simp

  have "scf_vars_ms (Node n) \<subseteq># scf_vars_ms (Node n')"
    unfolding scf_vars_ms_Node length_n' shape
  proof (rule coefficient_sum_subseteq_mono)

    show "scf_vars_ms (node_args n ! j) \<subseteq># scf_vars_ms (node_args n' ! j)"
      if "j < length (node_args n)" for j
      using that less_eq_kbo_scf_vars_ms[OF less_eq]
      unfolding args args'
      by (cases "j = length ts") (auto simp: nth_append nth_Cons')
  qed

  moreover have "weight (Node n) \<le> weight (Node n')"
    unfolding weight_Node length_n' shape
  proof (intro add_left_mono sum_mono mult_le_mono2)

    show "weight (node_args n ! j) \<le> weight (node_args n' ! j)"
      if "j \<in> {..<length (node_args n)}" for j
      using that less_eq_kbo_weight[OF less_eq]
      unfolding args args'
      by (cases "j = length ts") (auto simp: nth_append nth_Cons')
  qed

  moreover have "fst (lex_ext_unbounded kbo (node_args n') (node_args n))"
    using less kbo.refl
    unfolding args args' lex_ext_unbounded_iff less_kbo_def less_eq_kbo_def
    by (auto intro!: exI[of _ "length ts"] simp: nth_append)

  ultimately show ?thesis
    using shape prec.less_irrefl prec.refl
    unfolding less_kbo_def
    by simp
qed


subsection \<open>Stability under substitutions\<close>

lemma weight_subst:
  "weight (t \<cdot>t \<sigma>) =
    weight t + \<Sum>\<^sub># (image_mset (\<lambda>x. weight (x \<cdot>v \<sigma>) - var_weight) (scf_vars_ms t))"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    using var_weight_le_weight[of "x \<cdot>v \<sigma>"] subst_return
    by simp
next
  case (Node n)

  let ?c = "scf (node_shape n)"
  let ?d = "\<lambda>t. \<Sum>\<^sub># (image_mset (\<lambda>x. weight (x \<cdot>v \<sigma>) - var_weight) (scf_vars_ms t))"

  have
    "weight (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) ! i) =
      weight (node_args n ! i) + ?d (node_args n ! i)"
    if "i < length (node_args n)" for i
    using that Node.IH to_set_node_args[of n]
    by simp

  then have
    "(\<Sum>i<length (node_args n). ?c i * weight (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) ! i)) =
      (\<Sum>i<length (node_args n). ?c i * weight (node_args n ! i)) +
        (\<Sum>i<length (node_args n). ?c i * ?d (node_args n ! i))"
    unfolding sum.distrib[symmetric] distrib_left[symmetric]
    by (intro sum.cong) simp_all

  then show ?case
    by (simp add: sum_mset_image_coefficient_sum_nat add.assoc)
qed

lemma weight_subst_le:
  assumes "weight t \<le> weight t'" "scf_vars_ms t \<subseteq># scf_vars_ms t'"
  shows "weight (t \<cdot>t \<sigma>) \<le> weight (t' \<cdot>t \<sigma>)"
proof -

  obtain M where "scf_vars_ms t' = scf_vars_ms t + M"
    using assms(2)
    unfolding mset_subset_eq_exists_conv
    by blast

  then show ?thesis
    using assms(1)
    unfolding weight_subst
    by simp
qed

lemma weight_subst_less:
  assumes "weight t < weight t'" "scf_vars_ms t \<subseteq># scf_vars_ms t'"
  shows "weight (t \<cdot>t \<sigma>) < weight (t' \<cdot>t \<sigma>)"
proof -

  obtain M where "scf_vars_ms t' = scf_vars_ms t + M"
    using assms(2)
    unfolding mset_subset_eq_exists_conv
    by blast

  then show ?thesis
    using assms(1)
    unfolding weight_subst
    by simp
qed

sublocale kbo: subst_stability where subst = "(\<cdot>t)" and R = "(\<preceq>\<^sub>k\<^sub>b\<^sub>o)" +
  subst_stability where subst = "(\<cdot>t)" and R = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
proof unfold_locales

  have stability: "(t \<prec>\<^sub>k\<^sub>b\<^sub>o s \<longrightarrow> t \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o s \<cdot>t \<sigma>) \<and> t \<cdot>t \<sigma> \<preceq>\<^sub>k\<^sub>b\<^sub>o s \<cdot>t \<sigma>"
    if "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s" for t s \<sigma>
    using that
  proof (induction s arbitrary: t rule: term_induct)
    case (return y)

    then show ?case
    proof (cases rule: less_eq_kbo_returnE)
      case 1

      then show ?thesis
        using not_less_kbo_return[OF return.hyps] kbo.refl
        by blast
    next
      case (2 m)

      have "m \<cdot>n \<sigma> = m"
        using 2 node_eq_iff[of "m \<cdot>n \<sigma>" m]
        by simp

      then show ?thesis
        using 2 not_less_kbo_return[OF return.hyps] least_less_eq_kbo
        by simp
    qed
  next
    case (Node n)

    have less_eq: "t \<preceq>\<^sub>k\<^sub>b\<^sub>o Node n"
      using Node.prems .

    have vars: "scf_vars_ms t \<subseteq># scf_vars_ms (Node n)"
      using less_eq
      by (rule less_eq_kbo_scf_vars_ms)

    have weight: "weight t \<le> weight (Node n)"
      using less_eq
      by (rule less_eq_kbo_weight)

    have vars_subst: "scf_vars_ms (t \<cdot>t \<sigma>) \<subseteq># scf_vars_ms (Node n \<cdot>t \<sigma>)"
      using vars
      by (rule scf_vars_ms_subst_mono)

    have weight_le_subst: "weight (t \<cdot>t \<sigma>) \<le> weight (Node n \<cdot>t \<sigma>)"
      using weight vars
      by (rule weight_subst_le)

    show ?case
    proof (cases "weight (t \<cdot>t \<sigma>) < weight (Node n \<cdot>t \<sigma>)")
      case True

      then have "t \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o Node n \<cdot>t \<sigma>"
        using vars_subst
        unfolding less_kbo_def kbo.simps[of "Node n \<cdot>t \<sigma>"]
        by (simp del: weight_Node scf_vars_ms_Node)

      then show ?thesis
        using kbo.strict_implies_order
        by blast
    next
      case False

      then have "\<not> weight t < weight (Node n)"
        using weight_subst_less[OF _ vars]
        by blast

      then have weight_eq: "weight t = weight (Node n)"
        using weight
        by simp

      show ?thesis
      proof (cases t rule: term_cases)
        case (return x)

        note t = return(1) and vars_exist = return(2)

        have "x \<in> all_vars (Node n)"
          using vars vars_exist
          unfolding t
          by (simp del: scf_vars_ms_Node)

        then have "occurs_var x (Node n)"
          unfolding all_vars_def
          by simp

        then have "(return x, Node n) \<in> child\<^sup>*"
          by (rule occurs_var_rtrancl_child)

        moreover have "return x \<noteq> Node n"
          using vars_exist
          by simp

        ultimately have "(return x, Node n) \<in> child\<^sup>+"
          unfolding rtrancl_eq_or_trancl
          by simp

        then have "(return x \<cdot>t \<sigma>, Node n \<cdot>t \<sigma>) \<in> child\<^sup>+"
          by (rule trancl_child_subst)

        then have "t \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o Node n \<cdot>t \<sigma>"
          unfolding t
          by (rule less_if_trancl_child)

        then show ?thesis
          using kbo.strict_implies_order
          by blast
      next
        case t: (Node m)

        show ?thesis
        proof (cases "node_shape m \<prec>\<^sub>p node_shape n")
          case True

          then have "t \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o Node n \<cdot>t \<sigma>"
            using vars_subst weight_le_subst
            unfolding t less_kbo_def
            by simp

          then show ?thesis
            using kbo.strict_implies_order
            by blast
        next
          case False

          have shape: "node_shape m \<preceq>\<^sub>p node_shape n" and
            lex_less_eq: "snd (lex_ext_unbounded kbo (node_args n) (node_args m))"
            using less_eq False weight_eq
            unfolding t less_eq_kbo_def
            by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

          have IH: "(u \<prec>\<^sub>k\<^sub>b\<^sub>o s' \<longrightarrow> u \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o s' \<cdot>t \<sigma>) \<and> u \<cdot>t \<sigma> \<preceq>\<^sub>k\<^sub>b\<^sub>o s' \<cdot>t \<sigma>"
            if "s' \<in> set (node_args n)" and "u \<preceq>\<^sub>k\<^sub>b\<^sub>o s'" for s' u
          proof (rule Node.IH)

            show "s' \<in> node_to_set n"
              using that(1) to_set_node_args[of n]
              by simp
          next

            show "u \<preceq>\<^sub>k\<^sub>b\<^sub>o s'"
              by (rule that(2))
          qed

          have IH_less:
            "fst (kbo (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) ! i) (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args m) ! i))"
            if
              "i < length (node_args n)"
              "i < length (node_args m)"
              "fst (kbo (node_args n ! i) (node_args m ! i))"
            for i
            using IH[of "node_args n ! i" "node_args m ! i"] that kbo.strict_implies_order
            unfolding less_kbo_def less_eq_kbo_def
            by simp

          have IH_less_eq:
            "snd (kbo (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) ! i) (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args m) ! i))"
            if
              "i < length (node_args n)"
              "i < length (node_args m)"
              "snd (kbo (node_args n ! i) (node_args m ! i))"
            for i
            using IH[of "node_args n ! i" "node_args m ! i"] that
            unfolding less_kbo_def less_eq_kbo_def
            by simp

          have
            "snd (lex_ext_unbounded kbo
              (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n)) (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args m)))"
            using IH_less IH_less_eq lex_less_eq
            by (rule lex_ext_unbounded_map_NS)

          then have less_eq_subst: "t \<cdot>t \<sigma> \<preceq>\<^sub>k\<^sub>b\<^sub>o Node n \<cdot>t \<sigma>"
            using vars_subst weight_le_subst shape False
            unfolding t less_eq_kbo_def
            by (simp del: weight_Node scf_vars_ms_Node split: if_splits)

          have "t \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o Node n \<cdot>t \<sigma>" if "t \<prec>\<^sub>k\<^sub>b\<^sub>o Node n"
          proof -

            have lex_less: "fst (lex_ext_unbounded kbo (node_args n) (node_args m))"
              using that False weight_eq
              unfolding t less_kbo_def
              by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

            have
              "fst (lex_ext_unbounded kbo
                (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n)) (map (\<lambda>t. t \<cdot>t \<sigma>) (node_args m)))"
              using IH_less IH_less_eq lex_less
              by (rule lex_ext_unbounded_map_S)

            then show ?thesis
              using vars_subst weight_le_subst shape False
              unfolding t less_kbo_def
              by (simp del: weight_Node scf_vars_ms_Node split: if_splits)
          qed

          then show ?thesis
            using less_eq_subst
            by blast
        qed
      qed
    qed
  qed

  show "t \<cdot>t \<sigma> \<preceq>\<^sub>k\<^sub>b\<^sub>o s \<cdot>t \<sigma>" if "t \<preceq>\<^sub>k\<^sub>b\<^sub>o s" for t s \<sigma>
    using stability[OF that]
    by blast

  show "t \<cdot>t \<sigma> \<prec>\<^sub>k\<^sub>b\<^sub>o s \<cdot>t \<sigma>" if "t \<prec>\<^sub>k\<^sub>b\<^sub>o s" for t s \<sigma>
    using stability kbo.strict_implies_order[OF that] that
    by blast
qed


subsection \<open>Well-foundedness\<close>

text \<open>The arguments of equivalent shapes may differ in number, but the weight bounds their number,
  so the lexicographic extension is bounded.\<close>

lemma SN_kbo: "SN {(s, t). fst (kbo s t)}"
proof -

  let ?SN = "\<lambda>t. SN_on {(s, t). fst (kbo s t)} {t}"

  let ?less_weight = "{(n, m). weight (Node m) < weight (Node n)}"
  let ?less_eq_weight = "{(n, m). weight (Node m) \<le> weight (Node n)}"
  let ?less_shape = "{(n, m). node_shape m \<prec>\<^sub>p node_shape n}"
  let ?rel = "inv_image (lex_two ?less_weight ?less_eq_weight ?less_shape) (\<lambda>n. (n, n))"

  have SN_less_prec: "SN {(s, s'). s' \<prec>\<^sub>p s}"
    using prec.wfp
    unfolding SN_iff_wf wfp_def converse_unfold
    by simp

  have SN_rel: "SN ?rel"
  proof (rule SN_inv_image, rule lex_two)

    show "?less_eq_weight O ?less_weight \<subseteq> ?less_weight"
      by auto
  next

    show "SN ?less_weight"
      using SN_inv_image[OF SN_nat_gt, of "\<lambda>n. weight (Node n)"]
      unfolding inv_image_def
      by simp
  next

    show "SN ?less_shape"
      using SN_inv_image[OF SN_less_prec, of node_shape]
      unfolding inv_image_def
      by simp
  qed

  have "?SN s" for s
  proof (induction s rule: term_induct)
    case (return x)

    then show ?case
      using not_less_kbo_return
      unfolding SN_on_all_reducts_SN_on_conv[of _ "return x"] less_kbo_def
      by blast
  next
    case (Node n)

    then have args_SN: "set (node_args n) \<subseteq> {s. ?SN s}"
      using to_set_node_args[of n]
      by auto

    have "set (node_args n') \<subseteq> {s. ?SN s} \<longrightarrow> ?SN (Node n')" for n'
    proof (induction n' rule: SN_induct[OF SN_rel])
      case (1 n')

      have outer_IH: "?SN (Node m)"
        if
          "weight (Node m) < weight (Node n') \<or>
            weight (Node m) \<le> weight (Node n') \<and> node_shape m \<prec>\<^sub>p node_shape n'" and
          "set (node_args m) \<subseteq> {s. ?SN s}"
        for m
        using 1 that
        by auto

      show ?case
      proof
        assume SN_args: "set (node_args n') \<subseteq> {s. ?SN s}"

        let ?lex_SN =
          "{(ys, xs). (\<forall>y \<in> set ys. ?SN y) \<and> fst (lex_ext kbo (weight (Node n')) ys xs)}"

        have SN_lex: "SN ?lex_SN"
          using lex_ext_SN[of kbo "weight (Node n')"] kbo.strict_trans2
          unfolding less_kbo_def less_eq_kbo_def
          by blast

        have
          "\<forall>m. node_args m = ts \<longrightarrow> node_shape m \<preceq>\<^sub>p node_shape n' \<longrightarrow>
            weight (Node m) \<le> weight (Node n') \<longrightarrow> set ts \<subseteq> {s. ?SN s} \<longrightarrow> ?SN (Node m)"
          for ts
        proof (induction ts rule: SN_induct[OF SN_lex])
          case (1 ts)

          show ?case
          proof (intro allI impI)
            fix m
            assume
              m_args: "node_args m = ts" and
              shape_m: "node_shape m \<preceq>\<^sub>p node_shape n'" and
              weight_m: "weight (Node m) \<le> weight (Node n')" and
              SN_ts: "set ts \<subseteq> {s. ?SN s}"

            show "?SN (Node m)"
              unfolding SN_on_all_reducts_SN_on_conv[of _ "Node m"]
            proof (intro allI impI)
              fix u
              assume "(Node m, u) \<in> {(s, t). fst (kbo s t)}"

              then have "fst (kbo (Node m) u)"
                by simp

              then show "?SN u"
              proof (induction u rule: term_induct)
                case (return x)

                then show ?case
                  using not_less_kbo_return
                  unfolding SN_on_all_reducts_SN_on_conv[of _ "return x"] less_kbo_def
                  by blast
              next
                case (Node k)

                have mk: "Node k \<prec>\<^sub>k\<^sub>b\<^sub>o Node m"
                  using Node.prems
                  unfolding less_kbo_def .

                have SN_us: "set (node_args k) \<subseteq> {s. ?SN s}"
                proof
                  fix u'
                  assume u': "u' \<in> set (node_args k)"

                  then have "(u', Node k) \<in> child\<^sup>+"
                    using to_set_node_args[of k]
                    by auto

                  then have "u' \<prec>\<^sub>k\<^sub>b\<^sub>o Node k"
                    by (rule less_if_trancl_child)

                  then have "fst (kbo (Node m) u')"
                    using mk kbo.strict_trans
                    unfolding less_kbo_def
                    by blast

                  then show "u' \<in> {s. ?SN s}"
                    using Node.IH u' to_set_node_args[of k]
                    by simp
                qed

                have weight_km: "weight (Node k) \<le> weight (Node m)"
                  using less_eq_kbo_weight[OF kbo.strict_implies_order[OF mk]] .

                show ?case
                proof (cases

                    "weight (Node k) < weight (Node n') \<or>
                      weight (Node k) \<le> weight (Node n') \<and> node_shape k \<prec>\<^sub>p node_shape n'")
                  case True

                  then show ?thesis
                    using outer_IH SN_us
                    by blast
                next
                  case False

                  then have "\<not> weight (Node k) < weight (Node n')"
                    by simp

                  then have weight_eq: "weight (Node k) = weight (Node m)" and
                    weight_eq': "weight (Node m) = weight (Node n')"
                    using weight_km weight_m
                    by linarith+

                  have "weight (Node k) \<le> weight (Node n')"
                    using weight_km weight_m
                    by (rule le_trans)

                  then have not_less_n': "\<not> node_shape k \<prec>\<^sub>p node_shape n'"
                    using False
                    by blast

                  have not_less_m: "\<not> node_shape k \<prec>\<^sub>p node_shape m"
                    using shape_m not_less_n' prec.strict_trans2
                    by blast

                  have shape_k: "node_shape k \<preceq>\<^sub>p node_shape m" and
                    lex: "fst (lex_ext_unbounded kbo (node_args m) (node_args k))"
                    using mk weight_eq not_less_m
                    unfolding less_kbo_def
                    by (auto simp del: weight_Node scf_vars_ms_Node split: if_splits)

                  have "length (node_args k) \<le> weight (Node n')"
                    using length_args_le_weight[of k] weight_eq weight_eq'
                    by (simp del: weight_Node)

                  then have "fst (lex_ext kbo (weight (Node n')) ts (node_args k))"
                    using lex m_args
                    unfolding lex_ext_def
                    by (simp del: weight_Node)

                  then have "(ts, node_args k) \<in> ?lex_SN"
                    using SN_ts
                    by auto

                  then have IH:
                    "\<forall>m'. node_args m' = node_args k \<longrightarrow> node_shape m' \<preceq>\<^sub>p node_shape n' \<longrightarrow>
                      weight (Node m') \<le> weight (Node n') \<longrightarrow> set (node_args k) \<subseteq> {s. ?SN s} \<longrightarrow>
                      ?SN (Node m')"
                    by (rule 1)

                  have "node_shape k \<preceq>\<^sub>p node_shape n'"
                    using shape_k shape_m
                    by (rule prec.trans)

                  moreover have "weight (Node k) \<le> weight (Node n')"
                    using weight_eq weight_eq'
                    by simp

                  ultimately show ?thesis
                    using IH SN_us
                    by blast
                qed
              qed
            qed
          qed
        qed

        then show "?SN (Node n')"
          using SN_args prec.refl
          by blast
      qed
    qed

    then show ?case
      using args_SN
      by blast
  qed

  then show ?thesis
    unfolding SN_defs
    by blast
qed


subsection \<open>Instances of the order locales\<close>

sublocale sorted_free_term_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
proof unfold_locales

  show "wfp (\<prec>\<^sub>k\<^sub>b\<^sub>o)"
    using SN_kbo
    unfolding SN_iff_wf wfp_def converse_unfold less_kbo_def
    by simp
qed

end


subsection \<open>Strict precedences\<close>

text \<open>A well-founded strict order on the shapes in which a unary shape of weight zero is greater
  than every other shape, with all subterm coefficients 1.\<close>

locale sorted_free_term_kbo =
  sorted_free_term_kbo_weights where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  prec: wellfounded_strict_order where less = less_prec
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    less_prec :: "'shape \<Rightarrow> 'shape \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>p\<close> 50) +
  assumes
    weightless_unary_greatest:
      "\<And>n s. length (node_args n) = 1 \<Longrightarrow> shape_weight (node_shape n) = 0 \<Longrightarrow>
        s \<noteq> node_shape n \<Longrightarrow> s \<prec>\<^sub>p node_shape n"
begin

sublocale sorted_free_term_general_kbo where
  less_eq_prec = prec.less_eq and scf = "\<lambda>_ _. Suc 0"
proof unfold_locales
  fix a b c

  show "prec.less_eq a a"
    by simp

  show "prec.less_eq a b \<Longrightarrow> prec.less_eq b c \<Longrightarrow> prec.less_eq a c"
    by order

  show "a \<prec>\<^sub>p b \<longleftrightarrow> prec.less_eq a b \<and> \<not> prec.less_eq b a"
    by (auto simp: prec.less_irrefl)
next
  fix n s
  assume "length (node_args n) = 1" "shape_weight (node_shape n) = 0"

  then show "prec.less_eq s (node_shape n)"
    using weightless_unary_greatest
    by (cases "s = node_shape n") simp_all
qed simp

named_notation less_kbo: less_kbo
named_notation less_eq_kbo: less_eq_kbo

end


subsection \<open>Totality on ground terms\<close>

text \<open>With a total precedence, the order is total on ground terms.\<close>

locale sorted_free_term_ground_total_kbo =
  sorted_free_term_kbo +
  prec: total_strict_order where less = less_prec
begin

sublocale sorted_free_term_ground_total_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
proof unfold_locales

  have "t = t' \<or> t \<prec>\<^sub>k\<^sub>b\<^sub>o t' \<or> t' \<prec>\<^sub>k\<^sub>b\<^sub>o t" if "is_ground t" and "is_ground t'" for t t'
    using that
  proof (induction t arbitrary: t' rule: term_induct)
    case (return x)

    then show ?case
      using is_ground_return
      by blast
  next
    case (Node n)

    obtain m where t': "t' = Node m"
    proof (cases t' rule: term_cases)
      case (return x)

      then show ?thesis
        using Node.prems(2) is_ground_return
        by blast
    next
      case t': (Node m)

      then show ?thesis
        by (rule that)
    qed

    have ground_n: "is_ground (Node n)" and ground_m: "is_ground (Node m)"
      using Node.prems
      unfolding t'
      by simp_all

    have vars_n: "scf_vars_ms (Node n) = {#}" and vars_m: "scf_vars_ms (Node m) = {#}"
      using ground_n ground_m
      unfolding scf_vars_ms_empty_iff .

    have vars_mn: "scf_vars_ms (Node m) \<subseteq># scf_vars_ms (Node n)" and
      vars_nm: "scf_vars_ms (Node n) \<subseteq># scf_vars_ms (Node m)"
      unfolding vars_n vars_m
      by simp_all

    show ?case
    proof (cases "weight (Node n) = weight (Node m)")
      case False

      then have "weight (Node m) < weight (Node n) \<or> weight (Node n) < weight (Node m)"
        by linarith

      then show ?thesis
        using vars_mn vars_nm
        unfolding t' less_kbo_def
        by (auto simp del: weight_Node scf_vars_ms_Node)
    next
      case True

      show ?thesis
      proof (cases "node_shape n = node_shape m")
        case False

        then have "node_shape n \<prec>\<^sub>p node_shape m \<or> node_shape m \<prec>\<^sub>p node_shape n"
          using prec.totalp
          unfolding totalp_on_def
          by blast

        then show ?thesis
          using True vars_mn vars_nm
          unfolding t' less_kbo_def
          by (auto simp del: weight_Node scf_vars_ms_Node)
      next
        case shape: True

        have IH: "s = s' \<or> fst (kbo s s') \<or> fst (kbo s' s)"
          if "(s, s') \<in> set (zip (node_args n) (node_args m))" for s s'
        proof -

          have s: "s \<in> node_to_set n"
            using that set_zip_leftD to_set_node_args[of n]
            by fastforce

          have ground_s: "is_ground s" and ground_s': "is_ground s'"
            using that ground_n ground_m set_zip_leftD set_zip_rightD
            unfolding is_ground_Node to_set_node_args[of n] to_set_node_args[of m]
            by fastforce+

          have "s = s' \<or> s \<prec>\<^sub>k\<^sub>b\<^sub>o s' \<or> s' \<prec>\<^sub>k\<^sub>b\<^sub>o s"
            using Node.IH[OF s ground_s ground_s'] .

          then show ?thesis
            unfolding less_kbo_def
            by blast
        qed

        have
          "node_args n = node_args m \<or>
            fst (lex_ext_unbounded kbo (node_args n) (node_args m)) \<or>
            fst (lex_ext_unbounded kbo (node_args m) (node_args n))"
        proof (rule lex_ext_unbounded_total)

          show
            "\<forall>(s, s') \<in> set (zip (node_args n) (node_args m)).
              s = s' \<or> fst (kbo s s') \<or> fst (kbo s' s)"
            using IH
            by blast
        next

          show "snd (kbo s s)" for s
            using kbo.refl
            unfolding less_eq_kbo_def .
        next

          show "length (node_args n) = length (node_args m)"
            using node_shape_arity[OF shape] .
        qed

        then show ?thesis
          using True shape vars_mn vars_nm node_eq_iff[of n m]
          unfolding t' less_kbo_def
          by (auto simp del: weight_Node scf_vars_ms_Node)
      qed
    qed
  qed

  then show "totalp_on {t. is_ground t} (\<prec>\<^sub>k\<^sub>b\<^sub>o)"
    unfolding totalp_on_def
    by blast
qed

end


subsection \<open>Compatibility with contexts\<close>

locale sorted_free_term_context_general_kbo =
  sorted_free_term_context +
  sorted_free_term_general_kbo
begin

sublocale sorted_free_term_context_compatible_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
proof unfold_locales
  fix n i t t'
  assume
    less: "t \<prec>\<^sub>k\<^sub>b\<^sub>o t'" and
    i: "i < length (node_args n)" and
    sort: "term_sort t = term_sort (node_args n ! i)" and
    sort': "term_sort t' = term_sort t"

  show "Node (node_update n i t) \<prec>\<^sub>k\<^sub>b\<^sub>o Node (node_update n i t')"
  proof (rule less_kbo_Node_mono[OF less])

    show "node_shape (node_update n i t) = node_shape (node_update n i t')"
      using i sort sort'
      by simp
  next

    show "node_args (node_update n i t) = take i (node_args n) @ t # drop (Suc i) (node_args n)"
      using i sort
      by (simp add: upd_conv_take_nth_drop)
  next

    show "node_args (node_update n i t') = take i (node_args n) @ t' # drop (Suc i) (node_args n)"
      using i sort sort'
      by (simp add: upd_conv_take_nth_drop)
  qed
qed

sublocale sorted_free_term_subterm_property where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
  by unfold_locales

end

locale sorted_free_term_context_kbo =
  sorted_free_term_context +
  sorted_free_term_kbo
begin

sublocale sorted_free_term_context_general_kbo where
  less_eq_prec = prec.less_eq and scf = "\<lambda>_ _. Suc 0"
  by unfold_locales

end


subsection \<open>The order on sort views\<close>

locale sorted_free_term_grounded_general_kbo =
  sorted_free_term_context_view_grounding +
  sorted_free_term_context_general_kbo
begin

sublocale sorted_free_term_grounded_simplification_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
  by unfold_locales

end

locale sorted_free_term_grounded_total_kbo =
  sorted_free_term_context_view_grounding +
  sorted_free_term_ground_total_kbo
begin

sublocale sorted_free_term_grounded_general_kbo where
  less_eq_prec = prec.less_eq and scf = "\<lambda>_ _. Suc 0"
  by unfold_locales

sublocale sorted_free_term_grounded_total_order where less = "(\<prec>\<^sub>k\<^sub>b\<^sub>o)"
  by unfold_locales

end

end
