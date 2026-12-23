theory Linear_Unification
  imports
    First_Order_Terms.Term_More
begin


section \<open>Linear unification\<close>

text \<open>This section defines a linear unification criteria, which is similar to standard unification
      under the assumption that terms do not feature repeated occurrences of variables. This
      criteria is used as an overapproximation in so-called imperfect filter indexing techniques.\<close>

definition term_unification :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  \<open>term_unification t1 t2 = (\<exists>\<sigma> :: ('f, 'v) subst. t1 \<cdot> \<sigma> = t2 \<cdot> \<sigma>)\<close>

definition term_instantiation :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  \<open>term_instantiation t1 t2 = (\<exists>\<sigma> :: ('f, 'v) subst. t1 = t2 \<cdot> \<sigma>)\<close>

definition term_generalization :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  \<open>term_generalization t1 t2 = term_instantiation t2 t1\<close>

definition term_variant :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  \<open>term_variant t1 t2 = (\<exists>\<sigma> :: ('f, 'v) subst. inj \<sigma> \<and> (\<forall>t \<in> subst_range \<sigma>. is_Var t) \<and> t1 \<cdot> \<sigma> = t2)\<close>

inductive linear_instance :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  li_var: \<open>linear_instance t (Var x)\<close>
| li_func: \<open>length args1 = length args2 \<Longrightarrow> (\<forall>i. i < length args1 \<longrightarrow> linear_instance (args1 ! i) (args2 ! i)) \<Longrightarrow> linear_instance (Fun f args1) (Fun f args2)\<close>

definition linear_generalization :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  \<open>linear_generalization t1 t2 = linear_instance t2 t1\<close>

inductive linear_unification :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  lu_varl: \<open>linear_unification (Var x) t\<close>
| lu_varr: \<open>linear_unification t (Var x)\<close>
| lu_func: \<open>length args1 = length args2 \<Longrightarrow> (\<forall>i. i < length args1 \<longrightarrow> linear_unification (args1 ! i) (args2 ! i)) \<Longrightarrow> linear_unification (Fun f args1) (Fun f args2)\<close>

inductive linear_variant :: \<open>('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool\<close> where
  lv_var: \<open>linear_variant (Var x) (Var y)\<close>
| lv_func: \<open>length args1 = length args2 \<Longrightarrow> (\<forall>i. i < length args1 \<longrightarrow> linear_variant (args1 ! i) (args2 ! i)) \<Longrightarrow> linear_variant (Fun f args1) (Fun f args2)\<close>

lemma linear_unification_necessary_condition:
  \<open>term_unification t1 t2 \<Longrightarrow> linear_unification t1 t2\<close>
proof (induction t1 arbitrary: t2)
  case (Var x)
  then show ?case using lu_varl by fast
next
  case (Fun f f_args)
  then obtain \<sigma> :: \<open>('a, 'b) subst\<close> where h: \<open>(Fun f f_args) \<cdot> \<sigma> = t2 \<cdot> \<sigma>\<close>
    unfolding term_unification_def by blast
  show ?case
  proof (cases t2)
    case (Var y)
    then show ?thesis using lu_varr by fast
  next
    case (Fun g g_args)
    then show ?thesis
      by (smt (verit, del_insts) Fun.IH eval_term.simps(2) h lu_func map_equality_iff nth_mem term.inject(2) term_unification_def)
  qed
qed

lemma linear_instance_necessary_condition:
  \<open>term_instantiation t1 t2 \<Longrightarrow> linear_instance t1 t2\<close>
proof (induction t2 arbitrary: t1)
  case (Var x)
  then show ?case using li_var by fast
next
  case (Fun f f_args)
  then obtain \<sigma> :: \<open>('a, 'b) subst\<close> where h: \<open>t1 = (Fun f f_args) \<cdot> \<sigma>\<close>
    unfolding term_instantiation_def by auto
  show ?case
    by (smt (verit, del_insts) Fun.IH eval_term.simps(2) h term_instantiation_def length_map li_func nth_map nth_mem)
qed

lemma linear_generalization_necessary_condition:
  \<open>term_generalization t1 t2 \<Longrightarrow> linear_generalization t1 t2\<close>
  by (simp add: term_generalization_def linear_generalization_def linear_instance_necessary_condition)

lemma linear_variant_necessary_condition:
  \<open>term_variant t1 t2 \<Longrightarrow> linear_variant t1 t2\<close>
proof (induction t2 arbitrary: t1)
  case (Var x)
  then show ?case
  proof (cases t1)
    case (Var y)
    then show ?thesis using lv_var by auto
  next
    case (Fun g g_args)
    then show ?thesis
      using Var term_variant_def by force
  qed
next
  case (Fun f f_args)
  show ?case
  proof (cases t1)
    case (Var y)
    then obtain \<sigma> :: \<open>('a, 'b) subst\<close> where \<open>(Var y) \<cdot> \<sigma> = Fun f f_args\<close>
                                        and \<open>is_Var (\<sigma> y)\<close>
      using Fun unfolding term_variant_def
      by (metis (mono_tags, lifting) image_iff mem_Collect_eq subst_domain_def subst_range.simps term.disc(1))
    then show ?thesis by force
  next
    case (Fun g g_args)
    then show ?thesis
      by (smt (verit, best) Fun.IH Fun.prems eval_term.simps(2) length_map lv_func nth_map nth_mem term_variant_def term.inject(2))
  qed
qed

lemma linear_variant_refl: \<open>linear_variant t t\<close>
  by (induction t; simp add: lv_var lv_func)

lemma linear_variant_trans: \<open>linear_variant t1 t2 \<Longrightarrow> linear_variant t2 t3 \<Longrightarrow> linear_variant t1 t3\<close>
  by (induction t2 arbitrary: t1 t3; smt (verit, ccfv_threshold) linear_variant.simps nth_mem term.distinct(1) term.inject(2))

lemma linear_instance_refl: \<open>linear_instance t t\<close>
  by (induction t; simp add: li_var li_func)

lemma linear_instance_trans: \<open>linear_instance t1 t2 \<Longrightarrow> linear_instance t2 t3 \<Longrightarrow> linear_instance t1 t3\<close>
  by (induction t2 arbitrary: t1 t3; smt (verit, ccfv_threshold) linear_instance.simps nth_mem term.distinct(1) term.inject(2))

lemma linear_unification_refl: \<open>linear_unification t t\<close>
  by (induction t; simp add: lu_varl lu_func)

subsection \<open>Term symbols\<close>

text \<open>This subsection defines the symbols used for indexing, with a single symbol \<open>Star\<close>
      corresponding to any occurrence of a variable in a term.\<close>

datatype 'f symbol =
	Star
| F 'f nat

fun arity :: \<open>('f, 'v) term \<Rightarrow> nat\<close> where
  \<open>arity (Var x) = 0\<close>
| \<open>arity (Fun f largs) = length largs\<close>

fun symbol_arity :: \<open>'f symbol \<Rightarrow> nat\<close> where
  \<open>symbol_arity Star = 0\<close>
| \<open>symbol_arity (F f n) = n\<close>

fun root_symbol :: \<open>('f, 'v) term \<Rightarrow> 'f symbol\<close> where
  \<open>root_symbol (Var x) = Star\<close>
| \<open>root_symbol (Fun f f_args) = F f (length f_args)\<close>

lemma symbol_arity_root [simp]: \<open>symbol_arity (root_symbol t) = num_args t\<close>
  by (cases t; auto)

lemma term_induct2: \<open>(\<And>x. P (Var x)) \<Longrightarrow>(\<And>f f_args. (\<And>x. x < (length f_args) \<Longrightarrow> P (f_args !x)) \<Longrightarrow> P (Fun f f_args)) \<Longrightarrow> P a\<close>
  by (rule term.induct) (auto intro: nth_mem)

subsection \<open>Preorder strings\<close>

text \<open>This subsection defines preorder string representations of terms, which use the previously
      defined symbols.\<close>

fun preorder_string :: \<open>('f, 'v) term \<Rightarrow> ('f symbol) list\<close> where
  \<open>preorder_string (Var x) = [Star]\<close>
| \<open>preorder_string (Fun f f_args) = F f (length f_args) # concat (map preorder_string f_args)\<close>

lemma preorder_string_alt_def: \<open>preorder_string t = root_symbol t # concat (map preorder_string (args t))\<close>
  by (cases t; simp)

lemma non_empty_preorder_string [simp]: \<open>preorder_string t \<noteq> []\<close>
  using preorder_string.elims by blast

lemma linear_variant_same_preorder_string: \<open>linear_variant t1 t2 \<Longrightarrow> preorder_string t1 = preorder_string t2\<close>
proof (induction rule: linear_variant.induct)
  case (lv_var x y)
  then show ?case by simp
next
  case (lv_func args1 args2 f)
  then show ?case by (simp_all; metis nth_map_conv)
qed

lemma root_symbol_arity: \<open>root_symbol t1 = root_symbol t2 \<Longrightarrow> arity t1 = arity t2\<close>
  by (metis arity.simps(1) arity.simps(2) root_symbol.elims symbol.distinct(1) symbol.inject)

lemma preorder_string_root_symbol: \<open>preorder_string t1 = preorder_string t2 \<Longrightarrow> root_symbol t1 = root_symbol t2\<close>
  by (simp add: preorder_string_alt_def)

lemma preorder_string_arity: \<open>preorder_string s = preorder_string t \<Longrightarrow> arity s = arity t\<close>
  using root_symbol_arity preorder_string_root_symbol by blast

lemma linear_variant_length: \<open>linear_variant t1 t2 \<Longrightarrow> length (preorder_string t1) = length (preorder_string t2)\<close>
proof (induction rule: linear_variant.induct)
  case (lv_var x y)
  then show ?case by auto
next
  case (lv_func args1 args2 f)
  then have \<open>sum_list (map length (map preorder_string args1)) = sum_list (map length (map preorder_string args2))\<close>
    by (metis (no_types, lifting) length_map map_nth_eq_conv)
  then have \<open>length (concat (map preorder_string args1)) = length (concat (map preorder_string args2))\<close>
    using length_concat by metis
  then show ?case by auto
qed

lemma linear_instance_length: \<open>linear_instance t1 t2 \<Longrightarrow> length (preorder_string t2) \<le> length (preorder_string t1)\<close>
proof (induction rule: linear_instance.induct)
  case (li_var t x)
  then show ?case
    using le_Suc_eq by fastforce
next
  case (li_func args1 args2 f)
  then have \<open>sum_list (map length (map preorder_string args2)) \<le> sum_list (map length (map preorder_string args1))\<close>
    by (simp add: sum_list_mono2)
  then have \<open>length (concat (map preorder_string args2)) \<le> length (concat (map preorder_string args1))\<close>
    using length_concat by metis
  then show ?case by auto
qed

lemma length_preorder_string_sum_arities:
  \<open>length (preorder_string t) = Suc (sum_list (map symbol_arity (preorder_string t)))\<close>
proof (induction t)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  have \<open>length (concat (map preorder_string f_args)) = sum_list (map length (map preorder_string f_args))\<close>
    using length_concat by blast
  also have \<open>... = sum_list (map (length \<circ> preorder_string) f_args)\<close> by auto
  also have \<open>... = (\<Sum>t\<leftarrow>f_args. Suc (sum_list (map symbol_arity (preorder_string t))))\<close>
    by (metis (mono_tags, lifting) Fun comp_apply map_eq_conv)
  also have \<open>... = length f_args + (\<Sum>t\<leftarrow>f_args. sum_list (map symbol_arity (preorder_string t)))\<close>
    by (simp add: sum_list_Suc)
  also have \<open>... = length f_args + sum_list (map symbol_arity (concat (map preorder_string f_args)))\<close>
    by (induction f_args) auto
  finally show ?case by auto
qed

lemma length_concat_map_preorder_string: \<open>length (concat (map preorder_string ts)) = sum_list (map symbol_arity (concat (map preorder_string ts))) + length ts\<close>
proof (induction ts)
  case Nil
  then show ?case by auto
next
  case (Cons a ts)
  then show ?case
    using length_preorder_string_sum_arities by auto
qed

lemma arity_last_symbol: \<open>symbol_arity (last (preorder_string t)) = 0\<close>
proof (induction t)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  consider \<open>f_args = []\<close> | \<open>\<exists>xs x. f_args = xs @ [x]\<close>
    by (meson rev_exhaust)
  then show ?case
  proof cases
    case 1
    then show ?thesis by auto
  next
    case 2
    then obtain xs x where \<open>f_args = xs @ [x]\<close> by auto
    then show ?thesis using Fun.IH by auto
  qed
qed

lemma concat_decompose: \<open>l1 @ s # l2 = concat (Cons x xs) \<Longrightarrow>
                         (\<exists>l3. l1 = x @ l3 \<and> l3 @ s # l2 = concat xs)
                         \<or> (\<exists>l3. l2 = l3 @ concat xs \<and> l1 @ s # l3 = x)\<close>
proof -
  assume \<open>l1 @ s # l2 = concat (Cons x xs)\<close>
  then have h: \<open>l1 @ s # l2 = x @ concat xs\<close> by auto
  show ?thesis
  proof (cases \<open>length x \<le> length l1\<close>)
    case True
    then show ?thesis using h
      by (smt (verit, ccfv_SIG) append_eq_append_conv append_eq_append_conv2 nle_le prefixI prefix_length_le)
  next
    case False
    then have \<open>length x > length l1\<close> by auto
    then show ?thesis using h
      by (smt (z3) append_Cons append_eq_append_conv2 append_eq_conv_conj id_take_nth_drop list.inject)
  qed
qed

lemma concat_map_preorder_string_decompose: \<open>l1 @ s # l2 = concat (map preorder_string f_args) \<Longrightarrow>
                                        (\<exists>f_args1 t f_args2 ss1 ss2. f_args = f_args1 @ t # f_args2
                                                                   \<and> preorder_string t = ss1 @ s # ss2
                                                                   \<and> l2 = ss2 @ concat (map preorder_string f_args2))\<close>
proof (induction f_args arbitrary: l1 l2)
  case Nil
  then show ?case by auto
next
  case (Cons t ts)
  then consider \<open>\<exists>l3. l1 = preorder_string t @ l3 \<and> l3 @ s # l2 = concat (map preorder_string ts)\<close>
              | \<open>\<exists>l3. l2 = l3 @ concat (map preorder_string ts) \<and> l1 @ s # l3 = preorder_string t\<close>
    using concat_decompose by (smt (verit, ccfv_threshold) list.simps(9))
  then show ?case
  proof cases
    case 1
    then show ?thesis
      by (metis Cons.IH Cons_eq_appendI)
  next
    case 2
    then show ?thesis
      by (metis append_self_conv2)
  qed
qed

lemma preorder_string_prefix_bound: \<open>preorder_string s = t @ u # v \<Longrightarrow> symbol_arity u + sum_list (map symbol_arity v) < Suc (length v)\<close>
proof (induction s arbitrary: t v)
  case (Var x)
  then have \<open>v = [] \<and> u = Star\<close>
    by (simp add: Cons_eq_append_conv)
  then show ?case by auto
next
  case (Fun f f_args)
  show ?case
  proof (cases t)
    case Nil
    then have \<open>u = F f (length f_args) \<and> v = concat (map preorder_string f_args)\<close>
      using Fun.prems by auto
    then show ?thesis
      by (metis length_Cons length_preorder_string_sum_arities less_Suc_eq list.simps(9) preorder_string.simps(2) sum_list.Cons)
  next
    case (Cons x t1)
    then have \<open>t1 @ u # v = concat (map preorder_string f_args)\<close>
      using Fun.prems by auto
    then obtain s1 f_args1 us1 us2 f_args2
      where h: \<open>f_args = f_args1 @ s1 # f_args2
               \<and> preorder_string s1 = us1 @ u # us2
               \<and> v = us2 @ concat (map preorder_string f_args2)\<close>
      using concat_map_preorder_string_decompose [of t1 u v f_args] by blast
    have \<open>symbol_arity u + sum_list (map symbol_arity v) = symbol_arity u + sum_list (map symbol_arity us2) + sum_list (map symbol_arity (concat (map preorder_string f_args2)))\<close>
      using h by auto
    also have \<open>... \<le> symbol_arity u + sum_list (map symbol_arity us2) + sum_list (map symbol_arity (concat (map preorder_string f_args2))) + length f_args2\<close>
      by auto
    also have \<open>... = symbol_arity u + sum_list (map symbol_arity us2) + length (concat (map preorder_string f_args2))\<close>
      using length_concat_map_preorder_string [of f_args2] by auto
    also have \<open>... < Suc (length us2) + length (concat (map preorder_string f_args2))\<close>
      using Fun.IH h by auto
    also have \<open>... = Suc (length v)\<close>
      using h by auto
    finally show ?thesis by auto
  qed
qed

lemma preorder_string_prefix: \<open>preorder_string s @ l = preorder_string t \<Longrightarrow> l = []\<close>
proof -
  assume h: \<open>preorder_string s @ l = preorder_string t\<close>
  then have h0: \<open>sum_list (map symbol_arity l) = length l\<close>
    by (smt (verit, best) ab_semigroup_add_class.add_ac(1) add_left_imp_eq length_append length_preorder_string_sum_arities map_append plus_1_eq_Suc sum_list_append)
  show ?thesis
  proof (rule ccontr)
    assume \<open>l \<noteq> []\<close>
    then obtain u us where \<open>l = Cons u us\<close>
      by (metis list.exhaust)
    then have \<open>sum_list (map symbol_arity l) < length l\<close>
      using preorder_string_prefix_bound h
      by (metis length_Cons list.simps(9) sum_list.Cons)
    then show False using h0 by auto
  qed
qed

lemma preorder_string_prefix_take: \<open>preorder_string s = take n (preorder_string t) \<Longrightarrow> n \<ge> length (preorder_string t)\<close>
  by (metis take_all_iff preorder_string_prefix append_take_drop_id eq_imp_le)

lemma take_concat: \<open>i < length (concat xss) \<Longrightarrow> \<exists>j k. j < length xss \<and> k \<le> length (xss ! j) \<and> take i (concat xss) = concat (take j xss) @ take k (xss ! j)\<close>
proof (induction xss arbitrary: i)
  case Nil
  then show ?case by auto
next
  case (Cons a xss)
  show ?case
  proof (cases \<open>i \<le> length a\<close>)
    case True
    then have \<open>take i (concat (a # xss)) = concat (take 0 (a # xss)) @ take i ((a # xss) ! 0)\<close> by auto
    then show ?thesis using True by fastforce
  next
    case False
    then obtain j k where \<open>j < length xss \<and> k \<le> length (xss ! j) \<and> take i (concat (a # xss)) = a @ concat (take j xss) @ take k (xss ! j)\<close> using Cons by force
    then show ?thesis by force
  qed
qed

lemma string_sum_arities_prefix: \<open>n < length (preorder_string t) \<Longrightarrow> n < Suc (sum_list (map symbol_arity (take n (preorder_string t))))\<close>
proof (induction t arbitrary: n)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  show ?case
  proof (cases n)
    case 0
    then show ?thesis by auto
  next
    case (Suc m)
    then have \<open>m < length (concat (map preorder_string f_args))\<close> using Fun by auto
    then obtain j k where \<open>take m (concat (map preorder_string f_args)) = concat (take j (map preorder_string f_args)) @ take k ((map preorder_string f_args) ! j)\<close>
                      and \<open>j < length f_args\<close>
                      and \<open>k \<le> length ((map preorder_string f_args) ! j)\<close>
      using take_concat length_map by metis
    then have h0: \<open>take m (concat (map preorder_string f_args)) = concat (map preorder_string (take j f_args)) @ take k (preorder_string (f_args ! j))\<close>
      by (metis take_map nth_map)
    then have h1: \<open>take n (preorder_string (Fun f f_args)) = F f (length f_args) # concat (map preorder_string (take j f_args)) @ take k (preorder_string (f_args ! j))\<close> using Suc by auto
    then have \<open>n = 1 + length (concat (map preorder_string (take j f_args))) + k\<close>
      using \<open>j < length f_args\<close> \<open>k \<le> length ((map preorder_string f_args) ! j)\<close> Fun.prems length_take [of n \<open>preorder_string (Fun f f_args)\<close>] by auto
    then have h2: \<open>n = 1 + sum_list (map symbol_arity (concat (map preorder_string (take j f_args)))) + j + k\<close>
      using length_concat_map_preorder_string [of \<open>take j f_args\<close>] \<open>j < length f_args\<close> by auto
    then have h3: \<open>sum_list (map symbol_arity (take n (preorder_string (Fun f f_args)))) = length f_args + sum_list (map symbol_arity (concat (map preorder_string (take j f_args)))) + sum_list (map symbol_arity (take k (preorder_string (f_args ! j))))\<close>
      using h1 by auto
    then show ?thesis
    proof (cases \<open>k = length (preorder_string (f_args ! j))\<close>)
      case True
      then have \<open>take m (concat (map preorder_string f_args)) = concat (map preorder_string (take (Suc j) f_args))\<close>
        using h0 \<open>j < length f_args\<close> take_Suc_conv_app_nth [of j f_args] by auto
      then show ?thesis
        by (smt (verit) h2 h3 True \<open>m < length (concat (map preorder_string f_args))\<close> add.commute add_Suc_right add_less_mono1 dual_order.refl
            length_preorder_string_sum_arities linorder_not_le plus_1_eq_Suc take_all_iff)
    next
      case False
      then have \<open>k < Suc (sum_list (map symbol_arity (take k (preorder_string (f_args ! j)))))\<close>
        using Fun.IH \<open>j < length f_args\<close> \<open>k \<le> length (map preorder_string f_args ! j)\<close> by auto
      then show ?thesis using h2 h3 \<open>j < length f_args\<close> by linarith
    qed
  qed
qed

lemma preorder_string_prefix_sum_arities: \<open>n < length (preorder_string t) \<Longrightarrow> sum_list (map symbol_arity (take n (preorder_string t))) \<ge> n\<close>
proof (induction n)
  case 0
  then show ?case by auto
next
  case (Suc m)
  then consider \<open>m < sum_list (map symbol_arity (take m (preorder_string t)))\<close> | \<open>m = sum_list (map symbol_arity (take m (preorder_string t)))\<close> by linarith
  then show ?case
  proof cases
    case 1
    have \<open>take (Suc m) (preorder_string t) = take m (preorder_string t) @ [preorder_string t ! m]\<close>
      using \<open>Suc m < length (preorder_string t)\<close> take_Suc_conv_app_nth [of m \<open>preorder_string t\<close>] by linarith
    then show ?thesis using 1 by auto
  next
    case 2
    have \<open>length (take m (preorder_string t)) = m\<close> using Suc.prems by auto
    then have \<open>length (preorder_string t) = m + length (drop m (preorder_string t))\<close> by auto
    then have \<open>Suc (sum_list (map symbol_arity (preorder_string t))) = m + length (drop m (preorder_string t))\<close>
      by (simp add: length_preorder_string_sum_arities)
    show ?thesis
    proof (cases \<open>symbol_arity (preorder_string t ! m)\<close>)
      case 0
      then have \<open>sum_list (map symbol_arity (take (Suc m) (preorder_string t))) = sum_list ((map symbol_arity (take m (preorder_string t))))\<close>
        by (simp add: Suc.prems Suc_lessD take_Suc_conv_app_nth)
      then have \<open>sum_list (map symbol_arity (take (Suc m) (preorder_string t))) = length (take m (preorder_string t))\<close>
        using 2 Suc.prems by fastforce
      then have \<open>Suc (sum_list (map symbol_arity (take (Suc m) (preorder_string t)))) = length (take (Suc m) (preorder_string t))\<close>
        using Suc.prems by auto
      then show ?thesis
        using Suc.prems string_sum_arities_prefix by fastforce
    next
      case (Suc m')
      then have \<open>sum_list (map symbol_arity (take (Suc m) (preorder_string t))) = sum_list ((map symbol_arity (take m (preorder_string t)) @ [Suc m']))\<close>
        by (simp add: Suc.prems Suc_lessD take_Suc_conv_app_nth)
      then show ?thesis using 2 by auto
    qed
  qed
qed

lemma preorder_string_suffix: \<open>preorder_string s = l @ take n (preorder_string t) \<Longrightarrow> n = 0 \<or> n \<ge> length (preorder_string t)\<close>
proof -
  assume h: \<open>preorder_string s = l @ take n (preorder_string t)\<close>
  then have \<open>length l + length (take n (preorder_string t)) = Suc (sum_list (map symbol_arity (preorder_string s)))\<close>
    using length_preorder_string_sum_arities [of s] by auto
  show ?thesis
  proof (rule ccontr)
    assume h0: \<open>\<not> (n = 0 \<or> length (preorder_string t) \<le> n)\<close>
    then have \<open>take n (preorder_string t) \<noteq> [] \<and> drop n (preorder_string t) \<noteq> []\<close> by auto
    then obtain u us v vs where \<open>take n (preorder_string t) = Cons u us \<and> drop n (preorder_string t) = Cons v vs\<close>
      by (metis list.exhaust)
    then show False using h h0 append_take_drop_id preorder_string_prefix_sum_arities [of n t]
      by (metis add_right_cancel diff_add_inverse length_Cons length_append length_drop less_imp_add_positive linorder_not_le list.simps(9) preorder_string_prefix_bound sum_list.Cons)
  qed
qed

lemma concat_map_preorder_string_congruence: \<open>concat (map preorder_string l1) = concat (map preorder_string l2) \<Longrightarrow> (\<forall>(s, t) \<in> set (zip l1 l2). preorder_string s = preorder_string t)\<close>
proof (induction l1 arbitrary: l2)
  case Nil
  then show ?case by auto
next
  case (Cons s ss)
  then show ?case
  proof (cases l2)
    case Nil
    then show ?thesis by auto
  next
    case (Cons t ts)
    then have h1: \<open>preorder_string s @ concat (map preorder_string ss) = preorder_string t @ concat (map preorder_string ts)\<close>
      using Cons.prems by auto
    then have h2: \<open>preorder_string s = preorder_string t\<close> using preorder_string_prefix
      by (smt (verit, best) append_eq_append_conv2)
    from h1 h2 show ?thesis using Cons.IH
      using local.Cons by auto
  qed
qed

lemma preorder_string_congruence: \<open>preorder_string s = preorder_string t \<Longrightarrow>
                                  (\<forall>i < arity s. preorder_string (args s ! i) = preorder_string (args t ! i))\<close>
proof -
  assume h: \<open>preorder_string s = preorder_string t\<close>
  show ?thesis
  proof (cases s)
    case (Var x)
    then show ?thesis by auto
  next
    case f: (Fun f f_args)
    then show ?thesis
    proof (cases t)
      case (Var y)
      then show ?thesis using f h by auto
    next
      case (Fun g g_args)
      then show ?thesis using h f concat_map_preorder_string_congruence
        by (metis (mono_tags, lifting) arity.simps(2) list.inject list_all2_iff list_all2_nthD2 preorder_string_alt_def preorder_string_arity term.sel(4))
    qed
  qed
qed

lemma same_preorder_string_linear_variant: \<open>preorder_string s = preorder_string t \<Longrightarrow> linear_variant s t\<close>
proof (induction s arbitrary: t rule: term_induct2)
  case (1 x)
  then show ?case using 1  
    by (metis lv_var preorder_string.elims preorder_string_root_symbol root_symbol.simps(1) root_symbol.simps(2) symbol.distinct(1))
next
  case (2 f f_args)
  have h: \<open>\<forall>i<arity(Fun f f_args). preorder_string (f_args ! i) = preorder_string (args t ! i)\<close>
    by (metis 2(2) preorder_string_congruence term.sel(4))
  then show ?case
  proof(cases t)
    case (Var y)
    then show ?thesis
      using 2 by force 
  next
    case (Fun g g_args)
    then show ?thesis using Fun 2   
      by (simp add: h lv_func)
  qed
qed

end