theory Discrimination_Tree
  imports
    Linear_Unification
    Update_Map_Entries
begin

section \<open>Discrimination trees\<close>

datatype (plugins del: size) ('f,'v) dt_trie =
  DTLeaf \<open>('f,'v) term set\<close>
| is_DTNode: DTNode \<open>(('f symbol , ('f, 'v) dt_trie) fmap)\<close>

abbreviation empty_dt_trie :: \<open>('f, 'v) dt_trie\<close> where \<open>empty_dt_trie \<equiv> DTNode fmempty\<close>

function (domintros) depth_dt_trie :: \<open>('f,'v) dt_trie \<Rightarrow> nat\<close> where
  \<open>depth_dt_trie (DTLeaf t) = 1\<close>
| \<open>depth_dt_trie (DTNode m) = Suc (Max (depth_dt_trie ` (fmran' m)))\<close>
  by pat_completeness auto
termination
proof (intro allI)
  fix x :: \<open>('f, 'v) dt_trie\<close>
  show \<open>depth_dt_trie_dom x\<close>
  proof (induction x)
    case (DTLeaf ts)
    then show ?case
      by (simp add: depth_dt_trie.domintros(1))
  next
    case (DTNode m)
    then show ?case
      using depth_dt_trie.domintros(2) by blast
  qed
qed

instantiation dt_trie :: (type, type) size
begin

definition size_dt_trie where
  size_dt_trie_overloaded_def: \<open>size_dt_trie = depth_dt_trie\<close>
instance ..

end

lemma subdt_trie_size_lt [simp]: \<open>x \<in> fmran' m \<Longrightarrow> size x < size (DTNode m)\<close>
  by (simp add: fmran'_alt_def le_imp_less_Suc size_dt_trie_overloaded_def)

fun to_set :: \<open>('f,'v) dt_trie \<Rightarrow> ('f,'v) term set\<close> where
  \<open>to_set (DTLeaf s) = s\<close>
| \<open>to_set (DTNode m) = \<Union> (to_set ` (fmran' m))\<close>


inductive subdt_trie_at_path :: \<open>('f, 'v) dt_trie \<Rightarrow> ('f symbol) list \<Rightarrow> ('f, 'v) dt_trie \<Rightarrow> bool\<close> where
  subdt_trie_at_path_empty: \<open>subdt_trie_at_path t [] t\<close>
| subdt_trie_at_path_step: \<open>m $$ s = Some tr \<Longrightarrow> subdt_trie_at_path tr p t0 \<Longrightarrow> subdt_trie_at_path (DTNode m) (s # p) t0\<close>

lemma subdt_trie_at_path_trans: \<open>subdt_trie_at_path tr1 p1 tr2 \<Longrightarrow> subdt_trie_at_path tr2 p2 tr3 \<Longrightarrow> subdt_trie_at_path tr1 (p1 @ p2) tr3\<close>
proof (induction p1 arbitrary: tr1)
  case Nil
  then show ?case
    using subdt_trie_at_path.cases by auto
next
  case (Cons a p1)
  then show ?case
    by (smt (verit, ccfv_threshold) Cons_eq_appendI list.distinct(1) list.inject subdt_trie_at_path.simps)
qed

lemma subdt_toset: \<open>subdt_trie_at_path tr p (DTLeaf (insert t ts)) \<Longrightarrow> t \<in> to_set tr\<close>
proof (induction tr arbitrary: ts p)
  case (DTLeaf ts2) 
  then show ?case
    using subdt_trie_at_path.cases by auto
next
  case (DTNode m)
  then obtain s tr p2 where \<open>m $$ s = Some tr\<close>
                        and \<open>subdt_trie_at_path tr p2 (DTLeaf (insert t ts))\<close>
    by (metis dt_trie.distinct(1) dt_trie.sel(2) subdt_trie_at_path.simps)
  then show ?case
    by (metis DTNode.IH UN_I fmran'I to_set.simps(2))
qed

subsection \<open>Preliminaries: term traversal\<close>

text \<open>This subsection defines the extended positions of a term, which include its standard
      positions plus a special position \<open>None\<close> that corresponds to the end of the traversal of that
      term. Two functions \<open>after_position\<close> and \<open>next_position\<close> are also defined, they are used to
      enumerate extended positions in the order in which they are visited in a preorder traversal.
      These functions are used to retrieve terms from the index.\<close>

type_synonym epos = \<open>pos option\<close>

fun eposs :: \<open>('f, 'v) term  \<Rightarrow> epos set\<close> where
 \<open>eposs t = insert None (Some ` poss t)\<close>

lemma finite_eposs: \<open>finite (eposs t)\<close>
  by simp

lemma nil_in_eposs: \<open>Some [] \<in> eposs t\<close>
  by simp

lemma None_in_eposs: \<open>None \<in> eposs t\<close>
  by simp

lemma poss_in_eposs: \<open>p \<in> poss t \<Longrightarrow> Some p  \<in> eposs t\<close>
  by simp

fun after_position :: \<open>('f, 'v) term \<Rightarrow> pos \<Rightarrow> epos\<close> where
  \<open>after_position t [] = None\<close>
| \<open>after_position t p = (let i = last p; ps = butlast p in
                         if Suc i < arity (t |_ ps)
                         then Some (ps @ [Suc i])
                         else after_position t ps)\<close>
  
fun next_position :: \<open>('f, 'v) term \<Rightarrow> pos \<Rightarrow> epos\<close> where
  \<open>next_position t p = (if arity (t |_ p) = 0 then after_position t p else Some (p @ [0]))\<close>

lemma after_position_subterm: \<open>p1 \<in> poss t \<Longrightarrow> after_position (t |_ p1) p2 = Some p3 \<Longrightarrow> after_position t (p1 @ p2) = Some (p1 @ p3)\<close>
proof (induction p2 rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc i ps)
  then show ?case
    by (smt (verit, best) after_position.elims append.assoc option.inject snoc_eq_iff_butlast subt_at_append)
qed

lemma next_position_subterm: \<open>p1 \<in> poss t \<Longrightarrow> next_position (t |_ p1) p2 = Some p3 \<Longrightarrow> next_position t (p1 @ p2) = Some (p1 @ p3)\<close>
  using after_position_subterm by fastforce

lemma in_after_poss: 
  assumes \<open>p \<in> poss t\<close> 
    and \<open>after_position t p = Some q\<close> 
  shows \<open>q \<in> poss t\<close>
  using assms
proof (induction p rule: rev_induct)
  case Nil
  then show ?case by simp
next
  case (snoc i ps)
  then show ?case
  proof (cases \<open>arity (t |_ ps)\<close>)
    case 0
    then show ?thesis
      by (smt (verit, del_insts) after_position.elims args_poss arity.simps(2) butlast_snoc empty_pos_in_poss option.distinct(1) option.inject poss_Cons_poss
          poss_append_poss snoc.IH snoc.prems(1,2) term.sel(4))
  next
    case (Suc _)
    then show ?thesis
      by (smt (verit) after_position.elims append_is_Nil_conv args_poss arity.simps(2) butlast_snoc empty_pos_in_poss option.inject poss_Cons_poss poss_append_poss
          snoc.IH snoc.prems(1,2) term.sel(4))
  qed
qed

lemma next_position_in_poss:  
  assumes \<open>p \<in> poss t\<close>
      and \<open>next_position t p = Some q\<close> 
    shows \<open>q \<in> poss t\<close>
  using assms
  by (smt (verit, del_insts) arity.elims empty_pos_in_poss in_after_poss length_greater_0_conv list.size(3) next_position.simps option.inject poss_Cons_poss
      poss_append_poss term.sel(4))

lemma in_after_eposs: 
  assumes \<open>p \<in> poss t\<close> 
    shows \<open>after_position t p \<in> eposs t\<close>
  using in_after_poss assms
  by (metis eposs.elims in_these_eq insertCI option.exhaust_sel these_image_Some_eq)

lemma next_position_in_eposs:  
  assumes \<open>p \<in> poss t\<close> 
   shows  \<open>next_position t p \<in> eposs t\<close>
  by (metis assms eposs.elims image_eqI in_after_eposs insertCI next_position.elims next_position_in_poss)

lemma after_position_none_butlast: \<open>after_position t (ps @ [i]) = None \<Longrightarrow> after_position t ps = None\<close>
  by (smt (verit, ccfv_SIG) after_position.elims option.discI snoc_eq_iff_butlast)

lemma after_position_last:
  assumes \<open>after_position t p1 = Some p2\<close>
  obtains i where \<open>last p2 = Suc i\<close>
  using assms
proof (induction p1 rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc i ps)
  then show ?case
    by (smt (verit, best) after_position.elims butlast_snoc last_snoc option.distinct(1) option.inject)
qed

lemma before_position_none:
  assumes \<open>after_position t p1 = None\<close>
      and \<open>p1 \<in> poss t\<close>
    shows \<open>\<forall>p2 i p3. p1 = p2 @ [i] @ p3 \<longrightarrow> arity (t |_ p2) = Suc i\<close>
  using assms
proof (induction p1 rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc i ps)
  show ?case
  proof (cases \<open>Suc i < arity (t |_ ps)\<close>)
    case True
    then show ?thesis
      by (smt (verit, best) after_position.elims butlast_snoc last_snoc length_append_singleton list.size(3) old.nat.distinct(1) option.distinct(1)
          snoc.prems(1))
  next
    case False
    then have \<open>Suc i = arity (t |_ ps)\<close>
      by (metis Suc_lessI snoc.prems(2) args_poss arity.simps(2) subterm_poss_conv)
    then show ?thesis
      by (smt (verit, ccfv_SIG) False after_position.elims append.right_neutral append_is_Nil_conv butlast_append butlast_snoc last_snoc poss_append_poss snoc.IH
          snoc.prems(1,2))
  qed
qed

lemma before_position_some:
  assumes \<open>after_position t p1 = Some p2\<close>
      and \<open>p1 \<in> poss t\<close>
    shows \<open>\<exists>p3. p1 = butlast p2 @ (last p2 - 1) # p3 \<and> (\<forall>p5 i p6. p3 = p5 @ [i] @ p6 \<longrightarrow> arity (t |_ (butlast p2 @ (last p2 - 1) # p5)) = Suc i)\<close>
  using assms
proof (induction p1 arbitrary: p2 rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc i ps)
  then have h: \<open>ps \<in> poss t\<close> by simp
  show ?case
  proof (cases \<open>Suc i < arity (t |_ ps)\<close>)
    case True
    then have \<open>p2 = ps @ [Suc i]\<close>
      by (smt (verit) Nil_is_append_conv after_position.elims butlast_snoc last_snoc list.discI option.inject snoc.prems(1))
    then show ?thesis by auto
  next
    case False
    then have \<open>after_position t ps = Some p2\<close>
      by (smt (verit, best) after_position.elims snoc.prems(1) snoc_eq_iff_butlast)
    then obtain p3 where \<open>ps = butlast p2 @ (last p2 - 1) # p3\<close>
                     and \<open>\<forall>p5 i p6. p3 = p5 @ [i] @ p6 \<longrightarrow> arity (t |_ (butlast p2 @ (last p2 - 1) # p5)) = Suc i\<close>
      using snoc.IH [of p2] h by blast
    moreover have \<open>arity (t |_ ps) = Suc i\<close>
      by (metis False snoc.prems(2) Suc_lessI args_poss arity.simps(2) subterm_poss_conv)
    ultimately show ?thesis
      by (smt (verit, ccfv_threshold) append.assoc append.right_neutral append_Cons butlast_append butlast_snoc last_appendL last_appendR last_snoc
          list.distinct(1))
  qed
qed

lemma before_position_prefix:
  assumes \<open>ps1 \<in> poss t\<close>
      and \<open>ps2 \<in> poss t\<close>
      and \<open>after_position t ps1 = after_position t ps2\<close>
    shows \<open>prefix ps1 ps2 \<or> prefix ps2 ps1\<close>
proof -
  obtain ps3 ps1' ps2' where h0: \<open>ps1 = ps3 @ ps1'\<close>
                         and h1: \<open>ps2 = ps3 @ ps2'\<close>
                         and h2: \<open>\<forall>p2 i p3. ps1' = p2 @ [i] @ p3 \<longrightarrow> arity (t |_ (ps3 @ p2)) = Suc i\<close>
                         and h3: \<open>\<forall>p2 i p3. ps2' = p2 @ [i] @ p3 \<longrightarrow> arity (t |_ (ps3 @ p2)) = Suc i\<close>
  proof (cases \<open>after_position t ps1\<close>)
    case None
    then show ?thesis
      by (smt (verit, del_insts) assms before_position_none eq_Nil_appendI that)
  next
    case (Some p)
    obtain p3 where \<open>ps1 = (butlast p @ [last p - 1]) @ p3\<close>
                and \<open>\<forall>p5 i p6. p3 = p5 @ [i] @ p6 \<longrightarrow> arity (t |_ ((butlast p @ [last p - 1]) @ p5)) = Suc i\<close>
      using assms before_position_some [of t ps1 p] Some by auto
    moreover obtain p4 where \<open>ps2 = (butlast p @ [last p - 1]) @ p4\<close>
                and \<open>\<forall>p5 i p6. p4 = p5 @ [i] @ p6 \<longrightarrow> arity (t |_ ((butlast p @ [last p - 1]) @ p5)) = Suc i\<close>
      using assms before_position_some [of t ps2 p] Some by auto
    ultimately show ?thesis
      using that by blast
  qed
  from h2 h3 have \<open>prefix ps1' ps2' \<or> prefix ps2' ps1'\<close>
  proof (induction ps1' arbitrary: ps2' ps3)
    case Nil
    then show ?case by simp
  next
    case (Cons i ps1'')
    then show ?case
    proof (cases ps2')
      case Nil
      then show ?thesis by auto
    next
      case (Cons j ps2'')
      then have \<open>i = j\<close>
        using Cons.prems(1,2) by fastforce
      then have \<open>prefix ps1'' ps2'' \<or> prefix ps2'' ps1''\<close>
        using Cons.IH [of \<open>ps3 @ [i]\<close> ps2''] Cons.prems(1,2) local.Cons by auto
      then show ?thesis
        using local.Cons \<open>i = j\<close> by auto
    qed
  qed
  then show ?thesis
    using h0 h1 by auto
qed

lemma unique_leaf_position:
  assumes \<open>p1 \<in> poss t\<close>
      and \<open>prefix p2 p1\<close>
      and \<open>arity (t |_ p2) = 0\<close>
    shows \<open>p1 = p2\<close>
proof -
  obtain p3 where h: \<open>p1 = p2 @ p3\<close>
    using assms(2) prefix_def by blast
  then have \<open>p3 = []\<close>
    by (smt (verit, ccfv_threshold) Cons_poss_Var arity.elims assms(1,3) bot_nat_0.extremum_strict h poss_Cons_poss poss_append_poss term.sel(4) subt_at.elims)
  then show ?thesis using h by auto
qed

lemma before_position_unique_leaf:
  assumes \<open>p1 \<in> poss t\<close>
      and \<open>p2 \<in> poss t\<close>
      and \<open>after_position t p1 = after_position t p2\<close>
      and \<open>arity (t |_ p1) = 0\<close>
      and \<open>arity (t |_ p2) = 0\<close>
    shows \<open>p1 = p2\<close>
  using assms before_position_prefix unique_leaf_position by blast

lemma previous_position_injective:
  assumes \<open>p1 \<in> poss t\<close>
      and \<open>p2 \<in> poss t\<close>
      and \<open>next_position t p1 = next_position t p2\<close>
    shows \<open>p1 = p2\<close>
proof (cases \<open>arity (t |_ p1)\<close>)
  case 0
  then have h: \<open>next_position t p2 = after_position t p1\<close> using assms(3) by auto
  then show ?thesis
  proof (cases \<open>arity (t |_ p2)\<close>)
    case 0
    then have \<open>after_position t p1 = after_position t p2\<close> using h by auto
    then show ?thesis using before_position_unique_leaf
      by (metis 0 after_position_last assms last_snoc next_position.simps old.nat.distinct(1))
  next
    case (Suc _)
    then have \<open>after_position t p1 = Some (p2 @ [0])\<close> using h by auto
    then show ?thesis using after_position_last by force
  qed
next
  case (Suc _)
  then have h: \<open>next_position t p2 = Some (p1 @ [0])\<close> using assms(3) by auto
  show ?thesis
  proof (cases \<open>arity (t |_ p2)\<close>)
    case 0
    then have \<open>after_position t p2 = Some (p1 @ [0])\<close>
      using h by force
    then show ?thesis using after_position_last by force
  next
    case (Suc _)
    then show ?thesis using h by auto
  qed
qed

lemma after_position_non_empty [simp]: \<open>after_position t u \<noteq> Some []\<close>
  proof (induction t u rule: after_position.induct)
  case (1 t)
  then show ?case by simp
next
  case (2 t v va)
  then show ?case by (simp add: Let_def del: last.simps butlast.simps split: if_splits) 
qed
 
lemma next_position_non_empty [simp]: \<open>next_position t u \<noteq> Some []\<close>
  by auto

fun preorder_positions :: \<open>('f, 'v) term \<Rightarrow> pos list\<close> where
  \<open>preorder_positions (Var x) = [[]]\<close>
| \<open>preorder_positions (Fun f f_args) = [] # concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args])\<close>

lemma preorder_positions_poss: \<open>set (preorder_positions t) = poss t\<close>
  by (induction t; auto)

lemma preorder_positions_distinct: \<open>distinct (preorder_positions t)\<close>
proof (induction t)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  have \<open>distinct (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args])\<close>
    using distinct_map [of \<open>(\<lambda>i. map ((#) i) (preorder_positions (f_args ! i)))\<close> \<open>[0..<length f_args]\<close>]
    by (smt (verit, ccfv_SIG) distinct_upt length_greater_0_conv linorder_inj_onI' list.distinct(1) list.inject map_nth_conv nat_less_le preorder_positions.elims)
  moreover have \<open>(\<And>ys. ys \<in> set (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]) \<Longrightarrow> distinct ys)\<close>
    using Fun distinct_conv_nth by force
  ultimately have \<open>distinct (concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]))\<close>
    using distinct_concat [of \<open>map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]\<close>] by force
  then show ?case by auto
qed

lemma preorder_positions_distinct_nth: \<open>i < length (preorder_positions t) \<Longrightarrow> j < length (preorder_positions t) \<Longrightarrow> preorder_positions t ! i = preorder_positions t ! j \<Longrightarrow> i = j\<close>
  using preorder_positions_distinct distinct_conv_nth by auto

lemma preorder_string_preorder_positions:
  \<open>preorder_string t = map (\<lambda>p. root_symbol (t |_ p)) (preorder_positions t)\<close>
proof (induction t)
  case (Var x)
  then show ?case by simp
next
  case (Fun f f_args)
  have \<open>concat (map preorder_string f_args) = concat (map (\<lambda>i. preorder_string (f_args ! i)) [0..<length f_args])\<close>
    by (simp add: map_upt_len_conv)
  also have \<open>... = concat (map (\<lambda>i. map (\<lambda>p. root_symbol (f_args ! i |_ p)) (preorder_positions (f_args ! i))) [0..<length f_args])\<close>
    using Fun.IH by (smt (verit, best) length_map map_equality_iff map_nth nth_map nth_mem)
  also have \<open>... = concat (map (map (\<lambda>p. root_symbol (Fun f f_args |_ p))) (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]))\<close>
    by (smt (verit, ccfv_SIG) length_map map_equality_iff nth_map subt_at.simps(2))
  also have \<open>... = map (\<lambda>p. root_symbol (Fun f f_args |_ p)) (concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]))\<close>
    using List.map_concat by metis
  finally show ?case by auto
qed

lemma hd_preorder_positions: \<open>\<exists>l. preorder_positions t = [] # l\<close>
  by (meson preorder_positions.elims)

lemma split_enumeration:
  assumes \<open>i \<le> j\<close> and \<open>[i..<j] = l1 @ l2\<close>
  shows \<open>\<exists>k. i \<le> k \<and> k \<le> j \<and> l1 = [i..<k] \<and> l2 = [k..< j]\<close>
  using assms
proof (induction l1 arbitrary: l2 i)
  case Nil
  then show ?case by force
next
  case (Cons _ _)
  then show ?case
    by (smt (z3) append_Cons le_trans lessI order.strict_iff_not upt_Suc upt_conv_Cons upt_eq_Cons_conv)
qed

lemma last_concat: \<open>xs \<noteq> [] \<Longrightarrow> last xs \<noteq> [] \<Longrightarrow> last (concat xs) = last (last xs)\<close>
  by (metis append.right_neutral concat.simps(1,2) concat_append last_appendR snoc_eq_iff_butlast)

lemma last_preorder_position: \<open>f_args \<noteq> [] \<Longrightarrow> last (preorder_positions (Fun f f_args)) = (length f_args - 1) # last (preorder_positions (last f_args))\<close>
proof -
  assume h0: \<open>f_args \<noteq> []\<close>
  have \<open>\<And> x. x \<in> set (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]) \<Longrightarrow> x \<noteq> []\<close>
    by (metis (no_types, lifting) ex_map_conv hd_preorder_positions list.simps(3) map_is_Nil_conv)
  then have h1: \<open>concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]) \<noteq> []\<close>
    using h0 by auto
  then have \<open>last (preorder_positions (Fun f f_args)) = last (concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]))\<close> by auto
  also have \<open>... = last (last (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]))\<close>
    by (metis (no_types, lifting) Nil_is_map_conv h1 concat.simps(1) hd_preorder_positions last_concat last_map
        list.simps(3))
  ultimately show ?thesis
    by (metis (no_types, lifting) h0 diff_zero last_conv_nth last_map last_upt length_greater_0_conv length_upt list.distinct(1) preorder_positions.elims)
qed

lemma arity_last_preorder_position [simp]: \<open>arity (t |_ last (preorder_positions t)) = 0\<close>
proof (induction t)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  then show ?case
  proof (cases f_args rule: rev_exhaust)
    case Nil
    then show ?thesis by auto
  next
    case (snoc f_args' a)
    then have \<open>arity (a |_ last (preorder_positions a)) = 0\<close>
      by (simp add: Fun)
    moreover have \<open>last (preorder_positions (Fun f f_args)) = (length f_args - 1) # last (preorder_positions a)\<close>
      by (metis last_preorder_position snoc snoc_eq_iff_butlast)
    ultimately show ?thesis
      by (simp add: snoc)
  qed
qed

lemma trans_subt: \<open>i < arity t \<Longrightarrow> t |_ (i # p) = t |_ [i] |_ p\<close>
  by (metis arity.simps(1) not_less0 root.cases subt_at.simps(1,2))

lemma args_subt_at: \<open>0 < arity t \<Longrightarrow> args t ! i = subt_at t [i]\<close>
  by (metis arity.simps(1) less_not_refl subt_at.simps(1,2) term.exhaust_sel)

lemma next_position_arg_next:
  assumes \<open>i # p2 \<in> poss t\<close>
      and \<open>next_position (t |_ [i]) p2 = Some p3\<close>
    shows \<open>next_position t (i # p2) = Some (i # p3)\<close>
proof (cases \<open>arity (t |_ [i] |_ p2)\<close>)
  case 0
  then have h: \<open>Some p3 = after_position (t |_ [i]) p2\<close> using assms(2) by auto
  have \<open>next_position t (i # p2) = after_position t (i # p2)\<close> using assms(1) 0 by auto
  also have \<open>... = Some (i # p3)\<close> using h
  proof (induction p2 rule: rev_induct)
    case Nil
    then show ?case by auto
  next
    case (snoc j p4)
    then show ?case
    proof (cases \<open>Suc j < arity (t |_ [i] |_ p4)\<close>)
      case True
      then show ?thesis
        by (smt (verit, best) after_position.elims append_Cons args_poss arity.simps(2) assms(1) butlast.simps(2) butlast_snoc last_snoc list.discI option.inject snoc.prems trans_subt)
    next
      case False
      then show ?thesis
        by (smt (verit, best) Nil_is_append_conv after_position.elims after_position.simps(2) args_poss arity.simps(2) assms(1) butlast.simps(2) butlast_snoc last.simps last_snoc snoc.IH snoc.prems
            trans_subt)
    qed
  qed
  finally show ?thesis by auto
next
  case (Suc _)
  then show ?thesis using assms by auto
qed

lemma after_position_append:
  assumes \<open>after_position t p1 = Some p\<close>
      and \<open>\<And> ps1 j ps2. p2 = ps1 @ j # ps2 \<Longrightarrow> Suc j = arity (t |_ (p1 @ ps1))\<close>
    shows \<open>after_position t (p1 @ p2) = Some p\<close>
  using assms
proof (induction p2 rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc j ps)
  then have \<open>Suc j = arity (t |_ (p1 @ ps))\<close> by blast
  then have \<open>after_position t (p1 @ ps @ [j]) = after_position t (p1 @ ps)\<close>
    by (smt (verit, ccfv_SIG) after_position.elims append_assoc less_not_refl snoc_eq_iff_butlast)
  then show ?case
    by (metis append.assoc append_Cons snoc.IH snoc.prems(1,2))
qed

lemma last_preorder_position_arity: \<open>\<And>ps1 j ps2. last (preorder_positions t) = ps1 @ j # ps2 \<Longrightarrow> Suc j = arity (t |_ ps1)\<close>
proof (induction t)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  then show ?case
  proof (cases ps1)
    case Nil
    then show ?thesis
      by (metis (lifting) Fun.prems One_nat_def Suc_pred add_less_same_cancel1 append.left_neutral arity.simps(2) last_in_set last_preorder_position list.discI list.sel(1) list.size(3) not_add_less1
          not_gr0 poss_Cons_poss preorder_positions.elims preorder_positions_poss subt_at.simps(1) term.sel(4))
  next
    case (Cons a ps1')
    then have \<open>ps1' @ j # ps2 = last (preorder_positions (last f_args))\<close>
      by (metis (lifting) Fun.prems append_Cons last_in_set last_preorder_position list.distinct(1) list.inject preorder_positions.elims preorder_positions_poss subt_at_nepos_imp_supt
          supt_const)
    then show ?thesis
      by (metis (no_types, lifting) Fun.IH Fun.prems append_Cons last_conv_nth last_in_set last_preorder_position list.distinct(1) list.inject local.Cons preorder_positions.simps(2)
          preorder_positions_poss subt_at.simps(2) subt_at_nepos_imp_supt supt_const)
  qed
qed

lemma after_position_arg_after: \<open>Suc i < arity t \<Longrightarrow>
  after_position t (i # last (preorder_positions (t |_ [i]))) = Some ([Suc i])\<close>
proof -
  assume h0: \<open>Suc i < arity t\<close>
  have h1: \<open>arity (t |_ [i] |_ last (preorder_positions (t |_ [i]))) = 0\<close> by auto
  have h2: \<open>after_position t [i] = Some ([Suc i])\<close> using h0 by fastforce
  have h3: \<open>\<And> ps1 j ps2. last (preorder_positions (t |_ [i])) = ps1 @ j # ps2 \<Longrightarrow> Suc j = arity (t |_ (i # ps1))\<close>
    by (metis last_preorder_position_arity Suc_lessD h0 trans_subt)
  then show ?thesis
    by (metis after_position_append append.left_neutral append_Cons h2 h3)
qed

lemma next_position_arg_after: \<open>Suc i < arity t \<Longrightarrow>
  next_position t (i # last (preorder_positions (t |_ [i]))) = Some ([Suc i])\<close>
proof -
  assume h0: \<open>Suc i < arity t\<close>
  have h1: \<open>arity (t |_ [i] |_ last (preorder_positions (t |_ [i]))) = 0\<close> by auto
  then have \<open>after_position t (i # last (preorder_positions (t |_ [i]))) = Some ([Suc i])\<close>
    using h0 after_position_arg_after by blast
  then show ?thesis
    by (metis h0 h1 Suc_lessD next_position.simps trans_subt)
qed

lemma preorder_positions_ordered_by_next:
  assumes \<open>preorder_positions t = l1 @ p1 # p2 # l2\<close>
    shows \<open>next_position t p1 = Some p2\<close>
  using assms
proof (induction t arbitrary: l1 p1 p2 l2)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  show ?case
  proof (cases f_args)
    case Nil
    then show ?thesis using Fun.prems by auto
  next
    case (Cons a f_args')
    show ?thesis
    proof (cases l1)
      case Nil
      then have \<open>p2 # l2 = map ((#) 0) (preorder_positions a) @ concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [1..<length f_args])\<close>
        using upt_rec Fun.prems by (simp add: local.Cons)
      then have \<open>p2 = [0]\<close> using hd_preorder_positions [of a] by force
      moreover have \<open>p1 = []\<close>
        using Fun.prems local.Nil by auto
      ultimately show ?thesis
        by (simp add: local.Cons)
    next
      case (Cons _ l1')
      then have \<open>l1' @ p1 # p2 # l2 = concat (map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args])\<close>
        using Fun.prems by auto
      then obtain xss1 xs xs' xss2 where h0: \<open>map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args] = xss1 @ (xs @ xs') # xss2\<close>
                                     and h1: \<open>l1' @ [p1] = concat xss1 @ xs\<close>
                                     and h2: \<open>p2 # l2 = xs' @ concat xss2\<close>
        using List.concat_eq_appendD [of \<open>map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) [0..<length f_args]\<close> \<open>l1' @ [p1]\<close> \<open>[p2] @ l2\<close>] by fastforce
      then consider (a) \<open>xs = [] \<and> xs' = []\<close>
        | (b) \<open>xs = [] \<and> xs' \<noteq> []\<close>
        | (c) \<open>xs \<noteq> [] \<and> xs' = []\<close>
        | (d) \<open>xs \<noteq> [] \<and> xs' \<noteq> []\<close> by blast
      then show ?thesis
      proof (cases)
        case a
        then show ?thesis
          by (metis (no_types, lifting) Nil_is_map_conv append.right_neutral ex_map_conv h0 hd_preorder_positions in_set_conv_decomp list.distinct(1))
      next
        case b
        then obtain us vs where h3: \<open>[0..<length f_args] = us @ vs\<close>
                            and h4: \<open>xss1 = map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) us\<close>
                            and h5: \<open>xs' # xss2 = map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) vs\<close>
          using h0 List.map_eq_append_conv [of _ \<open>[0..<length f_args]\<close> xss1 \<open>xs' # xss2\<close>] by force
        then obtain j where h6: \<open>0 < j \<and> j < length f_args\<close>
                        and h7: \<open>us = [0..<j]\<close>
                        and h8: \<open>vs = [j..<length f_args]\<close>
          by (metis (lifting) Nil_is_append_conv b concat.simps(1) h1 list.distinct(1) list.simps(8) split_enumeration upt_rec zero_le)
        have \<open>p1 = (j - 1) # last (preorder_positions (f_args ! (j - 1)))\<close>
          by (metis (no_types, lifting) Nil_is_map_conv append.right_neutral b h1 h4 h6 h7 hd_preorder_positions last_concat last_map last_upt list.distinct(1) snoc_eq_iff_butlast upt_rec)
        moreover have \<open>p2 = [j]\<close>
          by (metis (no_types, lifting) b h2 h5 h6 h8 hd_append2 hd_preorder_positions list.distinct(1) list.map_sel(1) list.sel(1) upt_conv_Cons)
        ultimately show ?thesis
          by (metis Suc_diff_1 arity.simps(2) h6 next_position_arg_after subt_at.simps(1,2))
      next
        case c
        then obtain us vs where h3: \<open>[0..<length f_args] = us @ vs\<close>
                            and h4: \<open>xss1 @ [xs] = map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) us\<close>
                            and h5: \<open>xss2 = map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) vs\<close>
          using h0 List.map_eq_append_conv [of _ \<open>[0..<length f_args]\<close> \<open>xss1 @ [xs]\<close> xss2] by force
        then obtain j where h6: \<open>0 < j \<and> j < length f_args\<close>
                        and h7: \<open>us = [0..<j]\<close>
                        and h8: \<open>vs = [j..<length f_args]\<close>
          by (metis (no_types, lifting) Nil_is_append_conv c concat.simps(1) h2 length_0_conv length_map list.distinct(1) split_enumeration upt_rec zero_le)
        have \<open>p1 = (j - 1) # last (preorder_positions (f_args ! (j - 1)))\<close>
          by (metis (no_types, lifting) Suc_le_D Suc_pred' c h1 h4 h6 h7 hd_preorder_positions last_ConsL last_appendR last_map last_upt list.distinct(1) old.nat.distinct(1) upt_eq_Nil_conv)
        moreover have \<open>p2 = [j]\<close>
          by (metis (no_types, lifting) Nil_is_map_conv append_Nil c h2 h5 h6 h8 hd_concat hd_preorder_positions hd_upt length_upt less_not_refl list.distinct(1) list.map_sel(1) list.sel(1) list.size(3)
              zero_less_diff)
        ultimately show ?thesis
          by (metis Suc_diff_1 arity.simps(2) h6 next_position_arg_after subt_at.simps(1,2))
      next
        case d
        obtain us vs where h3: \<open>[0..<length f_args] = us @ vs\<close>
                       and h4: \<open>xss1 = map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) us\<close>
                       and h5: \<open>(xs @ xs') # xss2 = map (\<lambda>i. map ((#) i) (preorder_positions (f_args ! i))) vs\<close>
          using List.map_eq_append_conv [of \<open>(\<lambda>i. map ((#) i) (preorder_positions (f_args ! i)))\<close> \<open>[0..<length f_args]\<close> xss1 \<open>(xs @ xs') # xss2\<close>] using h0 by fastforce
        then obtain j where h6: \<open>j < length f_args\<close>
                        and h7: \<open>us = [0..<j]\<close>
                        and h8: \<open>vs = [j..<length f_args]\<close>
          by (metis (no_types, lifting) list.distinct(1) list.simps(8) split_enumeration upt_rec zero_order(1))
        then have h9: \<open>map ((#) j) (preorder_positions (f_args ! j)) = xs @ xs'\<close>
          using h5 upt_rec by auto
        then obtain us2 vs2 where h9: \<open>preorder_positions (f_args ! j) = us2 @ vs2\<close>
                              and h10: \<open>xs = map ((#) j) us2\<close>
                              and h11: \<open>xs' = map ((#) j) vs2\<close> using List.map_eq_append_conv by meson
        then obtain l3 p3 p4 l4 where h12: \<open>us2 = l3 @ [p3]\<close>
                                  and h13: \<open>vs2 = p4 # l4\<close>
          by (metis d Nil_is_map_conv concat_lists.cases rev_exhaust)
        then have \<open>next_position (f_args ! j) p3 = Some p4\<close>
          using Fun.IH h9 h6 by auto
        moreover have \<open>p1 = j # p3\<close> using h1 h10 h12 by auto
        moreover have \<open>p2 = j # p4\<close> using h11 h13 h2 by auto
        ultimately show ?thesis
          by (metis next_position_arg_next subt_at.simps(1,2) Fun.prems preorder_positions_poss in_set_conv_decomp)
      qed
    qed
  qed
qed

lemma after_position_none_superterm:
  assumes \<open>after_position t ps = None\<close>
    shows \<open>after_position (Fun f (f_args @ [t])) (length f_args # ps) = None\<close>
  using assms
proof (induction ps rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc i ps1)
  then have \<open>\<not> Suc i < arity (t |_ ps1) \<and> after_position t ps1 = None\<close>
    by (smt (verit, best) after_position.simps(2) after_position.elims option.distinct(1) snoc_eq_iff_butlast)
  then show ?case using snoc.IH by fastforce
qed

lemma after_position_none_subterm:
  assumes \<open>after_position t (i # ps) = None\<close>
      and \<open>(i # ps) \<in> poss t\<close>
    shows \<open>after_position (t |_ [i]) ps = None\<close>
  using assms
proof (induction ps rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc j ps1)
  then have \<open>after_position t (i # ps1) = None\<close>
    by (metis after_position_none_butlast append_Cons)
  moreover have \<open>i # ps1 \<in> poss t\<close> using snoc.prems(2) by simp
  ultimately have h0: \<open>after_position (t |_ [i]) ps1 = None\<close> using snoc.IH by blast
  have \<open>\<not> Suc j < arity (t |_ (i # ps1))\<close> using after_position.simps(2) snoc.prems(1) option.distinct by auto
  then have h1: \<open>\<not> Suc j < arity ((t |_ [i]) |_ ps1)\<close>
    using snoc.prems(2) by (simp add: subt_at_Cons_comp)
  show ?case
    using h0 h1 after_position.simps(2) [of \<open>t |_ [i]\<close> \<open>hd (ps1 @ [j])\<close> \<open>tl (ps1 @ [j])\<close>] by auto
qed

lemma preorder_positions_last:
  assumes \<open>preorder_positions t = l1 @ [p1]\<close>
  shows \<open>next_position t p1 = None\<close>
  using assms
proof (induction p1 arbitrary: t l1)
  case Nil
  then show ?case
    by (metis local.Nil next_position.simps after_position.simps(1) arity_last_preorder_position snoc_eq_iff_butlast)
next
  case (Cons i ps)
  then obtain f f_args where h0: \<open>t = Fun f f_args\<close>
    by (metis last_ConsL list.distinct(1) preorder_positions.cases preorder_positions.simps(1) snoc_eq_iff_butlast)
  then have \<open>f_args \<noteq> []\<close> using Cons.prems
    by auto
  then obtain f_args' t1 where h1: \<open>f_args = f_args' @ [t1]\<close> by (metis rev_exhaust)
  then obtain l2 where \<open>preorder_positions t1 = l2 @ [ps]\<close> using h0 preorder_positions.simps(2) [of f \<open>f_args' @ [t1]\<close>]
    by (metis Cons.prems hd_preorder_positions last_preorder_position length_butlast list.distinct(1) list.inject snoc_eq_iff_butlast)
  then have \<open>next_position t1 ps = None\<close> using Cons.IH by auto
  then have h2: \<open>arity (t1 |_ ps) = 0 \<and> after_position t1 ps = None\<close> 
    by (metis next_position.simps option.distinct(1))
  have h3: \<open>i = length f_args'\<close>
    by (metis Cons.prems append_Cons_nth_middle h0 h1 last_preorder_position length_butlast snoc_eq_iff_butlast)
  then have \<open>t1 = f_args ! i\<close> using h1 by force
  then have \<open>arity (t |_ (i # ps)) = 0\<close> using subt_at.simps(2) h0 h2 by auto
  moreover have \<open>after_position t (i # ps) = None\<close> using h0 h1 h2 h3 after_position_none_superterm [of t1 ps f f_args'] by fast
  ultimately show ?case by auto
qed

lemma preorder_positions_last2:
  assumes \<open>next_position t p1 = None\<close>
      and \<open>p1 \<in> poss t\<close>
    shows \<open>last (preorder_positions t) = p1\<close>
  using assms
proof (induction p1 arbitrary: t)
  case Nil
  then show ?case
  proof (cases t)
    case (Var x)
    then show ?thesis by auto
  next
    case (Fun f f_args)
    then show ?thesis
      by (metis (lifting) Nil.prems(1,2) append_butlast_last_id last_in_set list.distinct(1) preorder_positions.simps(2) preorder_positions_last preorder_positions_poss
          previous_position_injective)
  qed
next
  case (Cons i ps)
  then have h0: \<open>arity (t |_ (i # ps)) = 0 \<and> after_position t (i # ps) = None\<close>
    by (metis next_position.simps option.distinct(1))
  then have \<open>after_position (t |_ [i]) ps = None\<close>
    using after_position_none_subterm Cons.prems(2) by blast
  then have \<open>next_position (t |_ [i]) ps = None\<close>
    by (metis Cons.prems(2) h0 next_position.elims subt_at_Cons_comp)
  then have \<open>last (preorder_positions (t |_ [i])) = ps\<close> using Cons.IH [of \<open>t |_ [i]\<close>]
    by (metis Cons.prems(2) h0 after_position.simps(1) args_subt_at before_position_unique_leaf
        bot_nat_0.not_eq_extremum empty_pos_in_poss list.distinct(1) poss_Cons_poss subt_at.simps(1))
  then show ?case
    by (metis Cons.prems(1,2) hd_preorder_positions last_in_set list.distinct(1) preorder_positions_last preorder_positions_poss previous_position_injective
        snoc_eq_iff_butlast)
qed

lemma poss_induct [case_names empty next_pos in_poss]:
  assumes \<open>P t []\<close>
      and \<open>\<And>p1 p2. p1 \<in> poss t \<Longrightarrow> P t p1 \<Longrightarrow> next_position t p1 = Some p2 \<Longrightarrow> P t p2\<close>
      and \<open>p \<in> poss t\<close>
    shows \<open>P t p\<close>
proof -
  have \<open>p \<in> poss t \<Longrightarrow> P t p\<close>
  proof (induction p rule: wf_induct [of \<open>lexord {(i, j) | i j. i < j} \<inter> {(p1, p2) | p1 p2. p1 \<in> poss t \<and> p2 \<in> poss t}\<close>])
    case 1
    show \<open>wf (lexord {(i, j) | i j. i < j} \<inter> {(p1, p2) |p1 p2. p1 \<in> poss t \<and> p2 \<in> poss t})\<close>
    proof (intro wf_finite_segments)
      show \<open>irrefl (lexord {(i, j) | i j. i < j} \<inter> {(p1, p2) |p1 p2. p1 \<in> poss t \<and> p2 \<in> poss t})\<close>
        by (simp add: irreflI lexord_irreflexive)
    next
      show \<open>trans (lexord {(i, j) | i j. i < j} \<inter> {(p1, p2) |p1 p2. p1 \<in> poss t \<and> p2 \<in> poss t})\<close>
        unfolding trans_def 
        by (smt (verit) Int_Collect less_than_iff lexord_partial_trans mem_Collect_eq prod.inject transE trans_less_than)
    next
      show \<open>\<And>x. finite {y. (y, x) \<in> lexord {(i, j) | i j. i < j} \<inter> {(p1, p2) |p1 p2. p1 \<in> poss t \<and> p2 \<in> poss t}}\<close> by auto
    qed
  next
    case (2 p)
    show ?case
    proof (cases p rule: rev_exhaust)
      case Nil
      then show ?thesis using 2 assms(1) by force
    next
      case (snoc ps i)
      then show ?thesis
      proof (cases i)
        case 0
        then have \<open>next_position t ps = Some p\<close>
          using 2 arity.elims snoc by force
        moreover have \<open>P t ps\<close> using 2 snoc
          by (simp add: lexord_append_rightI)
        ultimately show ?thesis using assms(2) [of ps p] 2 snoc by auto
      next
        case (Suc j)
        let ?ps2 = \<open>last (preorder_positions (t |_ (ps @ [j])))\<close>
        have h0: \<open>i < arity (t |_ ps) \<and> j < arity (t |_ ps) \<and> ps @ [j] \<in> poss t\<close> using 2 snoc Suc
          by (cases \<open>t |_ ps\<close>; auto)
        then have \<open>after_position t (ps @ j # last (preorder_positions (t |_ (ps @ [j])))) = Some (ps @ [Suc j])\<close>
          by (metis Suc after_position_arg_after after_position_subterm poss_append_poss subt_at_append)
        moreover have h1: \<open>ps @ j # ?ps2 \<in> poss t\<close> using h0 2 poss_append_poss [of \<open>ps @ [j]\<close> \<open>last (preorder_positions (t |_ (ps @ [j])))\<close> t]
          by (metis append.assoc append_Cons hd_preorder_positions last_in_set list.distinct(1) preorder_positions_poss self_append_conv2)
        moreover have \<open>arity (t |_ (ps @ j # ?ps2)) = 0\<close>
          by (metis h0 arity_last_preorder_position [of \<open>t |_ (ps @ [j])\<close>] poss_append_poss subt_at_append trans_subt)
        ultimately have \<open>next_position t (ps @ j # ?ps2) = Some p\<close> using snoc Suc by auto
        moreover have \<open>P t (ps @ j # ?ps2)\<close> using 2 h1 Suc snoc
          by (simp add: lexord_append_left_rightI)
        ultimately show ?thesis using assms(2) [of \<open>ps @ j # ?ps2\<close> p] h1 by fast
      qed
    qed
  qed
  then show ?thesis using assms(3) by auto
qed

lemma eposs_induct [case_names empty next_pos in_eposs]:
  assumes \<open>P t (Some [])\<close>
      and \<open>\<And>p. p \<in> poss t \<Longrightarrow> P t (Some p) \<Longrightarrow> P t (next_position t p)\<close>
      and \<open>ep \<in> eposs t\<close>
    shows \<open>P t ep\<close>
proof -
  have h0: \<open>\<forall>p \<in> poss t. P t (Some p)\<close>
    using poss_induct [of \<open>\<lambda>t p. P t (Some p)\<close> t] assms by metis
  show ?thesis
  proof (cases ep)
    case None
    have \<open>P t (Some (last (preorder_positions t)))\<close>
      by (metis h0 list.distinct(1) preorder_positions_poss hd_preorder_positions last_in_set)
    moreover have \<open>next_position t (last (preorder_positions t)) = None\<close>
      by (metis hd_preorder_positions preorder_positions_last list.distinct(1) snoc_eq_iff_butlast)
    moreover have \<open>last (preorder_positions t) \<in> poss t\<close>
      by (metis last_in_set preorder_positions_poss hd_preorder_positions list.simps(3))
    ultimately show ?thesis using assms(2) None by force
  next
    case (Some p)
    then show ?thesis using h0 assms(3) by auto
  qed
qed

fun linear_generalization_preorder_strings :: \<open>('f, 'v) term \<Rightarrow> 'f symbol list set\<close>
  where
  \<open>linear_generalization_preorder_strings (Var x) = { [Star] }\<close>
| \<open>linear_generalization_preorder_strings (Fun f f_args) = {[Star]} \<union>
(#) (F f (length f_args)) ` concat ` listset (map linear_generalization_preorder_strings f_args)\<close>

lemma linear_generalization_preorder_strings_alt_def:
  \<open>linear_generalization_preorder_strings t = { [Star] } \<union> 
   (#) (root_symbol t) ` concat ` listset (map linear_generalization_preorder_strings (args t))\<close>
  by (induction t ; auto)

lemma linear_generalization_preorder_strings_non_empty: \<open>[] \<notin> linear_generalization_preorder_strings t\<close>
  by (simp add: image_iff linear_generalization_preorder_strings_alt_def)

lemma linear_generalization_preorder_strings_exists_term:
  \<open>s \<in> linear_generalization_preorder_strings t \<Longrightarrow> \<exists>t2. preorder_string t2 = s\<close>
proof (induction t arbitrary: s)
  case (Var x)
  then have \<open>s = [Star]\<close> by auto
  then show ?case
    by (meson preorder_string.simps(1))
next
  case (Fun f f_args)
  then consider \<open>s = [Star]\<close>
              | \<open>s \<in> (#) (F f (length f_args)) ` concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
    by fastforce
  then show ?case
  proof cases
    case 1
    then show ?thesis
      by (meson preorder_string.simps(1))
  next
    case 2
    then obtain l where h1: \<open>s = (F f (length f_args)) # concat l\<close>
                    and h2: \<open>l \<in> listset (map linear_generalization_preorder_strings f_args)\<close> by blast
    then have h3: \<open>length l = length f_args \<and> (\<forall>i < length f_args. (l ! i) \<in> linear_generalization_preorder_strings (f_args ! i))\<close>
      by (simp add: listset)
    then have h4: \<open>\<forall>i < length l. \<exists>t2 :: ('a, 'c) term. preorder_string t2 = l ! i\<close>
      using Fun.IH nth_mem by metis
    then have \<open>\<exists>l_args :: ('a, 'c) term list. length l = length l_args \<and> (\<forall>i < length l. preorder_string (l_args ! i) = l ! i)\<close>
    proof (induction l)
      case Nil
      then show ?case by auto
    next
      case (Cons s ss)
      obtain t :: \<open>('a, 'c) term\<close> where \<open>preorder_string t = s\<close> using Cons.prems by fastforce
      moreover obtain ts :: \<open>('a, 'c) term list\<close> where \<open>length ss = length ts \<and> (\<forall>i<length ss. preorder_string (ts ! i) = ss ! i)\<close>
        by (metis Cons.IH Cons.prems Suc_less_eq length_Cons nth_Cons_Suc)
      ultimately have \<open>length (s # ss) = length (t # ts) \<and> (\<forall>i<length (s # ss). preorder_string ((t # ts) ! i) = (s # ss) ! i)\<close>
        using less_Suc_eq_0_disj by force
      then show ?case by blast
    qed
    then obtain l_args :: \<open>('a, 'c) term list\<close> where \<open>l = map preorder_string l_args\<close> and \<open>length f_args = length l_args\<close>
      by (metis h3 map_nth_eq_conv)
    then have \<open>preorder_string (Fun f l_args) = s\<close> using h1 by auto
    then show ?thesis by blast
  qed
qed

lemma concat_linear_generalization_preorder_strings_decompose:
  assumes \<open>l \<in> concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
  shows \<open>\<exists>ts :: ('a, 'b) term list. length ts = length f_args
                                  \<and> l = concat (map preorder_string ts)
                                  \<and> (\<forall>i < length f_args. preorder_string (ts ! i) \<in> linear_generalization_preorder_strings (f_args ! i))\<close>
  using assms
proof (induction f_args arbitrary: l)
  case Nil
  then show ?case by auto
next
  case (Cons t f_args')
  then obtain s1 s2 where h0: \<open>l = s1 @ s2\<close>
                      and h1: \<open>s1 \<in> linear_generalization_preorder_strings t\<close>
                      and h2: \<open>s2 \<in> concat ` listset (map linear_generalization_preorder_strings f_args')\<close>
    using set_Cons_def [of \<open>linear_generalization_preorder_strings t\<close> \<open>listset (map linear_generalization_preorder_strings f_args')\<close>]
    by auto
  obtain ts :: \<open>('a, 'b) term list\<close> where h3: \<open>s2 = concat (map preorder_string ts)\<close>
                                      and h4: \<open>\<forall>i<length f_args'. preorder_string (ts ! i) \<in> linear_generalization_preorder_strings (f_args' ! i)\<close>
                                      and h5: \<open>length ts = length f_args'\<close>
    using Cons.IH [of s2] h2 by blast
  obtain t0 :: \<open>('a, 'b) term\<close> where h6: \<open>preorder_string t0 = s1\<close>
    using h1 linear_generalization_preorder_strings_exists_term by blast
  have \<open>\<forall>i<length (t # f_args'). preorder_string ((t0 # ts) ! i) \<in> linear_generalization_preorder_strings ((t # f_args') ! i)\<close>
    by (simp add: h1 h4 h6 nth_Cons')
  moreover have \<open>l = concat (map preorder_string (t0 # ts))\<close> using h0 h3 h6 by auto
  ultimately show ?case
    by (metis length_Cons h5)
qed

lemma linear_generalization_preorder_strings_complete: \<open>linear_instance t2 t1 \<Longrightarrow> preorder_string t1 \<in> linear_generalization_preorder_strings t2\<close>
proof (induction t1 arbitrary: t2)
  case (Var x)
  show ?case
    by (cases t2 ; auto)
next
  case f1: (Fun f f_args)
  show ?case
  proof (cases t2)
    case (Var y)
    then show ?thesis using f1
      using linear_instance.cases by blast
  next
    case f2: (Fun g g_args)
    then have h1: \<open>g = f\<close>
          and h2: \<open>length g_args = length f_args\<close>
          and \<open>\<forall>i<length f_args. linear_instance (g_args ! i) (f_args ! i)\<close>
      using linear_instance.cases [of \<open>Fun g g_args\<close> \<open>Fun f f_args\<close>] f1 f2 by auto
    then have \<open>\<forall>i<length f_args. preorder_string (f_args ! i) \<in> linear_generalization_preorder_strings (g_args ! i)\<close>
      using f1.IH by simp
    then have \<open>concat (map preorder_string f_args) \<in> concat ` listset (map linear_generalization_preorder_strings g_args)\<close>
      using h2
    proof (induction g_args arbitrary: f_args)
      case Nil
      then show ?case using h2 by auto
    next
      case (Cons t ts)
      then obtain u us where h3: \<open>f_args = Cons u us \<and> length ts = length us\<close>
        by (metis length_Suc_conv)
      then have \<open>\<forall>i<length us. preorder_string (us ! i) \<in> linear_generalization_preorder_strings (ts ! i)\<close>
        using Cons.prems(1) by auto
      then have \<open>concat (map preorder_string us) \<in> concat ` listset (map linear_generalization_preorder_strings ts)\<close>
        using Cons.IH [of us] h3 by fastforce
      then obtain x where h4: \<open>x \<in> listset (map linear_generalization_preorder_strings ts)\<close>
                      and h5: \<open>concat x = concat (map preorder_string us)\<close>
        by auto
      have \<open>preorder_string u \<in> linear_generalization_preorder_strings t\<close> using Cons h3 by auto
      then have \<open>preorder_string u @ concat (map preorder_string us)
                \<in> concat ` set_Cons (linear_generalization_preorder_strings t) (listset (map linear_generalization_preorder_strings ts))\<close>
        unfolding set_Cons_def using h4 h5 image_iff by fastforce
      then show ?case using h3 by force
    qed
    then show ?thesis
      by (simp add: h1 h2 f2)
  qed
qed

lemma linear_generalization_preorder_strings_congruence: \<open>concat (map preorder_string l1) \<in> concat ` listset (map linear_generalization_preorder_strings l2) \<Longrightarrow> \<forall>i < length l2. preorder_string (l1 ! i) \<in> linear_generalization_preorder_strings (l2 ! i)\<close>
proof (induction l2 arbitrary: l1)
  case Nil
  then show ?case by auto
next
  case (Cons t ts)
  then show ?case
  proof (cases l1)
    case Nil
    then show ?thesis using Cons.prems linear_generalization_preorder_strings_exists_term
      by (smt (verit, del_insts) concat.simps(1) concat_eq_Nil_conv imageE length_greater_0_conv length_map list.distinct(1) listset mem_Collect_eq non_empty_preorder_string nth_map nth_mem)
  next
    case (Cons u us)
    then have \<open>preorder_string u @ concat (map preorder_string us) \<in> concat ` listset (map linear_generalization_preorder_strings (t # ts))\<close> using Cons.prems by auto
    then obtain x xs where h1: \<open>concat (x # xs) = preorder_string u @ concat (map preorder_string us)\<close>
                       and h2: \<open>x \<in> linear_generalization_preorder_strings t\<close>
                       and h3: \<open>xs \<in> listset (map linear_generalization_preorder_strings ts)\<close>
      by (smt (verit, del_insts) set_Cons_def imageE list.simps(9) listset.simps(2) mem_Collect_eq)
    then have \<open>x = preorder_string u\<close> using linear_generalization_preorder_strings_exists_term
      by (smt (verit, ccfv_SIG) append_eq_append_conv2 concat.simps(2) preorder_string_prefix)
    then show ?thesis
      by (smt (verit) h1 h2 h3 Cons.IH One_nat_def Suc_pred append_eq_append_conv concat.simps(2) image_eqI length_Cons less_Suc_eq_0_disj local.Cons not_less_eq nth_Cons')
  qed
qed

lemma linear_generalization_preorder_strings_sound:
 \<open>preorder_string t1 \<in> linear_generalization_preorder_strings t2 \<Longrightarrow> linear_instance t2 t1\<close>
proof (induction t2 arbitrary: t1)
  case (Var x)
  then have \<open>preorder_string t1 = [Star]\<close> by auto
  then obtain y where \<open>t1 = Var y\<close>
    by (metis list.sel(1) preorder_string.elims symbol.distinct(1))
  then show ?case using li_var by auto
next
  case (Fun f f_args)
  then consider \<open>preorder_string t1 = [Star]\<close>
    | \<open>preorder_string t1 \<in> (Cons (F f (length f_args))) ` concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
    by fastforce
  then show ?case
  proof cases
    case 1
    then obtain y where \<open>t1 = Var y\<close>
      by (metis list.sel(1) preorder_string.elims symbol.distinct(1))
    then show ?thesis using li_var by auto
  next
    case 2
    then have h1: \<open>preorder_string t1 = F f (length f_args) # concat (map preorder_string (args t1))
                 \<and> concat (map preorder_string (args t1)) \<in> concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
      by (simp add: image_iff preorder_string_alt_def)
    then have \<open>\<And>i. i < length f_args \<Longrightarrow> preorder_string (args t1 ! i) \<in> linear_generalization_preorder_strings (f_args ! i)\<close>
      using linear_generalization_preorder_strings_congruence by blast
    then have \<open>\<And>i. i < length f_args \<Longrightarrow> linear_instance (f_args ! i) (args t1 ! i)\<close>
      using Fun.IH by auto
    then show ?thesis
      using li_func [of f_args \<open>args t1\<close> f] h1 preorder_string.elims
      by (smt (verit, ccfv_threshold) linear_instance.simps list.inject symbol.inject term.sel(4))
  qed
qed

inductive preorder_string_upto :: \<open>('f, 'v) term \<Rightarrow> epos \<Rightarrow> 'f symbol list \<Rightarrow> bool\<close> where
  \<open>preorder_string_upto t (Some []) []\<close>
| \<open>preorder_string_upto t (Some p) l \<Longrightarrow> preorder_string_upto t (next_position t p) (l @ [root_symbol (t |_ p)])\<close>

lemma preorder_string_upto_eposs:
  assumes \<open>preorder_string_upto t ep l\<close>
    shows \<open>ep \<in> eposs t\<close>
  using assms
proof (induction)
  case (1 t)
  then show ?case by auto
next
  case (2 t p l)
  then show ?case
    using next_position_in_eposs by fastforce
qed

lemma preorder_string_upto_poss: \<open>preorder_string_upto t (Some p) l \<Longrightarrow> p \<in> poss t\<close>
  using preorder_string_upto_eposs by fastforce

lemma poss_exists_preorder_string_upto: \<open>p \<in> poss t \<Longrightarrow> \<exists>s. preorder_string_upto t (Some p) s\<close>
proof -
  assume h: \<open>p \<in> poss t\<close>
  show \<open>\<exists>s. preorder_string_upto t (Some p) s\<close>
  proof (induction p rule: poss_induct)
    case empty
    then show ?case
      using preorder_string_upto.intros(1) by auto
  next
    case (next_pos p1 p2)
    then show ?case using preorder_string_upto.intros(2) by force
  next
    case in_poss
    show \<open>p \<in> poss t\<close> using h by auto
  qed
qed

lemma eposs_exists_preorder_string_upto: \<open>ep \<in> eposs t \<Longrightarrow> \<exists>s. preorder_string_upto t ep s\<close>
proof -
  assume h: \<open>ep \<in> eposs t\<close>
  then consider (a) \<open>ep = None\<close>
              | (b) \<open>\<exists>p. p \<in> poss t \<and> ep = Some p\<close> by auto
  then show \<open>\<exists>s. preorder_string_upto t ep s\<close>
  proof (cases)
    case a
    obtain p where \<open>p \<in> poss t \<and> next_position t p = None\<close>
      by (metis append_butlast_last_id bot_nat_0.extremum_strict empty_pos_in_poss in_set_conv_nth last_in_set list.size(3) preorder_positions_last
          preorder_positions_poss)
  then show ?thesis
    by (metis a poss_exists_preorder_string_upto preorder_string_upto.intros(2))
  next
    case b
    then show ?thesis
      using poss_exists_preorder_string_upto by auto
  qed
qed

lemma preorder_string_upto_func:
  assumes \<open>preorder_string_upto t ep s1\<close>
      and \<open>preorder_string_upto t ep s2\<close>
    shows \<open>s1 = s2\<close>
  using assms
proof (induction s1 arbitrary: s2 ep rule: rev_induct)
  case Nil
  then have \<open>ep = Some []\<close>
    using preorder_string_upto.cases by auto
  then show ?case
    by (metis Nil.prems(2) next_position_non_empty preorder_string_upto.cases)
next
  case (snoc i ps)
  then obtain p where h0: \<open>preorder_string_upto t (Some p) ps\<close>
                  and h1: \<open>next_position t p = ep\<close>
                  and h2: \<open>i = root_symbol (t |_ p)\<close>
    using preorder_string_upto.cases by blast
  then obtain j ps2 where h3: \<open>s2 = ps2 @ [j]\<close>
    by (metis next_position_non_empty preorder_string_upto.cases snoc.prems(2))
  then obtain p2 where h4: \<open>preorder_string_upto t (Some p2) ps2\<close>
                   and h5: \<open>next_position t p2 = ep\<close>
                   and h6: \<open>j = root_symbol (t |_ p2)\<close>
    using preorder_string_upto.cases snoc.prems(2) by blast
  then have \<open>p = p2\<close> using previous_position_injective h0 h1 h5 preorder_string_upto_poss by blast
  then show ?case
    using h0 h2 h3 h4 h6 snoc.IH by blast
qed

lemma preorder_string_upto_Some:
  assumes \<open>preorder_string_upto t ep s\<close>
      and \<open>ep = Some p\<close>
    shows \<open>length s < length (preorder_positions t) \<and> preorder_positions t ! length s = p \<and> (\<forall>j < length s. s ! j = preorder_string t ! j)\<close>
  using assms
proof (induction arbitrary: p)
  case (1 t)
  then show ?case
    by (metis bot_nat_0.extremum_strict hd_preorder_positions length_Cons list.size(3) nth_Cons_0 option.sel zero_less_Suc)
next
  case (2 t p0 s)
  then have h0: \<open>length s < length (preorder_positions t)\<close> by blast
  from 2 have h1: \<open>preorder_positions t ! length s = p0\<close> by blast
  from 2 have h2: \<open>\<forall>j < length s. s ! j = preorder_string t ! j\<close> by blast
  obtain l1 l2 where h3: \<open>preorder_positions t = l1 @ p0 # l2\<close>
                      and h4: \<open>length l1 = length s\<close>
    by (metis h0 h1 diff_zero length_map length_upt list_update_id take_upt_idx upd_conv_take_nth_drop)
  then have h5: \<open>l2 \<noteq> []\<close>
    using 2 preorder_positions_last by fastforce
  then obtain l2' where \<open>preorder_positions t = l1 @ p0 # p # l2'\<close>
    by (smt (verit, ccfv_SIG) 2 h3 option.inject preorder_positions_ordered_by_next remove_prefix.elims)
  then have \<open>preorder_positions t ! Suc (length s) = p\<close> by (simp add: h4 nth_via_drop)
  moreover have \<open>Suc (length s) < length (preorder_positions t)\<close>
    by (simp add: h3 h4 h5)
  moreover have \<open>\<And>j. j < Suc (length s) \<Longrightarrow> (s @ [root_symbol (t |_ p0)]) ! j = preorder_string t ! j\<close>
    by (metis h0 h2 h3 h4 nat_neq_iff not_less_eq nth_append_left nth_append_length nth_map preorder_string_preorder_positions)
  ultimately show ?case by auto
qed

lemma preorder_string_upto_None:
  assumes \<open>preorder_string_upto t None s\<close>
    shows \<open>s = preorder_string t\<close>
proof -
  from assms obtain p s1 where h0: \<open>next_position t p = None\<close>
                           and h1: \<open>preorder_string_upto t (Some p) s1\<close>
                           and h2: \<open>s = s1 @ [root_symbol (t |_ p)]\<close>
    by (metis option.distinct(1) preorder_string_upto.cases)
  then have \<open>preorder_positions t ! length s1 = p \<and> (\<forall>j < length s1. s1 ! j = preorder_string t ! j)\<close>
    by (simp add: preorder_string_preorder_positions preorder_string_upto_Some)
  then have \<open>Suc (length s1) = length (preorder_positions t)\<close> using preorder_positions_last2 preorder_positions_distinct_nth [of _ t]
    by (metis lessI preorder_string_upto_Some diff_Suc_1 h0 h1 hd_preorder_positions last_conv_nth length_Cons list.distinct(1) preorder_string_upto_poss)
  then show ?thesis
    by (smt (verit, best) append_butlast_last_id append_eq_conv_conj bot_nat_0.extremum_strict diff_Suc_1 h1 h2 last_conv_nth le_add_same_cancel2 length_butlast length_map linorder_not_le
        map_nth_eq_conv non_empty_preorder_string nth_take_prefix plus_1_eq_Suc preorder_string_preorder_positions preorder_string_upto_Some)
qed

lemma preorder_string_upto_None2: \<open>preorder_string_upto t None (preorder_string t)\<close>
  using eposs_exists_preorder_string_upto preorder_string_upto_None by auto

lemma preorder_string_upto_next_symbol:
  assumes \<open>preorder_string t = s1 @ s2\<close>
      and \<open>preorder_string_upto t (Some p) s1\<close>
    shows \<open>s2 = root_symbol (t |_ p) # tl s2\<close>
proof -
  obtain s1' s2' where \<open>preorder_positions t = s1' @ s2'\<close>
                   and \<open>s1 = map (\<lambda>p. root_symbol (t |_ p)) s1'\<close>
                   and h: \<open>s2 = map (\<lambda>p. root_symbol (t |_ p)) s2'\<close>
    by (metis (no_types, lifting) ext append_eq_map_conv assms(1) preorder_string_preorder_positions)
  then have \<open>s2' = p # tl s2'\<close>
    by (metis (no_types, lifting) append_Cons_nth_middle append_Nil2 assms(2) length_map list.exhaust_sel nat_less_le
        preorder_string_upto_Some)
  then show ?thesis using h
    by (metis (no_types, lifting) list.simps(9) map_tl)
qed

lemma preorder_string_subterm:
  \<open>p \<in> poss t \<Longrightarrow> (\<exists>s1 s2. preorder_string t = s1 @ preorder_string (t |_ p) @ s2)\<close>
proof (induction p arbitrary: t)
  case Nil
  then show ?case
    by (metis subt_at.simps(1) self_append_conv2 self_append_conv)
next
  case (Cons i ps)
  then obtain f f_args where h0: \<open>t = Fun f f_args \<and> i < length f_args\<close>
    by (meson args_poss)
  then have h1: \<open>ps \<in> poss (f_args ! i)\<close> using Cons by auto
  then obtain s1 s2 where h2: \<open>preorder_string (f_args ! i) = s1 @ preorder_string (f_args ! i |_ ps) @ s2\<close> using Cons.IH by blast
  from h0 obtain f_args1 f_args2 where h3: \<open>f_args = f_args1 @ (f_args ! i) # f_args2\<close>
    using append_take_drop_id id_take_nth_drop by auto
  then have \<open>concat (map preorder_string f_args) = concat (map preorder_string f_args1) @ preorder_string (f_args ! i) @ concat (map preorder_string f_args2)\<close>
    by (metis h3 concat_append map_append concat.simps(2) list.simps(9))
  then have \<open>preorder_string t = (root_symbol t # concat (map preorder_string f_args1) @ s1) @ preorder_string (f_args ! i |_ ps) @ (s2 @ concat (map preorder_string f_args2))\<close>
    using h0 h2 by simp
  then show ?case
    by (metis h0 subt_at.simps(2))
qed

lemma preorder_string_subterm_length:
  \<open>p \<in> poss t \<Longrightarrow> length (preorder_string (t |_ p)) \<le> length (preorder_string t)\<close>
  using preorder_string_subterm by force

lemma preorder_string_strict_subterm_length:
  \<open>p \<in> poss t \<Longrightarrow> p \<noteq> [] \<Longrightarrow> length (preorder_string (t |_ p)) < length (preorder_string t)\<close>
proof (induction p arbitrary: t)
  case Nil
  then show ?case by auto
next
  case (Cons i ps)
  then obtain f f_args where h0: \<open>t = Fun f f_args \<and> i < length f_args\<close>
    by (meson args_poss)
  then have \<open>length (preorder_string (f_args ! i)) \<le> sum_list (map (length \<circ> preorder_string) f_args)\<close>
    by (metis comp_apply elem_le_sum_list length_map map_nth_eq_conv)
  also have \<open>... < Suc (length (concat (map preorder_string f_args)))\<close>
    using length_concat [of \<open>map preorder_string f_args\<close>] by auto
  finally show ?case
    using Cons.prems(1) h0 preorder_string_subterm_length by fastforce
qed

lemma preorder_string_upto_after_position:
  \<open>preorder_string_upto t (Some p) l \<Longrightarrow> preorder_string_upto t (after_position t p) (l @ preorder_string (t |_ p))\<close>
proof (induction \<open>length (preorder_string (t |_ p))\<close> arbitrary: l p rule: less_induct)
  case less
  show ?case
  proof (cases \<open>t |_ p\<close>)
    case (Var x)
    then show ?thesis
      using less.prems preorder_string_upto.simps by fastforce
  next
    case (Fun f f_args)
    then have h0: \<open>p \<in> poss t\<close>
        by (metis less.prems preorder_string_upto_poss)
    have h1: \<open>\<And>i l1. i < length f_args \<Longrightarrow> preorder_string_upto t (Some (p @ [i])) l1 \<Longrightarrow> preorder_string_upto t (after_position t (p @ [i])) (l1 @ preorder_string (t |_ (p @ [i])))\<close>
      by (metis list.distinct(1) preorder_string_upto_poss subterm_poss_conv preorder_string_strict_subterm_length preorder_string_upto_poss subterm_poss_conv less(1))
    have h2: \<open>\<And>i. i < length f_args \<Longrightarrow> preorder_string_upto t (Some (p @ [i])) (l @ root_symbol (t |_ p) # concat (map preorder_string (take i f_args)))\<close>
    proof -
      fix i
      show \<open>i < length f_args \<Longrightarrow> preorder_string_upto t (Some (p @ [i])) (l @ root_symbol (t |_ p) # concat (map preorder_string (take i f_args)))\<close>
      proof (induction i)
        case 0
        then have \<open>next_position t p = Some (p @ [0])\<close> using Fun by auto
        then show ?case using less.prems preorder_string_upto.simps by fastforce
      next
        case (Suc i)
        then have \<open>concat (map preorder_string (take i f_args @ [t |_ (p @ [i])])) = concat (map preorder_string (take (Suc i) f_args))\<close>
          by (simp add: Fun h0 Suc_lessD take_Suc_conv_app_nth)
        then have \<open>concat (map preorder_string (take i f_args)) @ preorder_string (t |_ (p @ [i])) = concat (map preorder_string (take (Suc i) f_args))\<close>
          by auto
        then have \<open>preorder_string_upto t (after_position t (p @ [i])) ((l @ [root_symbol (t |_ p)] @ concat (map preorder_string (take (Suc i) f_args))))\<close>
          using h1 [of i] Suc by force
        then show ?case
          using after_position.simps(2) [of t \<open>hd (p @ [i])\<close> \<open>tl (p @ [i])\<close>] Fun Suc by auto
      qed
    qed
    show ?thesis
    proof (cases f_args rule: rev_exhaust)
      case Nil
      then have \<open>p \<in> poss t\<close>
        by (metis less.prems preorder_string_upto_poss)
      then show ?thesis
        using less.prems preorder_string_upto.simps local.Nil Fun less.hyps by fastforce
    next
      case (snoc f_args' a)
      then have \<open>preorder_string_upto t (Some (p @ [length f_args'])) (l @ root_symbol (t |_ p) # concat (map preorder_string f_args'))\<close>
        using h2 by force
      then have \<open>preorder_string_upto t (after_position t (p @ [length f_args'])) (l @ root_symbol (t |_ p) # concat (map preorder_string f_args') @ preorder_string (t |_ (p @ [length f_args'])))\<close>
        using h1 snoc by fastforce
      moreover have \<open>after_position t (p @ [length f_args']) = after_position t p\<close>
        using after_position.simps(2) [of t \<open>hd (p @ [length f_args'])\<close> \<open>tl (p @ [length f_args'])\<close>] Fun snoc by auto
      moreover have \<open>t |_ (p @ [length f_args']) = a\<close> using Fun snoc less.prems h0 by fastforce
      ultimately show ?thesis
        using Fun snoc by simp
    qed
  qed
qed

lemma preorder_string_upto_prefix:
  assumes \<open>preorder_string_upto t ep s1\<close>
  shows \<open>\<exists>s2. preorder_string t = s1 @ s2\<close>
  using assms
proof (induction)
  case (1 t)
  then show ?case by auto
next
  case (2 t p s1)
  then obtain s2 where \<open>preorder_string t = s1 @ root_symbol (t |_ p) # s2\<close>
    using preorder_string_upto_next_symbol by metis
  then show ?case by auto
qed

lemma preorder_string_upto_next_term:
  assumes \<open>preorder_string_upto t ep s1\<close>
      and \<open>preorder_string t = s1 @ s2\<close>
      and \<open>ep = Some p\<close>
    shows \<open>\<exists>s3. s2 = preorder_string (t |_ p) @ s3\<close>
  using assms
proof (induction arbitrary: p s2)
  case (1 t)
  then show ?case by auto
next
  case (2 t1 p1 s1')
  then obtain s3 where h0: \<open>root_symbol (t1 |_ p1) # s2 = preorder_string (t1 |_ p1) @ s3\<close> by auto
  then show ?case
  proof (cases \<open>arity (t1 |_ p1)\<close>)
    case 0
    then have \<open>s2 = s3\<close> using h0
      by (cases \<open>t1 |_ p1\<close>; auto)
    have h1: \<open>after_position t1 p1 = Some p\<close> using 0 2 by auto
    then have \<open>preorder_string_upto t1 (Some p) (s1' @ preorder_string (t1 |_ p1))\<close>
      using preorder_string_upto_after_position [of t1 p1 s1'] 2 by auto
    then have \<open>preorder_string_upto t1 (after_position t1 p) (s1' @ preorder_string (t1 |_ p1) @ preorder_string (t1 |_ p))\<close>
      using preorder_string_upto_after_position [of t1 p \<open>s1' @ preorder_string (t1 |_ p1)\<close>] by auto
    then obtain s3' where \<open>preorder_string t1 = s1' @ preorder_string (t1 |_ p1) @ preorder_string (t1 |_ p) @ s3'\<close>
      using preorder_string_upto_prefix by fastforce
    then show ?thesis
      by (metis 2(1,3,4) \<open>preorder_string_upto t1 (Some p) (s1' @ preorder_string (t1 |_ p1))\<close> append.assoc preorder_string_upto.intros(2) preorder_string_upto_func same_append_eq)
  next
    case (Suc m)
    then obtain f a f_args where h1: \<open>t1 |_ p1 = Fun f (a # f_args)\<close>
      by (metis arity.simps(1,2) length_Suc_conv nat.distinct(1) preorder_string.elims)
    then have h2: \<open>s2 = preorder_string a @ concat (map preorder_string f_args) @ s3\<close> using h0 by simp
    have \<open>p = p1 @ [0]\<close>
      using 2 by (simp add: Suc)
    then have \<open>t1 |_ p = a\<close> using 2 preorder_string_upto_poss
      using h1 by fastforce
    then show ?thesis using h2 by auto
  qed
qed

lemma concat_map_preorder_string_subterm_decompose:
  assumes \<open>concat (map preorder_string (f_args :: ('a, 'b) term list)) = s1 @ preorder_string (t :: ('a, 'b) term) @ s2\<close>
  shows \<open>\<exists>f_args1 t2 f_args2 s1' s2' s1'' s2''. f_args = f_args1 @ t2 # f_args2
                                         \<and> preorder_string t2 = s1' @ preorder_string t @ s2'
                                         \<and> s1 = s1'' @ s1'
                                         \<and> s2 = s2' @ s2''
                                         \<and> concat (map preorder_string f_args1) = s1''
                                         \<and> concat (map preorder_string f_args2) = s2''\<close>
  using assms
proof (induction f_args arbitrary: s1)
  case Nil
  then show ?case by auto
next
  case (Cons a f_args')
  show ?case
  proof (cases \<open>length (s1 @ preorder_string t) \<le> length (preorder_string a)\<close>)
    case True
    then have \<open>preorder_string a = s1 @ preorder_string t @ take (length (preorder_string a) - length (s1 @ preorder_string t)) s2\<close>
      by (metis Cons.prems append.assoc append_eq_conv_conj concat.simps(2) list.simps(9) take_all_iff take_append)
    moreover have \<open>s2 = take (length (preorder_string a) - length (s1 @ preorder_string t)) s2 @ drop (length (preorder_string a) - length (s1 @ preorder_string t)) s2\<close> by auto
    moreover have \<open>concat (map preorder_string []) = []\<close> by auto
    moreover have \<open>concat (map preorder_string f_args') = drop (length (preorder_string a) - length (s1 @ preorder_string t)) s2\<close>
      using True Cons.prems
      by (simp add: append_eq_conv_conj)
    ultimately show ?thesis by blast
  next
    case False
    show ?thesis
    proof (cases \<open>length s1 \<ge> length (preorder_string a)\<close>)
      case True
      then have \<open>concat (map preorder_string f_args') = drop (length (preorder_string a)) s1 @ preorder_string t @ s2\<close>
        by (metis True Cons.prems list.simps(9) concat.simps(2) append_eq_append_conv_if)
      then obtain f_args1 t2 f_args2 s1' s2' s1'' s2'' where h: \<open>f_args' = f_args1 @ t2 # f_args2
                                                               \<and> preorder_string t2 = s1' @ preorder_string t @ s2'
                                                               \<and> drop (length (preorder_string a)) s1 = s1'' @ s1'
                                                               \<and> s2 = s2' @ s2''
                                                               \<and> concat (map preorder_string f_args1) = s1''
                                                               \<and> concat (map preorder_string f_args2) = s2''\<close>
        using Cons.IH [of \<open>drop (length (preorder_string a)) s1\<close>] by auto
      then have \<open>s1 = take (length (preorder_string a)) s1 @ s1'' @ s1'\<close>
        by (metis append_take_drop_id)
      moreover have \<open>concat (map preorder_string (a # f_args1)) = take (length (preorder_string a)) s1 @ s1''\<close>
        using Cons.prems \<open>concat (map preorder_string f_args') = drop (length (preorder_string a)) s1 @ preorder_string t @ s2\<close> h by auto
      ultimately show ?thesis by (metis h append.assoc append_Cons)
    next
      case False
      then have \<open>preorder_string a = take (length (preorder_string a)) (s1 @ preorder_string t)\<close>
        using Cons.prems \<open>\<not> length (s1 @ preorder_string t) \<le> length (preorder_string a)\<close>
        by (metis (no_types, lifting) append.assoc append_eq_append_conv_if concat.simps(2) list.simps(9))
      then have \<open>preorder_string a = s1 @ take (length (preorder_string a) - length s1) (preorder_string t)\<close>
        using False by auto
      then have False
        using False \<open>\<not> length (s1 @ preorder_string t) \<le> length (preorder_string a)\<close> preorder_string_suffix [of a s1 _ t] by force
      then show ?thesis by auto
    qed
  qed
qed
  
lemma preorder_substring_subterm:
  assumes \<open>preorder_string (t :: ('a, 'b) term) = s1 @ preorder_string (t2 :: ('a, 'b) term) @ s2\<close>
  shows \<open>\<exists>p. p \<in> poss t \<and> preorder_string (t |_ p) = preorder_string t2\<close>
  using assms
proof (induction t arbitrary: s1 s2)
  case (Var x)
  then have \<open>s1 = [] \<and> s2 = []\<close>
    by (simp add: Cons_eq_append_conv)
  then show ?case
    using Var append.left_neutral append.right_neutral subt_at.simps(1) by force
next
  case (Fun f f_args)
  show ?case
  proof (cases s1)
    case Nil
    then have \<open>s2 = []\<close>
      by (metis Fun.prems append.left_neutral preorder_string_prefix)
    then show ?thesis
      using Fun append.left_neutral append.right_neutral local.Nil subt_at.simps(1) by force
  next
    case (Cons a s1')
    then have \<open>s1' @ preorder_string t2 @ s2 = concat (map preorder_string f_args)\<close>
      using Fun by auto
    then obtain f_args1 t0 f_args2 s1'' s2' where h0: \<open>f_args = f_args1 @ t0 # f_args2\<close>
                                              and h1: \<open>preorder_string t0 = s1'' @ preorder_string t2 @ s2'\<close>
      using concat_map_preorder_string_subterm_decompose [of f_args s1' t2 s2] by auto
    then obtain i where h2: \<open>i < length f_args\<close>
                    and h3: \<open>f_args ! i = t0\<close>
      by (metis append.right_neutral append_Cons_nth_middle append_eq_conv_conj length_append linorder_neqE_nat list.distinct(1) not_add_less1)
    obtain p where \<open>p \<in> poss t0 \<and> preorder_string (t0 |_ p) = preorder_string t2\<close>
      using h0 h1 Fun.IH [of t0 s1'' s2'] by auto
    then show ?thesis by (metis h2 h3 poss_Cons_poss subt_at.simps(2) term.sel(4))
  qed
qed

lemma subterm_preorder_substring:
  assumes \<open>p \<in> poss t\<close>
  shows \<open>\<exists>s1 s2. preorder_string t = s1 @ preorder_string (t |_ p) @ s2\<close>
  using assms
proof (induction t arbitrary: p)
  case (Var x)
  then show ?case by auto
next
  case (Fun f f_args)
  show ?case
  proof (cases p)
    case Nil
    then show ?thesis
      by (metis append.left_neutral append.right_neutral subt_at.simps(1))
  next
    case (Cons i ps)
    then have h: \<open>i < length f_args \<and> ps \<in> poss (f_args ! i)\<close>
      using Fun.prems by auto
    then obtain s1 s2 where \<open>preorder_string (f_args ! i) = s1 @ preorder_string (f_args ! i |_ ps) @ s2\<close> using Fun.IH by force
    moreover have \<open>concat (map preorder_string f_args) = concat (map preorder_string (take i f_args)) @ preorder_string (f_args ! i) @ concat (map preorder_string (drop (Suc i) f_args))\<close> 
      by (metis Cons_nth_drop_Suc h append_take_drop_id concat.simps(2) concat_append list.simps(9) map_append)
    ultimately show ?thesis
      by (metis append.assoc append_Cons local.Cons preorder_string.simps(2) subt_at.simps(2))
  qed
qed

lemma listset_map:
  assumes \<open>length xs = length ys\<close>
      and \<open>\<And>i. i < length ys \<Longrightarrow> f (xs ! i) \<in> g (ys ! i)\<close>
    shows \<open>map f xs \<in> listset (map g ys)\<close>
  using assms
proof (induction ys arbitrary: xs)
  case Nil
  then show ?case by auto 
next
  case (Cons y ys')
  then obtain x xs' where \<open>xs = x # xs'\<close>
    by (metis length_Suc_conv)
  then have \<open>f x \<in> g y\<close>
    using Cons by force
  moreover have \<open>map f xs' \<in> listset (map g ys')\<close>
    using Cons \<open>xs = x # xs'\<close> by force
  ultimately have \<open>f x # (map f xs') \<in> set_Cons (g y) (listset (map g ys'))\<close>
    by (simp add: set_Cons_def)
  then show ?case
    using \<open>xs = x # xs'\<close> by auto
qed

lemma linear_generalization_star:
  assumes \<open>preorder_string (t :: ('a, 'b) term) = s2 @ preorder_string (t2 :: ('a, 'b) term) @ s3\<close>
      and \<open>s1 @ preorder_string t2 @ s3 \<in> linear_generalization_preorder_strings t\<close>
    shows \<open>s1 @ [Star] @ s3 \<in> linear_generalization_preorder_strings t\<close>
  using assms
proof (induction \<open>length (preorder_string t)\<close> arbitrary: t t2 s1 s2 s3 rule: less_induct)
  case less
  show ?case
  proof (cases t)
    case (Var x)
    then have \<open>s2 = [] \<and> s3 = []\<close>
      using less(2) by (simp add: Cons_eq_append_conv)
    then show ?thesis
      using Var less(2,3) by auto
    next
    case (Fun f f_args)
    then consider \<open>s1 @ preorder_string t2 @ s3 = [Star]\<close>
                | \<open>s1 @ preorder_string t2 @ s3 \<in> (#) (F f (length f_args)) ` concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
    using less(3) by fastforce
    then show ?thesis
    proof cases
      case 1
      then have \<open>s1 = [] \<and> s3 = []\<close>
        by (simp add: append_eq_Cons_conv)
      then show ?thesis
        using Fun by auto
    next
      case 2
      then show ?thesis
      proof (cases s1)
        case Nil
        then have \<open>s3 = []\<close>
          by (metis less(3) append_Nil linear_generalization_preorder_strings_exists_term preorder_string_prefix)
        then show ?thesis
          using Nil Fun by auto
      next
        case (Cons s ss)
        then have h0: \<open>s = F f (length f_args)\<close>
                  and \<open>ss @ preorder_string t2 @ s3 \<in> concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
          using 2 by auto
        then obtain ts :: \<open>('a, 'b) term list\<close> where \<open>ss @ preorder_string t2 @ s3 = concat (map preorder_string ts)\<close>
                                                 and \<open>length ts = length f_args\<close>
                                                 and \<open>\<And>i. i < length f_args \<Longrightarrow> preorder_string (ts ! i) \<in> linear_generalization_preorder_strings (f_args ! i)\<close>
          using concat_linear_generalization_preorder_strings_decompose [of \<open>ss @ preorder_string t2 @ s3\<close> f_args] by auto
        then obtain ts1 t3 ts2 s1' s1'' s2' s2'' where \<open>ts = ts1 @ t3 # ts2\<close>
                                                   and \<open>preorder_string t3 = s1' @ preorder_string t2 @ s2'\<close>
                                                   and \<open>concat (map preorder_string ts1) = s1''\<close>
                                                   and \<open>concat (map preorder_string ts2) = s2''\<close>
                                                   and \<open>ss = s1'' @ s1'\<close>
                                                   and \<open>s3 = s2' @ s2''\<close>
          using concat_map_preorder_string_subterm_decompose [of ts ss t2 s3] by metis
        then have \<open>preorder_string t3 \<in> linear_generalization_preorder_strings (f_args ! length ts1)\<close>
          using \<open>\<And>i. i < length f_args \<Longrightarrow> preorder_string (ts ! i) \<in> linear_generalization_preorder_strings (f_args ! i)\<close> [of \<open>length ts1\<close>]
                \<open>length ts = length f_args\<close> by force
        have \<open>length (preorder_string t3) < length (preorder_string t)\<close>
        proof -
          have \<open>length (preorder_string t3) \<le> length (preorder_string (f_args ! length ts1))\<close>
            using \<open>preorder_string t3 \<in> linear_generalization_preorder_strings (f_args ! length ts1)\<close>
            by (simp add: linear_generalization_preorder_strings_sound linear_instance_length)
          also have \<open>... \<le> length (concat (map preorder_string f_args))\<close>
            using \<open>ts = ts1 @ t3 # ts2\<close> \<open>length ts = length f_args\<close> length_concat [of \<open>map preorder_string f_args\<close>]
                  elem_le_sum_list [of \<open>length ts1\<close> \<open>map (length \<circ> preorder_string) f_args\<close>] by auto
          ultimately show ?thesis by (simp add: Fun)
        qed
        then have \<open>s1' @ [Star] @ s2' \<in> linear_generalization_preorder_strings t3\<close>
          using less(1) [of t3 s1' t2 s2' s1'] linear_generalization_preorder_strings_complete linear_instance_refl
          by (metis \<open>preorder_string t3 = s1' @ preorder_string t2 @ s2'\<close>)
        then obtain t4 :: \<open>('a,'b) term\<close> where \<open>preorder_string t4 = s1' @ [Star] @ s2'\<close>
                                           and \<open>preorder_string t4 \<in> linear_generalization_preorder_strings t3\<close>
          using linear_generalization_preorder_strings_exists_term by auto
        then have \<open>preorder_string t4 \<in> linear_generalization_preorder_strings (f_args ! length ts1)\<close>
          using \<open>preorder_string t3 \<in> linear_generalization_preorder_strings (f_args ! length ts1)\<close>
                linear_instance_trans linear_generalization_preorder_strings_complete linear_generalization_preorder_strings_sound by blast
        have \<open>concat (map preorder_string ts1) @ s1' @ preorder_string t2 @ s2' @ concat (map preorder_string ts2) = s1'' @ s1' @ preorder_string t2 @ s2' @ s2''\<close>
          using \<open>ss @ preorder_string t2 @ s3 = concat (map preorder_string ts)\<close> \<open>ss = s1'' @ s1'\<close> \<open>s3 = s2' @ s2''\<close> \<open>ts = ts1 @ t3 # ts2\<close> \<open>preorder_string t3 = s1' @ preorder_string t2 @ s2'\<close> by auto
        then have \<open>concat (map preorder_string (ts1 @ t4 # ts2)) = ss @ [Star] @ s3\<close>
          using \<open>concat (map preorder_string ts2) = s2''\<close> \<open>concat (map preorder_string ts1) = s1''\<close> \<open>s3 = s2' @ s2''\<close> \<open>ss = s1'' @ s1'\<close> \<open>preorder_string t4 = s1' @ [symbol.Star] @ s2'\<close> by fastforce
        have \<open>\<And>i. i < length f_args \<Longrightarrow> preorder_string ((ts1 @ t4 # ts2) ! i) \<in> linear_generalization_preorder_strings (f_args ! i)\<close>
          using \<open>ts = ts1 @ t3 # ts2\<close>
                \<open>preorder_string t4 \<in> linear_generalization_preorder_strings (f_args ! length ts1)\<close>
                \<open>\<And>i. i < length f_args \<Longrightarrow> preorder_string (ts ! i) \<in> linear_generalization_preorder_strings (f_args ! i)\<close>
          by (metis append_Cons_nth_middle append_Cons_nth_not_middle)
        then have \<open>map preorder_string (ts1 @ t4 # ts2) \<in> listset (map linear_generalization_preorder_strings f_args)\<close>
          using \<open>ts = ts1 @ t3 # ts2\<close> \<open>length ts = length f_args\<close> listset_map
          by (metis length_Cons length_append)
        then have \<open>ss @ [Star] @ s3 \<in> concat ` listset (map linear_generalization_preorder_strings f_args)\<close>
          using \<open>concat (map preorder_string (ts1 @ t4 # ts2)) = ss @ [Star] @ s3\<close> by force
        then show ?thesis
          using h0 Fun local.Cons by force
      qed
    qed
  qed
qed

subsection \<open>Invariants\<close>

definition sound_storage :: \<open>('f, 'v) dt_trie \<Rightarrow> bool\<close> where
  \<open>sound_storage tr = (\<forall>t p s. subdt_trie_at_path tr p (DTLeaf (insert t s)) \<longrightarrow> p = preorder_string t)\<close>

lemma sound_storage_empty_trie [simp]: \<open>sound_storage empty_dt_trie\<close>
  using sound_storage_def subdt_trie_at_path.cases by fastforce

inductive sound_storage_from_position :: \<open>('f, 'v) dt_trie \<Rightarrow> 'f symbol list \<Rightarrow> bool\<close> where
  ssfp_leaf: \<open>(\<forall>t \<in> ts. preorder_string t = p) \<Longrightarrow> sound_storage_from_position (DTLeaf ts) p\<close>
| ssfp_node: \<open>(\<forall>s \<in> fmdom' m. sound_storage_from_position (m $$! s) (p @ [s])) \<Longrightarrow> sound_storage_from_position (DTNode m) p\<close>

lemma sound_storage_from_position_alt_def:
  \<open>sound_storage_from_position tr s1 = (\<forall>t s2 ts. subdt_trie_at_path tr s2 (DTLeaf (insert t ts)) \<longrightarrow> preorder_string t = s1 @ s2)\<close>
proof
  show \<open>sound_storage_from_position tr s1 \<Longrightarrow> \<forall>t s2 ts. subdt_trie_at_path tr s2 (DTLeaf (insert t ts)) \<longrightarrow> preorder_string t = s1 @ s2\<close>
  proof (induction tr arbitrary: s1)
    case (DTLeaf ts)
    then show ?case
      by (metis append_self_conv dt_trie.distinct(1) dt_trie.sel(1) insertI1 sound_storage_from_position.simps subdt_trie_at_path.cases)
  next
    case (DTNode m)
    then show ?case
      by (smt (verit, del_insts) append.assoc append_Cons append_self_conv2 dt_trie.distinct(1) dt_trie.sel(2) fmdom'I fmran'I option.sel sound_storage_from_position.simps subdt_trie_at_path.simps)
  qed
next
  show \<open>\<forall>t s2 ts. subdt_trie_at_path tr s2 (DTLeaf (insert t ts)) \<longrightarrow> preorder_string t = s1 @ s2 \<Longrightarrow> sound_storage_from_position tr s1\<close>
  proof (induction tr arbitrary: s1)
    case (DTLeaf ts)
    then show ?case
      by (metis append.right_neutral insert_absorb ssfp_leaf subdt_trie_at_path_empty)
  next
    case (DTNode m)
    then show ?case
      by (smt (verit, best) append.assoc append.left_neutral append_Cons fmlookup_dom'_iff fmran'I option.sel sound_storage_from_position.intros(2) subdt_trie_at_path_step)
  qed
qed

lemma sound_storage_from_empty_position:
  \<open>sound_storage tr = sound_storage_from_position tr []\<close>
  using sound_storage_def sound_storage_from_position_alt_def by fastforce

inductive minimal_storage :: \<open>('f, 'v) dt_trie \<Rightarrow> bool\<close> where
  minimal_storage_leaf: \<open>s \<noteq> {} \<Longrightarrow> minimal_storage (DTLeaf s)\<close>
| minimal_storage_node: \<open>(\<forall>tr \<in> fmran' m. minimal_storage tr \<and> tr \<noteq> empty_dt_trie) \<Longrightarrow> minimal_storage (DTNode m)\<close>

lemma minimal_storage_subdt_trie: \<open>minimal_storage tr1 \<Longrightarrow> subdt_trie_at_path tr1 p tr2 \<Longrightarrow> minimal_storage tr2\<close>
proof (induction tr1 arbitrary: p)
  case (DTLeaf ts)
  then show ?case
    using subdt_trie_at_path.cases by auto
next
  case (DTNode m)
  then show ?case
    by (metis dt_trie.distinct(1) dt_trie.inject(2) fmran'I minimal_storage.cases subdt_trie_at_path.simps)
qed

lemma minimal_storage_no_empty_subtrie: \<open>minimal_storage tr1 \<Longrightarrow> subdt_trie_at_path tr1 p tr2 \<Longrightarrow> p \<noteq> [] \<Longrightarrow> tr2 \<noteq> empty_dt_trie\<close>
proof (induction tr1 arbitrary: p)
  case (DTLeaf ts)
  then show ?case
    using subdt_trie_at_path.simps by blast
next
  case (DTNode m)
  then show ?case
    by (metis dt_trie.distinct(1) dt_trie.inject(2) fmran'I list.distinct(1) minimal_storage.cases subdt_trie_at_path.simps)
qed

lemma empty_trie_minimal [simp]: \<open>minimal_storage empty_dt_trie\<close> 
  by (metis fmdom'I fmdom'_notI fmempty_lookup fmran'E minimal_storage_node)

lemma minimal_storage_members: \<open>minimal_storage tr \<Longrightarrow> tr = empty_dt_trie \<or> (\<exists>t. t \<in> to_set tr)\<close>
proof (induction tr)
  case (DTLeaf ts)
  then show ?case
    using minimal_storage.cases by fastforce
next
  case (DTNode m)
  then show ?case
  proof (cases m)
    case fmempty
    then show ?thesis by auto
  next
    case (fmupd s tr2 m')
    then have h: \<open>minimal_storage tr2 \<and> tr2 \<in> fmran' m\<close>
      by (metis DTNode.prems dt_trie.inject(2) dt_trie.simps(4) fmlookup_ran'_iff fmupd_lookup minimal_storage.cases)
    then obtain t where \<open>t \<in> to_set tr2\<close> using DTNode
      by (metis dt_trie.distinct(1) dt_trie.inject(2) minimal_storage.cases)
    then show ?thesis using h by force
  qed
qed

subsection \<open>Term insertion\<close>

fun insert_aux :: \<open>('f, 'v) dt_trie \<Rightarrow> ('f symbol) list \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) dt_trie\<close> where
  \<open>insert_aux (DTLeaf s) []  t     = DTLeaf (insert t s)\<close>
| \<open>insert_aux (DTLeaf s) p   t     = DTLeaf s\<close> (* not reached, but this definition makes preservation proofs easier than 'undefined' *)
| \<open>insert_aux (DTNode m) []  t     = DTNode m\<close> (* same *)
| \<open>insert_aux (DTNode m) [f] t     = DTNode (update_entry m f (\<lambda>tr. insert_aux tr [] t) (DTLeaf {t}))\<close>
| \<open>insert_aux (DTNode m) (f # p) t = DTNode (update_entry m f (\<lambda>tr. insert_aux tr p t) empty_dt_trie)\<close>

lemma to_set_path: \<open>t \<in> to_set tr \<Longrightarrow> \<exists>ts s. subdt_trie_at_path tr s (DTLeaf (insert t ts))\<close>
proof (induction tr)
  case (DTLeaf ts)
  then show ?case
    by (metis insert_absorb subdt_trie_at_path_empty to_set.simps(1))
next
  case (DTNode m) then show ?case
    using fmlookup_ran'_iff subdt_trie_at_path_step by fastforce
qed

lemma to_set_sound_from: \<open>sound_storage_from_position tr s1 \<Longrightarrow>
  preorder_string t = s1 @ s2 \<Longrightarrow> t \<in> to_set tr \<Longrightarrow> \<exists>ts. subdt_trie_at_path tr s2 (DTLeaf (insert t ts))\<close>
  using sound_storage_from_position_alt_def to_set_path by fastforce
  
lemma insert_aux_keeps_elements: 
  assumes \<open>x \<in> to_set tr\<close> 
  shows \<open>x \<in> to_set (insert_aux tr p t)\<close>
  using assms
proof (induction tr p t rule: insert_aux.induct)
  case (1 s t)
  then show ?case
    by simp 
next
  case (2 s v va t)
  then show ?case
    by simp 
next
  case (3 m t)
  then show ?case
    by simp 
next
  case (4 m f t)
  then show ?case by (auto, metis fmlookup_ran'_iff fmupd_lookup option.simps(5))
next
  case (5 m f v va t)
  then show ?case by (auto, metis fmlookup_ran'_iff fmupd_lookup option.simps(5))
qed 

lemma insert_aux_subset:  
  assumes \<open>x \<noteq> t\<close>
      and \<open>x \<in> to_set (insert_aux tr p t)\<close> 
    shows \<open>x \<in> to_set tr\<close>
  using assms
proof (induction tr p t rule: insert_aux.induct)
  case (1 s t)
  then show ?case by auto
next
  case (2 s v va t)
  then show ?case by auto
next
  case (3 m t)
  then show ?case  by auto
next
  case (4 m f t)
  then show ?case
  proof (cases \<open>m $$ f\<close>)
    case None
    then show ?thesis using 4 by (auto, metis fmlookup_ran'_iff fmupd_lookup option.sel singletonD to_set.simps(1))
  next
    case (Some a)
    then show ?thesis using 4 by (auto, metis fmlookup_ran'_iff fmupd_lookup option.sel)
  qed
next
  case (5 m f v va t)
  then show ?case
  proof (cases \<open>m $$ f\<close>)
    case None
    then show ?thesis
      using 5
      by (auto simp add: fmlookup_ran'_iff, metis UN_E fmempty.rep_eq fmran'E fmran'I option.inject to_set.simps(2))
  next
    case (Some a)
    then show ?thesis
      using 5
      by (auto simp add: fmlookup_ran'_iff, metis fmlookup_ran'_iff option.sel)
  qed
qed

lemma insert_aux_empty_trie: \<open>t \<in> to_set (insert_aux empty_dt_trie (f # p) t)\<close>
proof (induction p arbitrary: f)
  case Nil
  have \<open>DTLeaf {t} \<in> fmran' {f $$:= DTLeaf {t}}\<close>
    by (simp add: fmlookup_ran'_iff)
  then show ?case by force
next
  case (Cons f2 p2)
  have \<open>insert_aux empty_dt_trie (f2 # p2) t \<in> fmran' {f $$:= insert_aux empty_dt_trie (f2 # p2) t}\<close>
    by (simp add: fmlookup_ran'_iff)
  then show ?case using Cons by force
qed

lemma insert_aux_adds_element:
  assumes \<open>preorder_string t = s1 @ s2\<close>
      and \<open>sound_storage tr_root\<close>
      and \<open>subdt_trie_at_path tr_root s1 tr\<close>
      and \<open>minimal_storage tr_root\<close>
    shows \<open>t \<in> to_set (insert_aux tr s2 t)\<close>
 using assms
proof (induction tr s2 t arbitrary: s1 rule: insert_aux.induct)
  case (1 s t)
  then show ?case by auto
next
  case (2 s v va t)
  then obtain t2 where \<open>t2 \<in> s\<close>
    using minimal_storage_members minimal_storage_subdt_trie to_set.simps(1) by blast
  then have \<open>preorder_string t2 = s1\<close>
    by (metis 2(3) assms(2) insert_absorb sound_storage_def)
  then have False using 2(1)
    by (metis neq_Nil_conv preorder_string_prefix)
  then show ?case by auto
next
  case (3 m t)
  then have h0: \<open>minimal_storage (DTNode m)\<close>
    using assms(4) minimal_storage_subdt_trie by blast
  moreover have \<open>m \<noteq> {$$}\<close>
    using 3(1,3) assms(4) minimal_storage_no_empty_subtrie by fastforce
  ultimately obtain ts s2 where h1: \<open>subdt_trie_at_path (DTNode m) s2 (DTLeaf ts)\<close>
                            and h2: \<open>s2 \<noteq> []\<close>
    by (metis dt_trie.distinct(1) dt_trie.inject(2) list.discI minimal_storage_members subdt_trie_at_path.cases to_set_path)
  then obtain t2 where \<open>t2 \<in> ts\<close>
    using h0 minimal_storage_members minimal_storage_subdt_trie to_set.simps(1) by blast
  then have \<open>preorder_string t2 = s1 @ s2\<close>
    using 3(3) h1 assms(2) mk_disjoint_insert sound_storage_def subdt_trie_at_path_trans by fastforce
  then show ?case
    by (metis 3(1) append.right_neutral h2 preorder_string_prefix)
next
  case (4 m f t)
  then show ?case
  proof (cases \<open>m $$ f\<close>)
    case None
    have \<open>t \<in> to_set (DTNode (m(f $$:= DTLeaf {t})))\<close>
      by (meson fmupd_lookup subdt_toset subdt_trie_at_path_empty subdt_trie_at_path_step)
    then show ?thesis using None by auto
  next
    case (Some tr2)
    then have \<open>subdt_trie_at_path tr_root (s1 @ [f]) tr2\<close>
      using 4 subdt_trie_at_path_empty subdt_trie_at_path_step subdt_trie_at_path_trans by blast
    then have \<open>t \<in> to_set (insert_aux tr2 [] t)\<close>
      using 4 assms(2,4) by auto
    then have \<open>t \<in> to_set (DTNode (m(f $$:= insert_aux tr2 [] t)))\<close>
      by (meson fmupd_lookup subdt_toset subdt_trie_at_path_step to_set_path)
    then show ?thesis using Some by auto
  qed
next
  case (5 m f v va t)
  then show ?case
  proof (cases \<open>m $$ f\<close>)
    case None
    have \<open>t \<in> to_set (insert_aux empty_dt_trie (v # va) t)\<close> using insert_aux_empty_trie by auto
    then have \<open>t \<in> to_set (DTNode (m(f $$:= insert_aux empty_dt_trie (v # va) t)))\<close>
      by (meson fmupd_lookup subdt_toset subdt_trie_at_path_step to_set_path)
    then show ?thesis using None by auto
  next
    case (Some tr2)
    have \<open>subdt_trie_at_path tr_root (s1 @ [f]) tr2\<close>
      using 5(4) Some subdt_trie_at_path_empty subdt_trie_at_path_step subdt_trie_at_path_trans by blast
    then have \<open>t \<in> to_set (insert_aux tr2 (v # va) t)\<close>
      using 5 assms(2,4) by auto
    then have \<open>t \<in> to_set (DTNode (m(f $$:= insert_aux tr2 (v # va) t)))\<close>
      by (meson fmupd_lookup subdt_toset subdt_trie_at_path_step to_set_path)
    then show ?thesis using Some by auto
  qed
qed

lemma insert_spec:
  assumes \<open>sound_storage tr\<close>
      and \<open>minimal_storage tr\<close>
    shows \<open>to_set (insert_aux tr (preorder_string t) t) = insert t (to_set tr)\<close>
proof
  show \<open>to_set (insert_aux tr (preorder_string t) t) \<subseteq> insert t (to_set tr)\<close>
    using insert_aux_subset by blast
next
  show \<open>insert t (to_set tr) \<subseteq> to_set (insert_aux tr (preorder_string t) t)\<close>
    using assms(1,2) insert_aux_adds_element insert_aux_keeps_elements subdt_trie_at_path_empty by fastforce
qed

lemma insert_aux_preserves_sound:
  assumes \<open>preorder_string t = p1 @ p2\<close>
      and \<open>sound_storage_from_position tr p1\<close>
    shows \<open>sound_storage_from_position (insert_aux tr p2 t) p1\<close>
  using assms
proof  (induction tr p2 t arbitrary: p1 rule: insert_aux.induct)
  case (1 s t)
  then have \<open>\<forall>x \<in> s. preorder_string x = p1\<close>
    using sound_storage_from_position.cases by auto
  then show ?case
    by (simp add: 1 sound_storage_from_position.intros(1))
next
  case (2 s v va t)
  then show ?case by auto
next
  case (3 m t)
  then show ?case by auto
next
  case (4 m f t)
  then show ?case 
  proof (cases \<open>m $$ f\<close>)
    case None
    have \<open>sound_storage_from_position (DTNode {f $$:= DTLeaf {t}}) p1\<close>
      by (simp add: 4 sound_storage_from_position.intros)
    then show ?thesis
      by (smt (verit, del_insts) 4 None append.right_neutral dt_trie.distinct(1) dt_trie.sel(2) fmdom'_empty fmdom'_fmupd fmupd_lookup insertE insert_aux.simps(4) list.set(1,2) list.set_intros(1) option.case_eq_if option.sel sound_storage_from_position.simps update_entry.simps)
  next
    case (Some a)
    let ?m = \<open>m(f $$:= insert_aux (case m $$ f of None \<Rightarrow> DTLeaf {t} | Some v0 \<Rightarrow> v0) [] t)\<close>
    have \<open>\<forall>s \<in> fmdom' ?m. sound_storage_from_position (?m $$! s) (p1 @ [s])\<close>
      by (metis 4 Some append.right_neutral dt_trie.distinct(1) dt_trie.sel(2) fmdom'I fmdom'_fmupd fmupd_lookup insert_absorb option.sel option.simps(5) sound_storage_from_position.simps)
    then show ?thesis
      using sound_storage_from_position.simps by fastforce
  qed
next
  case (5 m f v va t)
  then show ?case
  proof (cases \<open>m $$ f\<close>)
    case None
    let ?m = \<open>m(f $$:= insert_aux (case m $$ f of None \<Rightarrow> empty_dt_trie | Some v0 \<Rightarrow> v0) (v # va) t)\<close>
    have \<open>sound_storage_from_position (DTNode {f $$:= insert_aux (DTNode {$$}) (v # va) t }) p1\<close>
      by (simp add: 5 sound_storage_from_position.intros)
    then have \<open>\<forall>s \<in> fmdom' ?m. sound_storage_from_position (?m $$! s) (p1 @ [s])\<close>
      by (metis 5(3) None dt_trie.distinct(1) dt_trie.sel(2) fmdom'_fmupd fmupd_lookup insert_iff option.simps(4) sound_storage_from_position.simps)
    then show ?thesis
      using sound_storage_from_position.simps by fastforce
  next
    case (Some a)
    let ?m = \<open>m(f $$:= insert_aux (case m $$ f of None \<Rightarrow> empty_dt_trie | Some v0 \<Rightarrow> v0) (v # va) t)\<close>
    have \<open>sound_storage_from_position (DTNode {f $$:= insert_aux a (v # va) t }) p1\<close>
      by (metis (no_types, lifting) 5 Some append.assoc append.simps(2) append_self_conv2 dt_trie.distinct(1) dt_trie.sel(2) fmdom'I fmdom'_empty fmdom'_fmupd fmupd_lookup option.sel singletonD sound_storage_from_position.simps)
    then have h2: \<open>\<forall>s \<in> fmdom' ?m. sound_storage_from_position (?m $$! s) (p1 @ [s])\<close>
      by (metis 5(3) Some dt_trie.distinct(1) dt_trie.sel(2) fmdom'_fmupd fmupd_lookup insert_iff option.simps(5) sound_storage_from_position.simps)
    then show ?thesis
      using sound_storage_from_position.simps by fastforce
  qed
qed

lemma insert_aux_nonempty: \<open>insert_aux tr (s # p) t \<noteq> empty_dt_trie\<close>
proof (cases tr)
  case (DTLeaf ts)
  then show ?thesis
    using insert_aux.elims by blast
next
  case (DTNode tr2)
  then show ?thesis
    by (cases p ; simp)
qed

lemma insert_aux_empty_minimal: \<open>minimal_storage (insert_aux empty_dt_trie (s # p) t)\<close>
proof (induction p arbitrary: s)
  case Nil
  have \<open>minimal_storage (DTLeaf {t})\<close>
    using minimal_storage_leaf by auto
  then show ?case
    using minimal_storage_node
    by (simp add: fmran'_alt_def fmran_singleton insert_aux_nonempty minimal_storage_node)
next
  case (Cons s2 ss)
  then show ?case
    using minimal_storage_leaf
    by (simp add: fmran'_alt_def fmran_singleton insert_aux_nonempty minimal_storage_node)
qed

lemma insert_aux_preserves_minimal:
  \<open>minimal_storage tr \<Longrightarrow> minimal_storage (insert_aux tr p t)\<close>
proof (induction tr arbitrary: p)
  case (DTLeaf ts)
  then show ?case
  proof (cases p)
    case Nil
    then show ?thesis
      by (simp add: minimal_storage_leaf)
  next
    case (Cons _ _)
    then show ?thesis
      by (simp add: DTLeaf)
  qed
next
  case (DTNode m)
  then show ?case
  proof (cases p)
    case Nil
    then show ?thesis
      by (simp add: DTNode)
  next
    case c1: (Cons s1 ss1)
    then show ?thesis
    proof (cases ss1)
      case Nil
      have \<open>\<forall>x \<in> fmran' (update_entry m s1 (\<lambda>tr. insert_aux tr [] t) (DTLeaf {t})). minimal_storage x \<and> x \<noteq> empty_dt_trie\<close>
      proof (rule update_entry_preservation)
        show \<open>\<forall>x\<in>fmran' m. minimal_storage x \<and> x \<noteq> empty_dt_trie\<close>
          by (metis DTNode.prems dt_trie.distinct(1) dt_trie.sel(2) minimal_storage.cases)
      next
        show \<open>\<forall>v0. m $$ s1 = Some v0 \<longrightarrow> minimal_storage (insert_aux v0 [] t) \<and> insert_aux v0 [] t \<noteq> empty_dt_trie\<close>
          by (metis DTNode.IH DTNode.prems dt_trie.distinct(1) dt_trie.sel(2) fmlookup_ran'_iff insert_aux.simps(1) insert_aux.simps(3) minimal_storage.simps)
      next
        show \<open>minimal_storage (insert_aux (DTLeaf {t}) [] t) \<and> insert_aux (DTLeaf {t}) [] t \<noteq> empty_dt_trie\<close>
          by (simp add: minimal_storage_leaf)
      qed
      then show ?thesis using insert_aux.simps(4) [of m s1 t] minimal_storage.minimal_storage_node c1 Nil by auto
    next
      case c2: (Cons s2 ss2)
      have \<open>\<forall>x \<in> fmran' (update_entry m s1 (\<lambda>tr. insert_aux tr (s2 # ss2) t) empty_dt_trie). minimal_storage x \<and> x \<noteq> empty_dt_trie\<close>
      proof (rule update_entry_preservation)
        show \<open>\<forall>x\<in>fmran' m. minimal_storage x \<and> x \<noteq> empty_dt_trie\<close>
          by (metis DTNode.prems dt_trie.distinct(1) dt_trie.sel(2) minimal_storage.cases)
      next
        show \<open>\<forall>v0. m $$ s1 = Some v0 \<longrightarrow> minimal_storage (insert_aux v0 (s2 # ss2) t) \<and> insert_aux v0 (s2 # ss2) t \<noteq> empty_dt_trie\<close>
          using DTNode insert_aux_nonempty
          by (metis dt_trie.distinct(1) dt_trie.sel(2) fmran'I minimal_storage.simps)
      next
        show \<open>minimal_storage (insert_aux empty_dt_trie (s2 # ss2) t) \<and> insert_aux empty_dt_trie (s2 # ss2) t \<noteq> empty_dt_trie\<close>
          by (simp add: insert_aux_empty_minimal insert_aux_nonempty)
      qed
      then show ?thesis using insert_aux.simps(5) minimal_storage.minimal_storage_node c1 c2 by auto
    qed
  qed
qed

subsection \<open>Term removal\<close>

fun remove_aux :: \<open>('f, 'v) dt_trie \<Rightarrow> ('f symbol) list \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) dt_trie option\<close> where
  \<open>remove_aux (DTLeaf ts) [] t     = (if ts = {t} then None else Some (DTLeaf (ts - {t})))\<close>
| \<open>remove_aux (DTLeaf ts) p t      = None\<close> (* not reached, but this definition makes preservation proofs easier than 'undefined' *)
| \<open>remove_aux (DTNode m) [] t      = None\<close> (* same *)
| \<open>remove_aux (DTNode m) (f # p) t = (let nm = update_or_remove_entry m f (\<lambda>tr. remove_aux tr p t)
                                      in if nm = {$$} then None else Some (DTNode nm))\<close>

lemma remove_aux_empty_trie: \<open>remove_aux empty_dt_trie p t = None\<close>
  by (smt (verit, best) fmempty_lookup neq_Nil_conv option.simps(4) remove_aux.simps(3,4) update_or_remove_entry.simps)

lemma remove_yields_none:
  assumes \<open>preorder_string t = s1 @ s2\<close> 
      and \<open>sound_storage tr_root\<close>
      and \<open>minimal_storage tr_root\<close>
      and \<open>subdt_trie_at_path tr_root s1 tr\<close>
      and \<open>remove_aux tr s2 t = None\<close>
    shows \<open>to_set tr \<subseteq> { t }\<close>
 using assms
proof (induction tr s2 t arbitrary: s1 rule: remove_aux.induct)
  case (1 ts t)
  then show ?case
    by (metis option.distinct(1) remove_aux.simps(1) subset_refl to_set.simps(1))
next
  case (2 ts v va t)
  then obtain t2 where \<open>t2 \<in> ts\<close>
    using minimal_storage_members minimal_storage_subdt_trie to_set.simps(1) by blast
  then have \<open>preorder_string t2 = s1\<close>
    by (metis 2(4) assms(2) insert_absorb sound_storage_def)
  then show ?case
    by (metis 2(1) list.discI preorder_string_prefix)
next
  case (3 m t)
  have h0: \<open>minimal_storage (DTNode m)\<close>
    using 3(4) assms(3) minimal_storage_subdt_trie by blast
  moreover have \<open>m \<noteq> {$$}\<close>
    using 3(1,4) assms(3) minimal_storage_no_empty_subtrie by fastforce
  ultimately obtain ts s2 where h1: \<open>subdt_trie_at_path (DTNode m) s2 (DTLeaf ts)\<close>
                            and h2: \<open>s2 \<noteq> []\<close>
    by (metis dt_trie.distinct(1) dt_trie.inject(2) list.discI minimal_storage_members subdt_trie_at_path.cases to_set_path)
  then obtain t2 where \<open>t2 \<in> ts\<close>
    using h0 minimal_storage_members minimal_storage_subdt_trie to_set.simps(1) by blast
  then have \<open>preorder_string t2 = s1 @ s2\<close>
    using 3(4) h1 assms(2) mk_disjoint_insert sound_storage_def subdt_trie_at_path_trans by fastforce
  then show ?case
    by (metis 3(1) append.right_neutral h2 preorder_string_prefix)
next
  case (4 m f p t)
  then have h0: \<open>update_or_remove_entry m f (\<lambda>tr. remove_aux tr p t) = {$$}\<close>
    by (smt (verit, ccfv_threshold) option.case_eq_if option.distinct(1) remove_aux.simps(4) update_or_remove_entry.simps)
  then have \<open>\<And>tr2. tr2 \<in> fmran' m \<Longrightarrow> to_set tr2 \<subseteq> {t}\<close>
  proof -
    fix tr2
    assume \<open>tr2 \<in> fmran' m\<close>
    then obtain s where h1: \<open>m $$ s = Some tr2\<close> by auto
    then have \<open>s = f\<close>
      by (smt (verit, ccfv_threshold) h0 fmdom'I fmdom'_notI fmempty_lookup fmlookup_drop fmupd_lookup
          option.case_eq_if update_or_remove_entry.simps)
    then have \<open>subdt_trie_at_path tr_root (s1 @ [f]) tr2\<close>
      using 4(5) h1 subdt_trie_at_path_empty subdt_trie_at_path_step subdt_trie_at_path_trans by blast
    moreover have \<open>remove_aux tr2 p t = None\<close>
      using \<open>s = f\<close> h0 h1 option.sel by fastforce
    ultimately show \<open>to_set tr2 \<subseteq> {t}\<close> using 4(1) [of \<open>s1 @ [f]\<close> tr2]
      using 4(2) assms(2,3) by auto
  qed
  then show ?case by auto
qed

lemma remove_aux_removes_element:
  assumes \<open>preorder_string t = s1 @ s2\<close> 
      and \<open>sound_storage tr_root\<close>
      and \<open>minimal_storage tr_root\<close>
      and \<open>subdt_trie_at_path tr_root s1 tr\<close>
      and \<open>remove_aux tr s2 t = Some tr2\<close>
    shows \<open>t \<notin> to_set tr2\<close>
  using assms
proof (induction tr s2 t arbitrary: s1 tr2 rule: remove_aux.induct)
  case (1 ts t)
  then show ?case
    by (metis Diff_iff insertCI option.distinct(1) option.sel remove_aux.simps(1) to_set.simps(1))
next
  case (2 ts v va t)
  then show ?case by auto
next
  case (3 m t)
  then show ?case by auto
next
  case (4 m f p t)
  let ?nm = \<open>update_or_remove_entry m f (\<lambda>tr. remove_aux tr p t)\<close>
  have \<open>tr2 = DTNode ?nm\<close>
    by (smt (verit) 4 option.case_eq_if option.distinct(1) option.inject remove_aux.simps(4) update_or_remove_entry.simps)
  moreover have \<open>\<And>tr3. tr3 \<in> fmran' ?nm \<Longrightarrow> t \<notin> to_set tr3\<close>
  proof -
    fix tr3
    assume \<open>tr3 \<in> fmran' ?nm\<close>
    then obtain s where h0: \<open>?nm $$ s = Some tr3\<close> by auto
    show \<open>t \<notin> to_set tr3\<close>
    proof (cases \<open>s = f\<close>)
      case True
      from h0 obtain tr3' where h1: \<open>m $$ s = Some tr3'\<close>
        by (metis fmlookup_dom'_iff insert_absorb insert_subset update_or_remove_entry_dom)
      then have \<open>subdt_trie_at_path tr_root (s1 @ [f]) tr3'\<close>
        using 4(5) True subdt_trie_at_path_empty subdt_trie_at_path_step subdt_trie_at_path_trans by blast
      moreover have \<open>remove_aux tr3' p t = Some tr3\<close>
        by (smt (verit, ccfv_SIG) True h1 fmlookup_drop fmupd_lookup h0 option.case_eq_if option.collapse option.simps(5)
            update_or_remove_entry.simps)
      ultimately show ?thesis using 4 assms(2,3) by auto
    next
      case False
      then have \<open>m $$ s = Some tr3\<close>
        by (smt (verit) h0 fmlookup_drop fmupd_lookup option.case_eq_if update_or_remove_entry.simps)
      then have \<open>sound_storage_from_position tr3 (s1 @ [s])\<close>
        by (smt (verit, del_insts) 4(5) assms(2) calculation sound_storage_def sound_storage_from_position_alt_def subdt_trie_at_path_empty
            subdt_trie_at_path_step subdt_trie_at_path_trans)
      then show ?thesis
        by (smt (verit, ccfv_threshold) 4(2) Cons_eq_appendI False append.assoc list.inject same_append_eq sound_storage_from_position_alt_def
            to_set_path)
    qed
  qed
  ultimately show ?case by simp
qed

lemma remove_aux_keeps_elements:
  assumes \<open>preorder_string t = s1 @ s2\<close>
      and \<open>sound_storage tr_root\<close>
      and \<open>minimal_storage tr_root\<close>
      and \<open>subdt_trie_at_path tr_root s1 tr\<close>
      and \<open>remove_aux tr s2 t = Some tr2\<close>
      and \<open>x \<noteq> t\<close>
      and \<open>x \<in> to_set tr\<close>
    shows \<open>x \<in> to_set tr2\<close>
  using assms
proof (induction tr s2 t arbitrary: s1 tr2 rule: remove_aux.induct)
  case (1 ts t)
  then show ?case
    by (metis Diff_iff empty_iff insertE option.sel remove_aux.simps(1) to_set.simps(1))
next
  case (2 ts v va t)
  then show ?case by auto
next
  case (3 m t)
  then show ?case by auto
next
  case (4 m f p t)
  let ?nm = \<open>update_or_remove_entry m f (\<lambda>tr. remove_aux tr p t)\<close>
  have h0: \<open>tr2 = DTNode ?nm\<close>
    by (smt (verit) 4 option.case_eq_if option.distinct(1) option.inject remove_aux.simps(4) update_or_remove_entry.simps)
  obtain s tr3 where h1: \<open>m $$ s = Some tr3\<close>
                 and h2: \<open>x \<in> to_set tr3\<close>
    using 4(8) by auto
  show ?case
  proof (cases \<open>s = f\<close>)
    case True
    have h3: \<open>subdt_trie_at_path tr_root (s1 @ [f]) tr3\<close>
      using 4(5) True h1 subdt_trie_at_path_empty subdt_trie_at_path_step subdt_trie_at_path_trans by blast
    have h4: \<open>remove_aux tr3 p t = ?nm $$ s\<close>
      by (smt (verit, best) True fmdrop_lookup fmupd_lookup h1 option.case_eq_if option.exhaust_sel option.simps(5) update_or_remove_entry.simps)
    then have h5: \<open>remove_aux tr3 p t = Some (?nm $$! s)\<close>
      by (metis 4(2,7) h3 append_Cons append_Nil append_assoc assms(2,3) emptyE h2 insertE insert_absorb
          insert_subset option.collapse remove_yields_none)
    then have \<open>x \<in> to_set (?nm $$! s)\<close>
      using 4(1,2,7) assms(2,3) h2 h3 h5 by force
    then show ?thesis
      by (metis h0 h4 h5 subdt_toset subdt_trie_at_path_step to_set_path)
  next
    case False
    then have \<open>?nm $$ s = Some tr3\<close>
      by (simp add: h1 option.case_eq_if)
    then show ?thesis
      using h0 h2 subdt_toset subdt_trie_at_path_step to_set_path by blast
  qed
qed

lemma remove_aux_subset:
  assumes \<open>preorder_string t = s1 @ s2\<close> 
      and \<open>sound_storage tr_root\<close>
      and \<open>minimal_storage tr_root\<close>
      and \<open>subdt_trie_at_path tr_root s1 tr\<close>
      and \<open>remove_aux tr s2 t = Some tr2\<close>
      and \<open>x \<in> to_set tr2\<close>
    shows \<open>x \<in> to_set tr\<close>
  using assms
proof (induction tr s2 t arbitrary: s1 tr2 rule: remove_aux.induct)
  case (1 ts t)
  then show ?case
    by (metis Diff_iff option.distinct(1) option.sel remove_aux.simps(1) to_set.simps(1))
next
  case (2 ts v va t)
  then show ?case by auto
next
  case (3 m t)
  then show ?case by auto
next
  case (4 m f p t)
  let ?nm = \<open>update_or_remove_entry m f (\<lambda>tr. remove_aux tr p t)\<close>
  have h0: \<open>tr2 = DTNode ?nm\<close>
    by (smt (verit) 4 option.case_eq_if option.distinct(1) option.inject remove_aux.simps(4) update_or_remove_entry.simps)
  then obtain s tr3 where h1: \<open>?nm $$ s = Some tr3\<close>
                      and h2: \<open>x \<in> to_set tr3\<close>
    using 4(7) by auto
  show ?case
  proof (cases \<open>s = f\<close>)
    case True
    have \<open>subdt_trie_at_path tr_root (s1 @ [f]) (m $$! s)\<close>
      by (metis (no_types, lifting) 4(5) True h1 not_Some_eq option.case_eq_if option.collapse subdt_trie_at_path.simps subdt_trie_at_path_trans
          update_or_remove_entry.simps)
    moreover have \<open>remove_aux (m $$! s) p t = Some tr3\<close>
      by (smt (verit, ccfv_threshold) True fmlookup_drop fmupd_lookup h1 option.case_eq_if option.collapse option.distinct(1) update_or_remove_entry.simps)
    ultimately show ?thesis
      by (metis (lifting) 4(1,2,7) True append.left_neutral append_Cons append_assoc assms(2,3) h0 h2 option.case_eq_if option.collapse subdt_toset
          subdt_trie_at_path_step to_set_path update_or_remove_entry.simps)
  next
    case False
    then have \<open>m $$ s = Some tr3\<close>
      by (smt (verit) fmlookup_drop fmupd_lookup h1 option.case_eq_if update_or_remove_entry.simps)
    then show ?thesis
      using h2 subdt_toset subdt_trie_at_path_step to_set_path by blast
  qed
qed

lemma remove_spec:
  assumes \<open>sound_storage tr\<close>
      and \<open>minimal_storage tr\<close>
      and \<open>remove_aux tr (preorder_string t) t = Some tr2\<close>
    shows \<open>to_set tr2 = to_set tr - {t}\<close>
proof
  show \<open>to_set tr2 \<subseteq> to_set tr - {t}\<close>
    using assms(1,2,3) remove_aux_removes_element remove_aux_subset subdt_trie_at_path_empty by fastforce
next
  show \<open>to_set tr - {t} \<subseteq> to_set tr2\<close>
    using assms(1,2,3) remove_aux_keeps_elements subdt_trie_at_path_empty by fastforce
qed

lemma remove_aux_preserves_sound:
  assumes \<open>sound_storage_from_position tr p\<close>
      and \<open>remove_aux tr p2 t = Some tr2\<close>
    shows \<open>sound_storage_from_position tr2 p\<close>
  using assms
proof (induction tr p2 t arbitrary: p tr2 rule: remove_aux.induct)
  case (1 ts t)
  then show ?case
    by (smt (verit, best) Diff_iff dt_trie.simps(4) option.distinct(1) option.sel remove_aux.simps(1) sound_storage_from_position.simps)
next
  case (2 ts v va t)
  then show ?case by auto
next
  case (3 m t)
  then show ?case by auto
next
  case (4 m f p2 t)
  let ?nm = \<open>update_or_remove_entry m f (\<lambda>tr. remove_aux tr p2 t)\<close>
  have \<open>Some tr2 = (if ?nm = {$$} then None else Some (DTNode ?nm))\<close>
    using 4(3) by auto
  then have \<open>tr2 = DTNode ?nm\<close>
    by (meson option.discI option.inject)
  moreover have \<open>sound_storage_from_position (DTNode ?nm) p\<close>
  proof (rule ssfp_node)
    show \<open>\<forall>s\<in>fmdom' ?nm. sound_storage_from_position (?nm $$! s) (p @ [s])\<close>
    proof
      fix s
      assume h0: \<open>s \<in> fmdom' ?nm\<close>
      then have \<open>s \<in> fmdom' m\<close>
        using update_or_remove_entry_dom by fast
      then have h1: \<open>sound_storage_from_position (m $$! s) (p @ [s])\<close>
        using 4(2) sound_storage_from_position.simps by force
      show \<open>sound_storage_from_position (?nm $$! s) (p @ [s])\<close>
      proof (cases \<open>f = s\<close>)
        case True
        then show ?thesis
          by (smt (verit, del_insts) 4(1) h0 h1 fmdom'_notI fmlookup_drop fmupd_lookup
              option.case_eq_if option.collapse update_or_remove_entry.simps)
      next
        case False
        then have \<open>?nm $$! s = m $$! s\<close>
          by (simp add: option.case_eq_if)
        then show ?thesis using h1 by auto
      qed
    qed
  qed
  ultimately show ?case by auto
qed

lemma remove_aux_preserves_minimal:
  \<open>tr \<noteq> empty_dt_trie \<Longrightarrow> minimal_storage tr \<Longrightarrow> remove_aux tr p t = Some tr2 \<Longrightarrow> minimal_storage tr2 \<and> tr2 \<noteq> empty_dt_trie\<close>
proof (induction tr arbitrary: p tr2)
  case (DTLeaf ts)
  then show ?case
  proof (cases p)
    case Nil
    then have \<open>ts \<noteq> { t }\<close>
      using DTLeaf.prems(3) local.Nil by auto
    then show ?thesis
      by (metis DTLeaf.prems(2,3) Diff_empty Diff_insert0 dt_trie.simps(4) insert_Diff local.Nil minimal_storage.simps option.sel remove_aux.simps(1))
  next
    case (Cons _ _)
    then show ?thesis
      using DTLeaf.prems(2,3) by auto
  qed
next
  case (DTNode m)
  then show ?case
  proof (cases p)
    case Nil
    then show ?thesis
      using DTNode.prems(1,2,3) by auto
  next
    case (Cons f p2)
    let ?nm = \<open>update_or_remove_entry m f (\<lambda>tr. remove_aux tr p2 t)\<close>
    have \<open>Some tr2 = (if ?nm = {$$} then None else Some (DTNode ?nm))\<close>
      using DTNode.prems(3) local.Cons by auto
    then have \<open>?nm \<noteq> {$$} \<and> tr2 = DTNode ?nm\<close>
      by (meson not_None_eq option.inject)
    moreover have \<open>\<forall>tr3 \<in> fmran' ?nm. minimal_storage tr3 \<and> tr3 \<noteq> empty_dt_trie\<close>
    proof (rule update_or_remove_entry_preservation)
      show \<open>\<forall>tr3\<in>fmran' m. minimal_storage tr3 \<and> tr3 \<noteq> empty_dt_trie\<close>
        by (metis DTNode.prems(2) dt_trie.sel(2) dt_trie.simps(4) minimal_storage.cases)
    next
      show \<open>\<forall>v0 y. m $$ f = Some v0 \<and> remove_aux v0 p2 t = Some y \<longrightarrow> minimal_storage y \<and> y \<noteq> empty_dt_trie\<close>
        by (metis DTNode.IH DTNode.prems(2) dt_trie.sel(2) dt_trie.simps(4) fmran'I minimal_storage.cases)
    qed
    ultimately show ?thesis
      using minimal_storage_node by auto
  qed
qed

subsection \<open>Retrieval operations\<close>

fun retrieve_variants_aux :: \<open>('f, 'v) dt_trie \<Rightarrow> 'f symbol list \<Rightarrow> ('f, 'v) term set\<close> where
  \<open>retrieve_variants_aux (DTLeaf ts) [] = ts\<close>
| \<open>retrieve_variants_aux (DTLeaf _) _ = {}\<close>
| \<open>retrieve_variants_aux (DTNode m) [] = {}\<close>
| \<open>retrieve_variants_aux (DTNode m) (s # l) = (case m $$ s of
                                                 None \<Rightarrow> {}
                                               | Some tr \<Rightarrow> retrieve_variants_aux tr l)\<close>


function retrieve_generalizations_aux :: \<open>('f, 'v) dt_trie \<Rightarrow> ('f, 'v) term \<Rightarrow> epos \<Rightarrow> ('f, 'v) term set\<close> where
  \<open>retrieve_generalizations_aux (DTLeaf s) t None = s\<close>
| \<open>retrieve_generalizations_aux (DTLeaf s) t (Some p) = {}\<close>
| \<open>retrieve_generalizations_aux (DTNode m) t None = {}\<close>
| \<open>retrieve_generalizations_aux (DTNode m) t (Some p) = (let var_terms = (case m $$ Star of
                                                           None \<Rightarrow> {}
                                                         | Some tr \<Rightarrow> retrieve_generalizations_aux tr t (after_position t p)) in
                                                         var_terms \<union> (case m $$ (root_symbol (t |_ p)) of
                                                                        None \<Rightarrow> {}
                                                                      | Some tr2 \<Rightarrow> retrieve_generalizations_aux tr2 t (next_position t p)))\<close>
  by pat_completeness auto
termination 
  by (relation \<open>measure (\<lambda>(p, q, t). size p)\<close>) (auto simp add: fmran'I)

lemma retrieve_variants_aux_in_set:
  \<open>e \<in> retrieve_variants_aux tr l \<Longrightarrow> e \<in> to_set tr\<close>
proof (induction tr arbitrary:l )
  case (DTLeaf ts)
  then show ?case
  proof (cases l)
    case Nil
    then show ?thesis using DTLeaf by auto
  next
    case (Cons _ _)
    then show ?thesis using DTLeaf by auto
  qed
next
  case (DTNode m)
  then show ?case
  proof (cases l)
    case Nil
    then show ?thesis using DTNode by auto
  next
    case (Cons s l2)
    then show ?thesis
    proof (cases \<open>m $$ s\<close>)
      case None
      then show ?thesis using DTNode Cons by auto
    next
      case (Some n)
      then show ?thesis
        using DTNode.IH DTNode.prems fmran'I local.Cons by fastforce
    qed
  qed
qed

lemma retrieve_variants_aux_sound:
  \<open>sound_storage_from_position tr p \<Longrightarrow> t \<in> retrieve_variants_aux tr l \<Longrightarrow> preorder_string t = p @ l\<close>
proof (induction tr arbitrary: l p)
  case (DTLeaf ts)
  then show ?case
  proof (cases l)
    case Nil
    then have \<open>t \<in> ts\<close> using DTLeaf by auto
    then show ?thesis
      using DTLeaf.prems(1) local.Nil sound_storage_from_position.simps by fastforce
  next
    case (Cons _ _)
    then show ?thesis using DTLeaf by auto
  qed
next
  case (DTNode m)
  then show ?case
  proof (cases l)
    case Nil
    then show ?thesis using DTNode by auto
  next
    case (Cons s _)
    then show ?thesis
    proof (cases \<open>m $$ s\<close>)
      case None
      then show ?thesis using DTNode Cons by auto
    next
      case (Some tr2)
      then have \<open>sound_storage_from_position tr2 (p @ [s])\<close>
        by (metis DTNode.prems(1) dt_trie.distinct(1) dt_trie.sel(2) fmdom'I option.sel sound_storage_from_position.simps)
      then show ?thesis
        using DTNode Some fmran'I local.Cons by fastforce
    qed
  qed
qed

lemma retrieve_variants_aux_complete:
  \<open>sound_storage_from_position tr p \<Longrightarrow> t \<in> to_set tr \<Longrightarrow> preorder_string t = p @ l \<Longrightarrow> t \<in> retrieve_variants_aux tr l\<close>
proof (induction tr arbitrary: p l)
  case (DTLeaf ts)
  then have \<open>l = []\<close>
    by (metis append_self_conv retrieve_variants_aux.simps(1) retrieve_variants_aux_sound to_set.simps(1))
  then show ?case
    using DTLeaf.prems(2) by force
next
  case (DTNode m)
  then show ?case
  proof (cases l)
    case Nil
    then show ?thesis
      using DTNode.prems(1-3) subdt_trie_at_path.cases to_set_sound_from by blast
  next
    case (Cons s ss)
    then show ?thesis
    proof (cases \<open>m $$ s\<close>)
      case None
      then show ?thesis
        by (smt (verit, best) DTNode.prems(1-3) dt_trie.distinct(1) dt_trie.sel(2) fmdom'I fmdom'_notI list.sel(1) local.Cons subdt_trie_at_path.simps to_set_sound_from)
    next
      case (Some tr2)
      then have \<open>tr2 \<in> fmran' m \<and> sound_storage_from_position tr2 (p @ [s])\<close>
        by (metis DTNode.prems(1) dt_trie.distinct(1) dt_trie.sel(2) fmdom'I fmran'I option.sel sound_storage_from_position.simps)
      moreover have \<open>t \<in> to_set tr2\<close>
        by (smt (verit, best) DTNode.prems(1-3) Some dt_trie.sel(2) list.distinct(1) list.sel(1) local.Cons option.sel subdt_toset subdt_trie_at_path.simps to_set_sound_from)
      ultimately show ?thesis
        using DTNode.IH [of tr2 \<open>p @ [s]\<close> ss]
        by (simp add: DTNode.prems(3) Some local.Cons)
    qed
  qed
qed

theorem retrieve_variants_spec: \<open>sound_storage tr \<Longrightarrow> retrieve_variants_aux tr (preorder_string t) = {t2. t2 \<in> to_set tr \<and> linear_variant t2 t}\<close>
proof -
  assume h: \<open>sound_storage tr\<close>
  show \<open>retrieve_variants_aux tr (preorder_string t) = {t2. t2 \<in> to_set tr \<and> linear_variant t2 t}\<close>
  proof
    show \<open>retrieve_variants_aux tr (preorder_string t) \<subseteq> {t2 \<in> to_set tr. linear_variant t2 t}\<close>
      by (metis (no_types, lifting) append_Nil h mem_Collect_eq retrieve_variants_aux_in_set retrieve_variants_aux_sound same_preorder_string_linear_variant
          sound_storage_from_empty_position subsetI)
  next
    show \<open>{t2 \<in> to_set tr. linear_variant t2 t} \<subseteq> retrieve_variants_aux tr (preorder_string t)\<close>
      using h linear_variant_same_preorder_string retrieve_variants_aux_complete sound_storage_from_empty_position by fastforce
  qed
qed
  
lemma retrieve_generalizations_in_set: 
  assumes \<open>e \<in> retrieve_generalizations_aux tr t ep\<close>
    shows \<open>e \<in> to_set tr\<close>
  using assms
proof (induction tr arbitrary: ep)
  case (DTLeaf ts)
  then show ?case  
    by (metis empty_iff option.exhaust_sel retrieve_generalizations_aux.simps(1,2) to_set.simps(1))
next
  case (DTNode m)
  then show ?case
  proof (cases ep)
    case None
    then show ?thesis 
      using DTNode.prems by force
  next
    case (Some p)
    then show ?thesis 
      by (smt (verit, del_insts) DTNode.IH DTNode.prems UN_I UnE empty_iff fmran'I option.case_eq_if option.collapse retrieve_generalizations_aux.simps(4) to_set.simps(2))
  qed
qed


lemma retrieve_generalizations_sound_aux:
  assumes \<open>sound_storage_from_position tr s1\<close>
      and \<open>preorder_string t = s2 @ s3\<close>
      and \<open>preorder_string_upto t ep s2\<close>
      and \<open>x \<in> retrieve_generalizations_aux tr t ep\<close>
      and \<open>s1 @ s3 \<in> linear_generalization_preorder_strings t\<close>
    shows \<open>preorder_string x \<in> linear_generalization_preorder_strings t\<close>
  using assms
proof (induction tr arbitrary: ep s1 s2 s3)
  case (DTLeaf ts)
  then have \<open>ep = None\<close>
    by (metis empty_iff option.exhaust retrieve_generalizations_aux.simps(2))
  then have \<open>s3 = []\<close>
    using DTLeaf.prems(2) DTLeaf.prems(3) preorder_string_upto_None by blast
  moreover from DTLeaf have \<open>preorder_string x = s1\<close>
    by (metis dt_trie.distinct(1) retrieve_generalizations_in_set sound_storage_from_position.cases to_set.simps(1))
  ultimately show ?case
    using DTLeaf.prems(5) by force
next
  case (DTNode m)
  then obtain p where h1: \<open>ep = Some p\<close> by fastforce
  then consider (a) \<open>\<exists>tr2. m $$ Star = Some tr2 \<and> x \<in> retrieve_generalizations_aux tr2 t (after_position t p)\<close>
              | (b) \<open>\<exists>tr2. m $$ (root_symbol (t |_ p)) = Some tr2 \<and> x \<in> retrieve_generalizations_aux tr2 t (next_position t p)\<close>
    by (metis (no_types, lifting) DTNode.prems(4) UnE empty_iff option.case_eq_if option.collapse retrieve_generalizations_aux.simps(4))
  then show ?case
  proof cases
    case a
    then obtain tr2 where h2: \<open>m $$ Star = Some tr2\<close> and h3: \<open>x \<in> retrieve_generalizations_aux tr2 t (after_position t p)\<close> by auto
    then have \<open>sound_storage_from_position tr2 (s1 @ [Star])\<close>
      by (metis DTNode.prems(1) dt_trie.distinct(1) dt_trie.sel(2) fmdom'I option.sel sound_storage_from_position.simps)
    moreover obtain s4 where \<open>preorder_string t = s2 @ preorder_string (t |_ p) @ s4\<close>
      using DTNode.prems(2,3) h1 preorder_string_upto_next_term by blast
    moreover have \<open>preorder_string_upto t (after_position t p) (s2 @ preorder_string (t |_ p))\<close>
      using DTNode.prems(3) h1 preorder_string_upto_after_position by blast
    moreover have \<open>s1 @ [Star] @ s4 \<in> linear_generalization_preorder_strings t\<close> 
      using linear_generalization_star DTNode.prems(2,5) calculation(2) by fastforce
    ultimately show ?thesis
      by (metis DTNode.IH append.assoc fmran'I h2 h3)
  next
    case b
    then obtain tr2 where h2: \<open>m $$ (root_symbol (t |_ p)) = Some tr2\<close> and h3: \<open>x \<in> retrieve_generalizations_aux tr2 t (next_position t p)\<close> by auto
    then have \<open>sound_storage_from_position tr2 (s1 @ [root_symbol (t |_ p)])\<close>
      by (metis DTNode.prems(1) dt_trie.distinct(1) dt_trie.sel(2) fmdom'I option.sel sound_storage_from_position.simps)
    moreover have \<open>preorder_string t = (s2 @ [root_symbol (t |_ p)]) @ tl s3\<close>
      using DTNode.prems(2,3) h1 preorder_string_upto_next_symbol preorder_string_upto.intros(2) preorder_string_upto_None by fastforce
    moreover have \<open>preorder_string_upto t (next_position t p) (s2 @ [root_symbol (t |_ p)])\<close>
      using DTNode.prems(3) h1 preorder_string_upto.intros(2) by blast
    ultimately show ?thesis
      by (smt (verit, best) DTNode.IH DTNode.prems(2,5) append_assoc fmran'I h2 h3 same_append_eq)
  qed
qed

lemma trie_element_symbol_at_position:
  assumes \<open>sound_storage_from_position (DTNode m) s1\<close>
      and \<open>m $$ s = Some tr\<close>
      and \<open>x \<in> to_set tr\<close>
      and \<open>preorder_string_upto x (Some p) s1\<close>
    shows \<open>root_symbol (x |_ p) = s\<close>
proof -
  obtain ts s2 where \<open>x \<in> ts\<close>
                 and \<open>subdt_trie_at_path tr s2 (DTLeaf ts)\<close>
    by (meson assms(3) insertI1 to_set_path)
  then have \<open>preorder_string x = s1 @ s # s2\<close>
    by (metis assms(1,2) insert_Diff sound_storage_from_position_alt_def subdt_trie_at_path_step)
  then show ?thesis
    using assms(4) preorder_string_upto_next_symbol by auto
qed


lemma linear_generalization_non_var_same_symbol:
  assumes \<open>linear_generalization x t\<close>
      and \<open>root_symbol (x |_ p) = F f n\<close>
      and \<open>p \<in> poss x\<close>
    shows \<open>root_symbol (t |_ p) = F f n\<close>
  using assms
  unfolding linear_generalization_def
  by (induction arbitrary: p f n; force)

lemma linear_generalization_after_position:
  assumes \<open>linear_generalization t1 t2\<close>
      and \<open>p \<in> poss t1\<close>
    shows \<open>after_position t1 p = after_position t2 p\<close>
  using assms
proof (induction p rule: rev_induct)
  case Nil
  then show ?case by auto
next
  case (snoc i ps)
  then obtain f f_args where \<open>t1 |_ ps = Fun f f_args\<close>
    using fun_poss_append_poss fun_poss_fun_conv by blast
  then show ?case
    by (smt (verit, best) snoc after_position.elims append_is_Nil_conv butlast_snoc linear_generalization_non_var_same_symbol poss_append_poss root_symbol.simps(2) root_symbol_arity)
qed

lemma retrieve_generalizations_complete_aux:
  assumes \<open>sound_storage_from_position tr s1\<close>
      and \<open>preorder_string x = s1 @ s2\<close>
      and \<open>preorder_string_upto x ep s1\<close>
      and \<open>s1 @ s2 \<in> linear_generalization_preorder_strings t\<close>
      and \<open>x \<in> to_set tr\<close>
    shows \<open>x \<in> retrieve_generalizations_aux tr t ep\<close>
  using assms
proof (induction tr arbitrary: ep s1 s2)
  case (DTLeaf ts)
  then show ?case
    by (metis Nil_is_append_conv non_empty_preorder_string option.exhaust preorder_string_upto_next_term retrieve_generalizations_aux.simps(1) retrieve_variants_aux.simps(1) retrieve_variants_aux_sound to_set.simps(1))
next
  case (DTNode m)
  then obtain p where h0: \<open>ep = Some p\<close>
    by (metis append.right_neutral empty_iff option.exhaust preorder_string_upto_None retrieve_variants_aux.simps(3)
        retrieve_variants_aux_complete)
  then have h1: \<open>p \<in> poss x\<close> using DTNode.prems(3) preorder_string_upto_poss by auto
  from DTNode obtain s tr2 where h2: \<open>m $$ s = Some tr2 \<and> x \<in> to_set tr2\<close> by auto
  then have h3: \<open>sound_storage_from_position tr2 (s1 @ [s])\<close>
    by (metis DTNode.prems(1) dt_trie.distinct(1) dt_trie.sel(2) fmdom'I option.sel sound_storage_from_position.simps)
  then have h4: \<open>root_symbol (x |_ p) = s\<close>
      using DTNode.prems(1,3) h0 h2 trie_element_symbol_at_position by blast
  show ?case
  proof (cases s)
    case Star
    then have \<open>after_position t p = next_position x p\<close>
      by (metis assms(2,4) h1 h4 linear_generalization_def linear_generalization_preorder_strings_sound arity.simps(1) assms(2,4) linear_generalization_after_position next_position.simps root_symbol.simps(1) root_symbol_arity)
    then have \<open>preorder_string_upto x (after_position t p) (s1 @ [Star])\<close>
      by (metis DTNode.prems(3) Star h0 h4 preorder_string_upto.intros(2))
    moreover have \<open>s1 @ [Star] @ tl s2 \<in> linear_generalization_preorder_strings t\<close>
      by (metis DTNode.prems(2,3) Star append_Cons append_Nil assms(2,4) h0 h4 preorder_string_upto_next_symbol)
    ultimately have \<open>x \<in> retrieve_generalizations_aux tr2 t (after_position t p)\<close>
      using DTNode Star fmran'I h0 h2 h3 h4 preorder_string_upto_next_symbol by fastforce
    then show ?thesis
      using Star h0 h2 by force
  next
    case (F f n)
    then have \<open>next_position t p = next_position x p\<close>
      by (metis DTNode.prems(2,4) h1 h4 linear_generalization_def linear_generalization_preorder_strings_sound linear_generalization_after_position linear_generalization_non_var_same_symbol next_position.simps root_symbol_arity)
    then have \<open>x \<in> retrieve_generalizations_aux tr2 t (next_position t p)\<close>
      using DTNode assms(2,4) fmlookup_ran'_iff h0 h2 h3 h4 preorder_string_upto.intros(2) preorder_string_upto_next_symbol by fastforce
    moreover have \<open>root_symbol (t |_ p) = s\<close> 
      by (metis assms(2,4) h1 h4 linear_generalization_non_var_same_symbol F linear_generalization_def linear_generalization_preorder_strings_sound)
    ultimately show ?thesis
      by (simp add: h0 h2)
  qed
qed

theorem retrieve_generalizations_spec: \<open>sound_storage tr \<Longrightarrow> retrieve_generalizations_aux tr t (Some []) = {t2. t2 \<in> to_set tr \<and> linear_generalization t2 t}\<close>
proof -
  assume h: \<open>sound_storage tr\<close>
  show \<open>retrieve_generalizations_aux tr t (Some []) = {t2. t2 \<in> to_set tr \<and> linear_generalization t2 t}\<close>
  proof
    show \<open>retrieve_generalizations_aux tr t (Some []) \<subseteq> {t2 \<in> to_set tr. linear_generalization t2 t}\<close>
      by (smt (verit, best) Ball_Collect append.left_neutral h linear_generalization_def linear_generalization_preorder_strings_complete linear_generalization_preorder_strings_sound linear_instance_refl preorder_string_upto.intros(1) retrieve_generalizations_in_set retrieve_generalizations_sound_aux sound_storage_from_empty_position)
  next
    show \<open>{t2 \<in> to_set tr. linear_generalization t2 t} \<subseteq> retrieve_generalizations_aux tr t (Some [])\<close>
      using h linear_generalization_def linear_generalization_preorder_strings_complete preorder_string_upto.intros(1) retrieve_generalizations_complete_aux sound_storage_from_empty_position by fastforce
  qed
qed

subsection \<open>Index type and main theorems\<close>

typedef ('f, 'v) discrimination_tree =
  \<open>{ t :: ('f, 'v) dt_trie. sound_storage t \<and> minimal_storage t }\<close>
  by (rule exI [of _ \<open>empty_dt_trie\<close>]) auto

setup_lifting type_definition_discrimination_tree

lift_definition discrimination_tree_to_set :: \<open>('f, 'v) discrimination_tree \<Rightarrow> ('f, 'v) term set\<close> is to_set .

lift_definition discrimination_tree_insert :: \<open>('f, 'v) discrimination_tree \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) discrimination_tree\<close> is \<open>\<lambda>tr t. insert_aux tr (preorder_string t) t\<close>
  by (simp add: insert_aux_preserves_minimal insert_aux_preserves_sound sound_storage_from_empty_position)

theorem discrimination_tree_insert_spec: \<open>discrimination_tree_to_set (discrimination_tree_insert tr t) = insert t (discrimination_tree_to_set tr)\<close>
  using insert_spec
  by (metis Rep_discrimination_tree discrimination_tree_insert.rep_eq discrimination_tree_to_set.rep_eq mem_Collect_eq)

lift_definition discrimination_tree_remove :: \<open>('f, 'v) discrimination_tree \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) discrimination_tree\<close> is \<open>\<lambda>tr t. case remove_aux tr (preorder_string t) t of
                                                                                                                                           None \<Rightarrow> empty_dt_trie
                                                                                                                                         | Some tr \<Rightarrow> tr\<close>
  by (metis (no_types, lifting) empty_trie_minimal option.case_eq_if option.exhaust_sel remove_aux_empty_trie remove_aux_preserves_minimal
      remove_aux_preserves_sound sound_storage_empty_trie sound_storage_from_empty_position)

theorem discrimination_tree_remove_spec: \<open>discrimination_tree_to_set (discrimination_tree_remove dtr t) = discrimination_tree_to_set dtr - {t}\<close>
proof (cases \<open>remove_aux (Rep_discrimination_tree dtr) (preorder_string t) t\<close>)
  case None
  then have \<open>to_set (Rep_discrimination_tree dtr) \<subseteq> { t }\<close>
    by (metis (no_types, lifting) Rep_discrimination_tree append.left_neutral mem_Collect_eq remove_yields_none subdt_trie_at_path_empty)
  moreover have \<open>discrimination_tree_to_set (discrimination_tree_remove dtr t) = {}\<close>
    by (metis None Union_iff all_not_in_conv discrimination_tree_remove.rep_eq discrimination_tree_to_set.rep_eq fmempty_lookup fmlookup_ran'_iff image_iff
        option.distinct(1) option.simps(4) to_set.simps(2))
  ultimately show ?thesis
    by (simp add: discrimination_tree_to_set.rep_eq)
next
  case (Some tr)
  then show ?thesis
    by (metis Domainp.simps cr_discrimination_tree_def discrimination_tree.domain discrimination_tree_remove.rep_eq discrimination_tree_to_set.rep_eq
        option.simps(5) remove_spec)
qed


lift_definition discrimination_tree_retrieve_variants :: \<open>('f, 'v) discrimination_tree \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> is \<open>\<lambda>tr t. retrieve_variants_aux tr (preorder_string t)\<close>.

theorem discrimination_tree_retrieve_variants_spec: \<open>discrimination_tree_retrieve_variants tr t1 = {t2. t2 \<in> discrimination_tree_to_set tr \<and> linear_variant t2 t1}\<close>
  using retrieve_variants_spec
  by (metis (no_types, lifting) Collect_cong Rep_discrimination_tree discrimination_tree_retrieve_variants.rep_eq discrimination_tree_to_set.rep_eq mem_Collect_eq)

lift_definition discrimination_tree_retrieve_generalizations :: \<open>('f, 'v) discrimination_tree \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> is \<open>\<lambda>tr t. retrieve_generalizations_aux tr t (Some [])\<close>.

theorem discrimination_tree_retrieve_generalizations_spec: \<open>discrimination_tree_retrieve_generalizations tr t1 = {t2. t2 \<in> discrimination_tree_to_set tr \<and> linear_generalization t2 t1}\<close>
  using retrieve_generalizations_spec
  by (metis (no_types, lifting) Collect_cong Rep_discrimination_tree discrimination_tree_retrieve_generalizations.rep_eq discrimination_tree_to_set.rep_eq mem_Collect_eq)

end
