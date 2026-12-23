theory Path_Indexing
  imports
    Linear_Unification
    Update_Map_Entries
begin

section \<open>Path indexing\<close>

datatype (plugins del: size) ('f,'v) trie =
  Leaf \<open>('f,'v) term set\<close>
| SymbolNode (children: \<open>('f symbol, (nat, ('f, 'v) trie) fmap) fmap\<close>)
  where
    \<open>children (Leaf ts) = fmempty\<close>

abbreviation empty_trie :: \<open>('f, 'v) trie\<close>
  where \<open>empty_trie \<equiv> SymbolNode fmempty\<close>

function (domintros) trie_depth :: \<open>('f,'v) trie \<Rightarrow> nat\<close> where
  \<open>trie_depth (Leaf ts) = 1\<close>
| \<open>trie_depth (SymbolNode m) = Suc (Max (trie_depth ` \<Union> (fmran' ` (fmran' m))))\<close>
  by pat_completeness auto
termination
proof (intro allI)
  fix x :: \<open>('f ,'v) trie\<close>
  show \<open>trie_depth_dom x\<close>
  proof (induction x)
    case (Leaf ts)
    then show ?case using trie_depth.domintros(1) by blast
  next
    case (SymbolNode m)
    then show ?case using trie_depth.domintros(2) by blast
  qed
qed

instantiation trie :: (type, type) size
begin
definition size_trie where
  size_trie_overloaded_def: \<open>size_trie = Path_Indexing.trie_depth\<close>
instance ..
end

lemma subtrie_size_lt [simp]: \<open>m2 \<in> fmran' m1 \<Longrightarrow> tr \<in> fmran' m2 \<Longrightarrow> size tr < size (SymbolNode m1)\<close>
proof -
  assume \<open>m2 \<in> fmran' m1\<close> and \<open>tr \<in> fmran' m2\<close>
  then have t_elem: \<open>tr \<in> \<Union> (fmran' ` fmran' m1)\<close> by auto
  then show ?thesis unfolding size_trie_overloaded_def using t_elem
    by (simp add: le_imp_less_Suc fmran'_alt_def)
qed

lemma subtrie_size_lt_alt [simp]: \<open>m1 $$ s = Some m2 \<Longrightarrow> i \<in> fmdom' m2 \<Longrightarrow> size (m2 $$! i) < size (SymbolNode m1)\<close>
  by (metis fmdom'_notI fmran'I option.collapse subtrie_size_lt)

text \<open>The collection of all terms in the leaves of the trie.\<close>

fun to_set :: \<open>('f,'v) trie \<Rightarrow> ('f,'v) term set\<close> where
  \<open>to_set (Leaf ts) = ts\<close>
| \<open>to_set (SymbolNode m) = \<Union> (to_set ` \<Union> (fmran' ` (fmran' m)))\<close>

lemma entry_to_set: \<open>m1 $$ s = Some m2 \<Longrightarrow>
                     m2 $$ i = Some tr \<Longrightarrow>
                     t \<in> to_set tr \<Longrightarrow>
                     t \<in> to_set (SymbolNode m1)\<close>
  by (metis (no_types, opaque_lifting) UN_I fmran'I to_set.simps(2))

lemma to_set_exists_entry: \<open>t \<in> to_set (SymbolNode m) \<Longrightarrow>
                            (\<exists>s i m2 tr. m $$ s = Some m2 \<and> m2 $$ i = Some tr \<and> t \<in> to_set tr)\<close> by fastforce

subsection \<open>Preliminaries: paths and subtries\<close>

type_synonym 'f tpath = \<open>('f symbol \<times> nat) list\<close>

inductive subtrie_at_path :: \<open>('f,'v) trie \<Rightarrow> 'f tpath \<Rightarrow> ('f,'v) trie \<Rightarrow> bool\<close> where
  subtrie_at_path_empty: \<open>subtrie_at_path tr [] tr\<close>
| subtrie_at_path_step: \<open>m1 $$ s = Some m2 \<Longrightarrow> m2 $$ i = Some tr1 \<Longrightarrow> subtrie_at_path tr1 ps tr2 \<Longrightarrow> subtrie_at_path (SymbolNode m1) ((s, i) # ps) tr2\<close>

lemma subtrie_inj:
  assumes \<open>subtrie_at_path tr1 p tr2\<close>
      and \<open>subtrie_at_path tr1 p tr3\<close>
    shows \<open>tr2 = tr3\<close>
  using assms by (induct rule: subtrie_at_path.induct) (auto elim: subtrie_at_path.cases)

lemma fmran_empty' [simp]: \<open>fmran' {$$} = {}\<close>
  by (simp add: fmran'_alt_def)

lemma subtrie_at_nil [simp]: \<open>\<not> subtrie_at_path (SymbolNode m) [] (Leaf ts)\<close>
  using subtrie_at_path_empty subtrie_inj by blast

lemma subtrie_cons: \<open>subtrie_at_path (SymbolNode m) ((s, i) # p) (Leaf ts) \<Longrightarrow> \<exists>a m2. m $$ s = Some a \<and> a $$ i = Some m2 \<and> subtrie_at_path m2 p (Leaf ts)\<close>
  using subtrie_at_path.cases by fastforce

lemma subtrie_to_set:
  assumes \<open>subtrie_at_path tr p (Leaf (insert t ts))\<close>
    shows \<open>t \<in> to_set tr\<close>
  using assms
proof (induction tr arbitrary: p)
  case (Leaf ts)
  then show ?case
    using subtrie_at_path.cases by auto 
next
  case (SymbolNode m)
  then show ?case 
  proof (cases p)
    case Nil
    then show ?thesis
      using SymbolNode.prems subtrie_at_path_empty subtrie_inj by blast 
  next
    case (Cons a ps)    
    obtain s i where \<open>a = (s, i)\<close>
      by (metis prod.exhaust)
    then obtain m2 tr2 where h1: \<open>m $$ s = Some m2\<close>
                         and h2: \<open>m2 $$ i = Some tr2\<close>
                         and h3: \<open>subtrie_at_path tr2 ps (Leaf (insert t ts))\<close>
      using SymbolNode Cons subtrie_cons by blast
    then have \<open>t \<in> to_set tr2\<close>
      by (meson SymbolNode.IH fmran'I)
    then show ?thesis
      using h1 h2  by (metis (no_types, lifting) UN_I fmran'I to_set.simps(2))
  qed
qed

lemma elim_sub:
  assumes \<open>subtrie_at_path (SymbolNode m) ((s, i) # p) (Leaf (insert t ts))\<close>
      and \<open>m $$ s = Some m2\<close>
      and \<open>m2 $$ i = Some tr\<close> 
    shows \<open>subtrie_at_path tr p (Leaf (insert t ts))\<close> 
  using assms subtrie_at_path.cases by fastforce

lemma subtrie_entry_to_set: \<open>subtrie_at_path (SymbolNode m1) ((s, i) # p) (Leaf (insert t ts)) \<Longrightarrow>
    m1 $$ s = Some m2 \<Longrightarrow> m2 $$ i = Some tr \<Longrightarrow> t \<in> to_set tr\<close>
  by (meson elim_sub subtrie_to_set)

inductive_cases subtrie_at_path_cases: \<open>subtrie_at_path tr1 p tr2\<close>
declare subtrie_at_path_cases [elim!]

lemma subtrie_string_1:
  assumes \<open>subtrie_at_path (SymbolNode {s $$:= {i $$:= Leaf ts1}}) [(s, i)] (Leaf ts2)\<close>
    shows \<open>ts1 = ts2\<close>
  using assms subtrie_at_path.cases subtrie_cons
  by force

lemma subtrie_string_2:
  assumes \<open>subtrie_at_path (SymbolNode {s $$:= m}) ((s2, i) # p) (Leaf ts)\<close>
    shows \<open>s2 = s\<close>
  using assms
  by (metis fmempty_lookup fmupd_lookup option.distinct(1) subtrie_cons)

lemma subtrie_string_3: 
  assumes \<open>subtrie_at_path (SymbolNode {s $$:= m}) ((s2, i) # p) (Leaf ts)\<close>
    shows \<open>i \<in> fmdom' m\<close>
  using assms
  by (metis fmdom'I fmupd_lookup option.sel subtrie_cons subtrie_string_2)

lemma subtrie_string_4:
  assumes \<open>subtrie_at_path (SymbolNode {s $$:= {i $$:= Leaf ts1}}) ps (Leaf ts2)\<close>
    shows \<open>ps = [(s, i)]\<close>
proof (cases ps)
  case Nil
  then show ?thesis
    using assms by blast
next
  case (Cons p ps2)
  then obtain s1 j where h1: \<open>p = (s1, j)\<close> by (cases p, blast)
  then show ?thesis
  proof -
    have \<open>ps2 = []\<close>
      using assms Cons h1    
      by (metis fmempty_lookup fmran'I fmran_empty' singletonD subtrie_cons subtrie_at_path_cases trie.distinct(1) update_entry_ran)
    moreover have t1: \<open>s1 = s\<close> 
      by (metis assms h1 local.Cons subtrie_string_2) 
    moreover have \<open>j = i\<close> 
      by (metis fmempty_lookup fmupd_lookup assms h1 local.Cons option.distinct(1) option.sel subtrie_cons)
    ultimately show ?thesis
      using h1 local.Cons by force
  qed
qed

lemma subtrie_at_path_fmdrop_subset [simp]:
  \<open>subtrie_at_path (SymbolNode (fmdrop k m)) (p # ps) tr \<Longrightarrow> subtrie_at_path (SymbolNode m) (p # ps) tr\<close>
proof -
  assume h: \<open>subtrie_at_path (SymbolNode (fmdrop k m)) (p # ps) tr\<close>
  show ?thesis
  proof (cases \<open>m $$ k\<close>)
    case None
    then show ?thesis
      using h by (metis fmdom'_notI fmdrop_idle')
  next
    case (Some v)
    then obtain s m2 i tr1 where \<open>p = (s, i)
                                \<and> fmdrop k m $$ s = Some m2
                                \<and> m2 $$ i = Some tr1
                                \<and> subtrie_at_path tr1 ps tr\<close>
      using h subtrie_at_path.simps [of \<open>SymbolNode (fmdrop k m)\<close> \<open>p # ps\<close> tr]
      by (metis list.distinct(1) list.inject trie.inject(2))
    then show ?thesis
      using fmlookup_drop [of k m s]
      by (metis option.distinct(1) subtrie_at_path_step)
  qed
qed

inductive path_of_term :: \<open>('f,'v) term \<Rightarrow>'f tpath \<Rightarrow> bool\<close> where
  path_of_term_var: \<open>path_of_term (Var x) [(Star, 0)]\<close>
| path_of_term_const: \<open>path_of_term (Fun f []) [(F f 0, 0)]\<close>
| path_of_term_func: \<open>f_args \<noteq> [] \<Longrightarrow> i < length f_args \<Longrightarrow> path_of_term (f_args ! i) p \<Longrightarrow> path_of_term (Fun f f_args) ((F f (length f_args), i) # p)\<close>

lemma path_of_term_nil [simp]: \<open>\<not> path_of_term t []\<close>
  using path_of_term.cases by blast

lemma last_path_term:
  assumes \<open>path_of_term t p\<close>
    shows \<open>last p = (Star, 0) \<or> (\<exists>f. last p = (F f 0, 0))\<close>
  using assms by (induct rule: path_of_term.induct) (auto intro: path_of_term.cases)

lemma path_var: \<open>path_of_term (Var x) p \<longleftrightarrow> p = [(Star, 0)]\<close>
  using path_of_term.simps path_of_term_var by fast

lemma path_const: \<open>path_of_term (Fun f []) p \<longleftrightarrow> p = [(F f 0, 0)]\<close>
  using path_of_term.simps [of \<open>Fun f []\<close>] path_of_term_const by auto

lemma path_func: 
  assumes \<open>path_of_term (Fun f (a # f_args)) ps\<close>
  shows \<open>\<exists>i ps1. ps = (F f (length (a # f_args)), i) # ps1 \<and>
    i < length (a # f_args) \<and> path_of_term ((a # f_args) ! i) ps1\<close>
  using assms path_of_term.simps [of \<open>Fun f (a # f_args)\<close> ps] by blast

lemma path_of_term_element:
  \<open>n \<noteq> 0 \<Longrightarrow> path_of_term t (ps1 @ (F f n, i) # ps2) \<Longrightarrow> i < n \<and> ps2 \<noteq> []\<close>
proof (induction ps1 arbitrary: t f n i)
  case Nil
  then show ?case using path_of_term.simps [of t] by force
next
  case (Cons p ps1')
  then obtain t2 :: \<open>('a, 'b) term\<close> where \<open>path_of_term t2 (ps1' @ (F f n, i) # ps2)\<close>
    using path_of_term.simps [of t \<open>(p # ps1') @ (F f n, i) # ps2\<close>] by auto
  then show ?case
    using Cons.IH Cons.prems(1) by presburger
qed

inductive subterm_at_path :: \<open>('f,'v) term \<Rightarrow>'f tpath \<Rightarrow> ('f,'v) term \<Rightarrow> bool\<close> where
  subterm_at_path_empty: \<open>subterm_at_path t [] t\<close>
| subterm_at_path_step:  \<open>i < length f_args \<Longrightarrow> f_args \<noteq> [] \<Longrightarrow> subterm_at_path (f_args ! i) ps t \<Longrightarrow> subterm_at_path (Fun f f_args) ((F f (length f_args), i) # ps) t\<close>

lemma subterm_inj: 
  assumes \<open>subterm_at_path tr p t1\<close>
      and \<open>subterm_at_path tr p t2\<close>
    shows \<open>t1 = t2\<close> 
  using assms by (induction rule: subterm_at_path.induct) (auto elim: subterm_at_path.cases)

lemma subterm_at_path_path_of_term:
  assumes \<open>subterm_at_path t p t2\<close> 
      and \<open>path_of_term t2 p2\<close>
    shows \<open>path_of_term t (p @ p2)\<close> 
  using assms by (induction rule: subterm_at_path.induct) (auto intro: path_of_term_func)

lemma path_of_subterm: 
  assumes \<open>subterm_at_path t p t2\<close>
      and \<open>path_of_term t (p @ p2)\<close>
    shows \<open>path_of_term t2 p2\<close> 
  using assms by (induction rule: subterm_at_path.induct) (auto intro: path_of_term.cases)

lemma var_is_subterm_at_last: 
  assumes \<open>path_of_term t (p @ [(Star, 0)])\<close>
  obtains x where \<open>subterm_at_path t p (Var x)\<close>
  using assms
proof (induct t arbitrary: p)
  case (Var x)
  then have h0: \<open>p = []\<close>
    by (simp add: path_var)
  then have \<open>subterm_at_path (Var x) [] (Var x)\<close>
    by (simp add: subterm_at_path_empty) 
  then show ?case
    using Var.prems(1) h0 by blast
next
  case (Fun f f_args)
  then show ?case
  proof (cases f_args)
    case Nil
    then have \<open>\<not>path_of_term (Fun f []) (p @ [(Star, 0)])\<close>
      by (simp add: path_const)
    then show ?thesis
      using Fun.prems local.Nil by blast
  next
    case c1: (Cons t ts)
    then show ?thesis
    proof (cases p)
      case Nil
      then have \<open>path_of_term (Fun f (t # ts)) [(Star, 0)]\<close>
        using Fun c1 by force
      then show ?thesis
        using path_func by fastforce
    next
      case c2: (Cons c cl)
      then have h1 : \<open>path_of_term (Fun f (t # ts)) (c # cl @ [(Star, 0)])\<close>
        using Fun.prems c1 by auto
      then show ?thesis using c1 c2 subterm_at_path_step path_func Fun.hyps  
        by (smt (verit) Fun.prems(1) list.distinct(1) list.sel(1) list.sel(3) nth_mem path_of_term.simps term.sel(4))
    qed
  qed
qed

lemma end_path_const:
  assumes \<open>path_of_term t (p @ (F f 0, i) # q)\<close>
    shows \<open>i = 0 \<and> q = []\<close>
  using assms
proof (induct p arbitrary: t )
  case Nil
  then show ?case 
    using Pair_inject path_of_term.cases by force
next
  case (Cons _ _)
  then show ?case 
    by (smt (verit, del_insts) Nil_is_append_conv append_Cons list.distinct(1) list.inject path_of_term.simps)
qed

lemma end_path_var:
  assumes \<open>path_of_term t (p @ (Star, i) # q)\<close>
    shows \<open>i = 0 \<and> q = []\<close>
  using assms proof (induct p arbitrary: t )
  case Nil
  then show ?case 
    using Pair_inject path_of_term.cases by force
next
  case (Cons _ _)
  then show ?case 
    by (smt (verit, del_insts) Nil_is_append_conv append_Cons list.distinct(1) list.inject path_of_term.simps)
qed

lemma fun_is_subterm_at_last:
  assumes \<open>path_of_term t (p1 @ (F f n, i) # p2)\<close>
    shows \<open>\<exists>f_args. subterm_at_path t p1 (Fun f f_args) \<and> n = length f_args\<close> 
  using assms
proof (induction p1 arbitrary: t)
  case Nil
  then show ?case 
    by (smt (verit) Pair_inject list.size(3) nth_Cons_0 path_of_term.cases self_append_conv2 subterm_at_path_empty symbol.distinct(1) symbol.inject) 
next
  case (Cons _ _)
  then show ?case 
    by (smt (verit, ccfv_SIG) Nil_is_append_conv append_Cons list.distinct(1) list.inject path_of_term.simps subterm_at_path_step)
qed

lemma sub_path_not_path:
  assumes \<open>subterm_at_path t1 p t2\<close>
    shows \<open>\<not> path_of_term t3 p\<close>
  using assms
proof (induction p arbitrary: t3 t1)
  case Nil
  then show ?case  by simp
next
  case (Cons a ps)
  then show ?case
  proof (cases a)
    case (Pair s i)
    then show ?thesis  
      by (smt (verit, ccfv_SIG) Cons Pair_inject gr_implies_not0 list.distinct(1) list.sel(1,3) path_of_term.simps subterm_at_path.simps symbol.simps(1) symbol.simps(3))  
  qed
qed

lemma exists_path: \<open>\<exists>p. path_of_term t p\<close>
proof (induction t)
  case (Var x)
  then show ?case
    using path_of_term_var by force 
next
  case (Fun f f_args)
  then show ?case
    by (metis length_greater_0_conv nth_mem path_of_term_const path_of_term_func) 
qed

lemma subsubterm_at_path: 
  assumes \<open>subterm_at_path t p (Fun f f_args)\<close> 
      and \<open>i < (length f_args)\<close>
    shows \<open>subterm_at_path t (p @ [(F f (length f_args), i)]) (f_args ! i)\<close>
  using assms
proof (induction p arbitrary: t)
  case Nil
  then show ?case
    by (metis append.left_neutral less_zeroE list.size(3) subterm_at_path_empty subterm_at_path_step subterm_inj) 
next
  case (Cons _ _)
  then show ?case 
    by (smt (verit, ccfv_threshold) append_Cons list.distinct(1) list.sel(3) subterm_at_path.simps)
qed

declare subtrie_at_path_cases [rule del]

lemma exists_leaf:
  assumes \<open>t \<in> to_set tr\<close>
    shows \<open>\<exists>ts p. subtrie_at_path tr p (Leaf (insert t ts))\<close>
  using assms
proof (induct tr)
  case (Leaf ts)
  then show ?case
    by (metis insert_absorb subtrie_at_path_empty to_set.simps(1)) 
next
  case (SymbolNode m) then show ?case 
    by (fastforce  intro: subtrie_at_path_step  )
qed

subsection \<open>Invariants\<close>

text \<open>The structure of the trie (number and nature of children for each SymbolNode) is consistent with the symbols\<close>

inductive well_structured :: \<open>('f, 'v) trie \<Rightarrow> bool\<close>
  and well_structured_map_entry :: \<open>'f symbol \<Rightarrow> (nat, ('f, 'v) trie) fmap \<Rightarrow> bool\<close>
  where
    ws_node: \<open>(\<forall>s. s \<in> fmdom' m \<longrightarrow> well_structured_map_entry s (m $$! s)) \<Longrightarrow> well_structured (SymbolNode m)\<close>
  | wsme_var: \<open>fmdom' m = {0} \<Longrightarrow> m $$ 0 = Some (Leaf ts) \<Longrightarrow> well_structured_map_entry Star m\<close>
  | wsme_const: \<open>fmdom' m = {0} \<Longrightarrow> m $$ 0 = Some (Leaf ts) \<Longrightarrow> well_structured_map_entry (F f 0) m\<close>
  | wsme_func: \<open>n \<noteq> 0 \<Longrightarrow> fmdom' m = {..<n} \<Longrightarrow> (\<forall>t. t \<in> fmran' m \<longrightarrow> well_structured t) \<Longrightarrow> well_structured_map_entry (F f n) m\<close>

lemma ws_dom_var: 
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>m $$ Star = Some m2\<close>
  obtains ts where \<open>fmdom' m2 = {0} \<and> m2 $$ 0 = Some (Leaf ts)\<close>
  by (metis assms(1,2) fmdom'I option.sel symbol.distinct(1) trie.sel(3) well_structured.simps well_structured_map_entry.simps)

lemma ws_dom_const: 
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>m $$ F f 0 = Some m2\<close>
  obtains ts where \<open>fmdom' m2 = {0} \<and> m2 $$ 0 = Some (Leaf ts)\<close>
  by (metis assms(1,2) fmdom'I option.sel symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.simps)

lemma ws_dom_fun: 
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>m $$ F f n = Some a\<close>
      and \<open>i < n\<close>
    shows \<open>i \<in> fmdom' a\<close>
proof -
  from assms(1) have h: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow> well_structured_map_entry s (m $$! s)\<close>
    using well_structured.cases by auto
  from assms(2) have \<open>F f n \<in> fmdom' m\<close>
    by (simp add: fmdom'I)
  then have \<open>well_structured_map_entry (F f n) a\<close>
    using assms(2) h by (metis option.sel)
  thus ?thesis
    using assms(3) well_structured_map_entry.cases by fastforce 
qed

lemma ws_dom_fun2: 
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>m $$ F f (Suc n) = Some a\<close>
      and \<open>i \<in> fmdom' a\<close>
    shows \<open>i < Suc n\<close>
proof -
  from assms(1) have h: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow> well_structured_map_entry s (m $$! s)\<close>
    using well_structured.cases by auto
  from assms(2) have \<open>F f (Suc n) \<in> fmdom' m\<close>
    by (simp add: fmdom'I)
  then have \<open>well_structured_map_entry (F f (Suc n)) a\<close>
    using assms(2) h by (metis option.sel)
  thus ?thesis
    using assms(3) well_structured_map_entry.cases by auto
qed

lemma ws_subtree:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>m $$ F f n = Some m2\<close>
      and \<open>m2 $$ i = Some tr\<close>
      and \<open>n > 0\<close>
    shows \<open>well_structured tr\<close>
proof -
  from assms(1,2) have \<open>well_structured_map_entry (F f n) (m $$! (F f n))\<close>
    by (metis well_structured.cases trie.inject(2) fmdom'I)
  then show ?thesis
    by (metis assms(2,3,4) option.sel fmran'I symbol.inject fmlookup_dom'_iff well_structured_map_entry.cases symbol.simps(3) not_less0)
qed

lemma key_map_entry:
  assumes \<open>well_structured (SymbolNode m)\<close> 
      and \<open>m $$ F f n = Some m2\<close>
      and \<open>n \<noteq> 0\<close>
      and \<open>i \<in> fmdom' m2\<close>
    shows \<open>i < n\<close>
proof-
  have \<open>F f n \<in> fmdom' m\<close>
    by (simp add: assms(2) fmdom'I) 
  then have \<open>well_structured_map_entry (F f n) (m $$! (F f n))\<close>
    using assms(1) well_structured.cases by auto
  then have \<open>fmdom' m2 = {..<n} \<and> (\<forall>t. t \<in> fmran' m2 \<longrightarrow> well_structured t)\<close>
    by (simp add: assms(2) assms(3) well_structured_map_entry.simps)
  then show ?thesis
    using assms(4) by blast
qed

lemma key_map_entry_simp:
  assumes \<open>well_structured (SymbolNode m)\<close> 
      and \<open>m $$ F f n = Some m2\<close>
      and \<open>n \<noteq> 0\<close>
    shows \<open>i \<in> fmdom' m2 \<longleftrightarrow> i < n\<close>
  using assms key_map_entry ws_dom_fun by meson

lemma ws_fmdom': 
  assumes \<open>well_structured (SymbolNode m)\<close>
     and \<open>m $$ F f (length f_args) = Some m2\<close>
     and \<open>f_args \<noteq> []\<close>
   shows \<open>fmdom' m2 = {..<length f_args}\<close>
  using assms
  by (metis fmdom'I length_0_conv option.sel symbol.distinct(1) symbol.inject trie.inject(2) well_structured.cases well_structured_map_entry.cases)

lemma well_structured_drop [simp]:
  \<open>well_structured (SymbolNode m) \<Longrightarrow> well_structured (SymbolNode (fmdrop s m))\<close>
  by (metis Diff_iff fmdom'_drop fmdom'_notI fmlookup_drop trie.sel(3) well_structured.cases ws_node)

lemma well_structured_split:
  \<open>well_structured (SymbolNode m) \<Longrightarrow>
   well_structured (SymbolNode {s $$:= m2}) \<Longrightarrow>
   well_structured (SymbolNode (m(s $$:= m2)))\<close>
  by (metis fmdom'_fmupd fmupd_lookup insert_iff trie.sel(3) well_structured.cases ws_node)

text \<open>A term is stored in a leaf only if that leaf is located on a path of the term\<close>

definition sound_storage :: \<open>('f, 'v) trie \<Rightarrow> bool\<close> where
  \<open>sound_storage tr = (\<forall>t p s. subtrie_at_path tr p (Leaf (insert t s)) \<longrightarrow> path_of_term t p)\<close>

text \<open>A term stored in the trie must appear in all the leaves located on paths of that term\<close>

definition complete_storage :: \<open>('f, 'v) trie \<Rightarrow> bool\<close> where
  \<open>complete_storage tr = (\<forall>t\<in>to_set tr. \<forall>p. path_of_term t p \<longrightarrow> (\<exists>s. subtrie_at_path tr p (Leaf (insert t s))))\<close>

text \<open>The trie contains no empty subtries\<close>

inductive minimal_storage :: \<open> ('f,'v) trie \<Rightarrow> bool\<close> where
  minimal_storage_leaf: \<open>ts \<noteq> {} \<Longrightarrow> minimal_storage (Leaf ts)\<close>
| minimal_storage_node: \<open>(\<forall>m2 \<in> fmran' m. \<forall>tr \<in> fmran' m2. minimal_storage tr \<and> tr \<noteq> empty_trie) \<Longrightarrow> minimal_storage (SymbolNode m)\<close> 

text \<open>The empty trie satisfies all four invariants\<close>

lemma well_structured_empty_trie [simp]: \<open>well_structured empty_trie\<close>
  by (simp add: ws_node)

lemma sound_empty_trie [simp]: \<open>sound_storage empty_trie\<close>
  using sound_storage_def subtrie_at_path.cases by fastforce

lemma complete_empty_trie [simp]: \<open>complete_storage empty_trie\<close>
  by (simp add: complete_storage_def)

lemma minimal_empty_trie [simp]: \<open>minimal_storage empty_trie\<close>
  by (simp add: minimal_storage_node)

lemma subtrie_at_nil_iff_eq: \<open>subtrie_at_path tr [] str \<Longrightarrow> str = tr\<close>
  using subtrie_at_path.cases by auto

text \<open>complete storage and sound storage must be expressed as inductive invariants.
       For this we must take into account the position of a node within the trie\<close>

definition complete_storage_from_position :: \<open>('f, 'v) trie \<Rightarrow> 'f tpath \<Rightarrow> bool\<close> where
  \<open>complete_storage_from_position tr p = (\<forall>t . t \<in> to_set tr \<longrightarrow> (\<forall>p2. path_of_term t (p @ p2) \<longrightarrow> (\<exists>s. subtrie_at_path tr p2 (Leaf (insert t s)))))\<close>

lemma complete_storage_alt_def: \<open>complete_storage t = complete_storage_from_position t []\<close>
  unfolding complete_storage_def complete_storage_from_position_def by auto

lemma complete_storage_from_position_subtrie:
  assumes \<open>complete_storage_from_position (SymbolNode m1) p\<close>
      and \<open>m1 $$ s = Some m2\<close>
      and \<open>m2 $$ i = Some tr\<close>
    shows \<open>complete_storage_from_position tr (p @ [(s, i)])\<close>
proof -
  have \<open>\<And> t p2. t \<in> to_set tr \<Longrightarrow> path_of_term t (p @ [(s, i)] @ p2) \<Longrightarrow> \<exists>s. subtrie_at_path tr p2 (Leaf (insert t s))\<close>
  proof -
    fix t p2
    assume elem: \<open>t \<in> to_set tr\<close> and path: \<open>path_of_term t (p @ [(s, i)] @ p2)\<close>
    have elem': \<open>t \<in> to_set (SymbolNode m1)\<close>
      by (metis (no_types, opaque_lifting) UN_iff fmlookup_ran'_iff to_set.simps(2) assms(2,3) elem)
    have path': \<open>path_of_term t (p @ [(s, i)] @ p2)\<close> using path by blast
    have \<open>\<exists>ts. subtrie_at_path (SymbolNode m1) ((s, i) # p2) (Leaf (insert t ts))\<close> using assms(1) elem' path' unfolding complete_storage_from_position_def by force
    then show \<open>\<exists>ts. subtrie_at_path tr p2 (Leaf (insert t ts))\<close> using assms(2,3) subtrie_at_path.cases by fastforce
  qed
  then show ?thesis unfolding complete_storage_from_position_def by auto
qed

definition sound_storage_from_position :: \<open>('f, 'v) trie \<Rightarrow> 'f tpath \<Rightarrow> bool\<close> where
  \<open>sound_storage_from_position tr p = (\<forall>t p2 s. subtrie_at_path tr p2 (Leaf (insert t s)) \<longrightarrow> path_of_term t (p @ p2))\<close>

lemma sound_storage_alt_def: \<open>sound_storage t = sound_storage_from_position t []\<close>
  unfolding sound_storage_def sound_storage_from_position_def by auto

lemma sound_storage_from_position_subtrie:
  assumes \<open>sound_storage_from_position (SymbolNode m1) p\<close>
      and \<open>m1 $$ s = Some m2\<close>
      and \<open>m2 $$ i = Some tr\<close>
    shows \<open>sound_storage_from_position tr (p @ [(s, i)])\<close>
  using assms(1,2,3) subtrie_at_path_step unfolding sound_storage_from_position_def 
  by (metis append.assoc append_Cons append_Nil)

lemma non_empty_to_set_subtrie: \<open>to_set tr \<noteq> {} \<Longrightarrow> \<exists>p t s. subtrie_at_path tr p (Leaf (insert t s))\<close>
  by (meson all_not_in_conv exists_leaf)

lemma no_subtrie_in_empty_trie : \<open>\<not> subtrie_at_path empty_trie p (Leaf S)\<close>
  using subtrie_at_path.cases by fastforce

lemma sibling_nodes_subset:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>complete_storage_from_position (SymbolNode m) p\<close>
      and \<open>sound_storage_from_position (SymbolNode m) p\<close>
      and \<open>m $$ F f n = Some m2\<close>
      and \<open>m2 $$ i = Some tr_i\<close>
      and \<open>m2 $$ j = Some tr_j\<close>
    shows \<open>to_set tr_i \<subseteq> to_set tr_j\<close>
proof
  fix t
  assume h0: \<open>t \<in> to_set tr_i\<close>
  then have h0': \<open>t \<in> to_set (SymbolNode m)\<close>
    using assms(4,5) entry_to_set by blast
  show \<open>t \<in> to_set tr_j\<close>
  proof (cases n)
    case 0
    then have \<open>i = 0 \<and> j = 0\<close>
      by (metis assms(1,4,5,6) fmdom'I singletonD ws_dom_const)
    then show ?thesis
      using assms(5,6) h0 by auto
  next
    case (Suc n')
    then have h1: \<open>i < Suc n' \<and> j < Suc n'\<close>
      by (metis assms(1,4,5,6) fmdom'I key_map_entry nat.simps(3))
    have \<open>sound_storage_from_position tr_i (p @ [(F f n, i)])\<close>
      using assms(3,4,5) sound_storage_from_position_subtrie by blast
    then obtain p2 ts where \<open>subtrie_at_path tr_i p2 (Leaf (insert t ts))\<close> and \<open>path_of_term t ((p @ [(F f n, i)]) @ p2)\<close>
      by (metis sound_storage_from_position_def h0 exists_leaf)
    then obtain f_args where h2: \<open>subterm_at_path t p (Fun f f_args) \<and> Suc n' = length f_args\<close>
      by (metis fun_is_subterm_at_last Suc append.assoc append_Cons)
    obtain p3 where \<open>path_of_term (f_args ! j) p3\<close> using h1
      using exists_path by blast
    then have \<open>path_of_term (Fun f f_args) ((F f n, j) # p3)\<close>
      by (metis Suc h2 bot_nat_0.extremum_strict h1 list.size(3) path_of_term_func)
    then have \<open>path_of_term t ((p @ [(F f n, j)]) @ p3)\<close>
      using h2 subterm_at_path_path_of_term by auto
    then obtain ts2 where \<open>subtrie_at_path (SymbolNode m) ((F f n, j) # p3) (Leaf (insert t ts2))\<close>
      using h0' assms(2) unfolding complete_storage_from_position_def by auto
    then show ?thesis
      using assms(4,6) subtrie_entry_to_set by blast
  qed
qed

lemma sibling_nodes_to_set:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>complete_storage_from_position (SymbolNode m) p\<close>
      and \<open>sound_storage_from_position (SymbolNode m) p\<close>
      and \<open>m $$ F f n = Some m2\<close>
      and \<open>m2 $$ i = Some tr_i\<close>
      and \<open>m2 $$ j = Some tr_j\<close>
    shows \<open>to_set tr_i = to_set tr_j\<close>
  using sibling_nodes_subset assms by fastforce

subsection \<open>Term insertion\<close>

fun insert_leaf :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) trie\<close> where
  \<open>insert_leaf (Leaf s) t = Leaf (insert t s)\<close>
| \<open>insert_leaf (SymbolNode m) t = undefined\<close>

function (sequential) insert_aux :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) trie\<close> where
  \<open>insert_aux (Leaf s) t t0 = undefined\<close>
| \<open>insert_aux (SymbolNode m) (Var x) t0 = 
   SymbolNode (update_entry m Star (\<lambda>m2. update_entry m2 0 (\<lambda>tr. insert_leaf tr t0) (Leaf {})) fmempty)\<close>
| \<open>insert_aux (SymbolNode m) (Fun f []) t0 =
   SymbolNode (update_entry m (F f 0)(\<lambda>m2. update_entry m2 0 (\<lambda>tr. insert_leaf tr t0) (Leaf {})) fmempty)\<close>
| \<open>insert_aux (SymbolNode m) (Fun f f_args) t0 =
   SymbolNode (update_entry m (F f (length f_args))
     (\<lambda>m2. update_entries m2 [0..<length f_args] (\<lambda>i tr. if i < (length f_args) then insert_aux tr (f_args ! i) t0 else undefined) empty_trie) {$$})\<close>
  by pat_completeness auto
termination
proof (relation \<open>measure (\<lambda>(p, q, r). depth q)\<close>)
  show \<open>wf (measure (\<lambda>(p, q, r). depth q))\<close> by simp
next
  show \<open>\<And>m f v va t0 x xa xb. xa < length (v # va) \<Longrightarrow> ((xb, (v # va) ! xa, t0), SymbolNode m, Fun f (v # va), t0) \<in> measure (\<lambda>(p, q, r). depth q)\<close>
    by (simp; metis List.finite_set Max_ge finite_imageI image_eqI image_insert le_imp_less_Suc length_Cons list.simps(15) nth_mem)
qed

declare List.upt.upt_Suc [simp del]

lemma fmran_updt_entries_empty:
  assumes \<open>distinct ls\<close> 
    shows \<open>fmran'(update_entries {$$} ls f v) = (\<lambda>y. f y v) ` set ls\<close>
  using assms by (simp add: rew_ran_upd_entries_none)

lemma in_fmran_updt_entries:
  assumes \<open>distinct ls\<close>
      and \<open>fmdom' m = set ls\<close>
      and \<open>t \<in> fmran' (update_entries m ls f v)\<close>
    shows \<open>\<exists>i\<in>set ls. t = f i (m $$! i)\<close>
  using assms
proof-
  have \<open>\<forall>k\<in>set ls. m $$ k \<noteq> None\<close>
    by (metis assms(2) fmdom'_notI)
  then show ?thesis using  upd_entries_some update_entries_dom
    by (smt (verit, ccfv_threshold) Un_iff assms(1) assms(2) assms(3) fmdom'I fmdom'_alt_def fmdomE fmran'E option.sel)
qed

lemma in_fmran_updt_entries_left: 
  assumes \<open>distinct ls\<close>
      and \<open>fmdom' m = set ls\<close>
      and \<open>i \<in> set ls\<close> 
    shows \<open>f i (m $$! i) \<in> fmran' (update_entries m ls f v)\<close>
  using assms  by (metis fmdom'_notI fmran'I option.exhaust_sel upd_entries_some)

lemma rew_upd_entries_none:
  assumes \<open>distinct ls\<close>
      and \<open>k \<in> set ls\<close>
      and \<open>m $$ k = None\<close>
    shows \<open>(update_entries m ls f v) $$ k = Some(f k v)\<close>
  using assms
proof (induction m ls f v arbitrary: k rule: update_entries.induct)
  case (1 m)
  then show ?case 
    by simp
next
  case (2 m k' ks f v)
  then show ?case 
  proof (cases \<open>k = k'\<close>)
    case True
    then show ?thesis proof (cases \<open>m $$ k'\<close>)
      case None
      then show ?thesis 
        by (simp, metis (mono_tags, lifting) "2.prems"(1) True distinct.simps(2) fmupd_idem fmupd_lookup option.simps(5) updt_entries_some update_entries.simps(2) update_entry.simps)
    next
      case (Some a)
      then show ?thesis
        using "2.prems"(3) True by auto  
    qed
  next
    case False
    then show ?thesis
      using 2 by auto
  qed
qed

lemma fmran_updt_entries:
  assumes \<open>distinct ls\<close>
      and \<open>fmdom' m = set ls\<close>
    shows \<open>fmran' (update_entries m ls f v) = (\<lambda>i. f i (m $$! i)) ` set ls\<close>
proof -
  have h0: \<open>fmran' (update_entries m ls f v) \<subseteq> (\<lambda>i. f i (m $$! i)) ` set ls\<close>
  proof
    fix t
    assume \<open>t \<in> fmran' (update_entries m ls f v)\<close>
    then obtain i where \<open>i \<in> set ls\<close> and \<open>t = f i (m $$! i)\<close>
      using in_fmran_updt_entries
      by (metis assms(1) assms(2))
    thus \<open>t \<in> (\<lambda>i. f i (m $$! i)) ` set ls\<close>
      by simp
  qed
  have \<open>(\<lambda>i. f i (m $$! i)) ` set ls \<subseteq> fmran' (update_entries m ls f v)\<close>
  proof
    fix t
    assume \<open>t \<in> (\<lambda>i. f i (m $$! i)) ` set ls\<close>
    then obtain i where \<open>i \<in> set ls\<close> and \<open>t = f i (m $$! i)\<close>
      by auto
    hence \<open>t \<in> fmran' (update_entries m ls f v)\<close>
      by (simp add: assms(1) assms(2) in_fmran_updt_entries_left)
    thus \<open>t \<in> fmran' (update_entries m ls f v)\<close>
      by simp
  qed
  thus ?thesis
    using h0 by force
qed

lemma rew_fmran_updt_entries_empty: \<open>fmran' (update_entries {$$} [0..<Suc (length f_args)] f v) = (\<lambda>y. f y v) ` set [0..<Suc (length f_args)]\<close>
  by (metis distinct_upt fmran_updt_entries_empty)

lemma insert_none_image: \<open>k < Suc (length f_args) \<Longrightarrow>
  update_entries {$$} ([0..<Suc (length f_args)])
       (\<lambda>i tr. if i < Suc (length f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie $$ k =
 Some (insert_aux empty_trie ((a # f_args) ! k) t0)\<close>
  by (simp add: rew_upd_entries_none)

lemma insert_none_image': \<open>k < Suc (length f_args) \<Longrightarrow>
  update_entries {$$} ([0..<Suc (length f_args)])
       (\<lambda>i tr.  insert_aux tr ((a # f_args) ! i) t0 ) empty_trie $$ k =
 Some (insert_aux empty_trie((a # f_args) ! k) t0)\<close>
  by (simp add: rew_upd_entries_none)

lemma rew_insert_none: \<open> fmran' (update_entries {$$} ([0..<Suc (length f_args)])
      (\<lambda>i tr. if i < Suc (length f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie)= (\<lambda>i. (insert_aux empty_trie ((a # f_args) ! i) t0)) ` set [0..<Suc (length f_args)]\<close>
  by (simp add: rew_fmran_updt_entries_empty)

lemma fmdom'_fmap_of_list: \<open> fmdom' (fmap_of_list xs) = set (map fst xs)\<close>
  by (metis dom_map_of_conv_image_fst fmap_of_list.rep_eq fmdom'.rep_eq image_set)

lemma insert_some_image:
  assumes \<open>k < Suc (length f_args)\<close>
      and \<open>fmdom' m = set [0..<Suc (length f_args)]\<close> 
    shows \<open>update_entries m [0..<Suc (length f_args)] (\<lambda>i tr. if i < Suc (length f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie $$ k = Some (insert_aux (m $$! k) ((a # f_args) ! k) t0)\<close>
proof -
  have h0: \<open>k \<in> set [0..<Suc (length f_args)]\<close>
    using assms(1) atLeast_upt by blast then 
  obtain tr where
    f4: \<open>k \<in> fmdom' m \<Longrightarrow> m $$ k = Some tr\<close>
      by (meson fmlookup_dom'_iff)
  have \<open>k \<in> fmdom' m\<close>
    using h0 assms(2) by blast
  then have \<open>m $$ k = Some tr\<close>
    using f4 by blast
  then show ?thesis
    using h0 assms(1) by (simp add: upd_entries_some)
qed

inductive_cases well_structured_cases: \<open>well_structured tr\<close>
declare well_structured_cases [elim!]

inductive_cases well_structured_map_entry_cases: \<open>well_structured_map_entry s m\<close>
declare well_structured_map_entry_cases [elim!]

lemma ws_insert_var: 
  assumes \<open>well_structured (SymbolNode m)\<close>
    shows \<open>well_structured (insert_aux (SymbolNode m) (Var x) t)\<close>
  using assms
proof (cases \<open>m $$ Star\<close>)
  case None
  then show ?thesis
    using assms by (clarsimp simp add: update_entry_ran ws_node wsme_var)
next
  case h1: (Some m0)
  then show ?thesis  
  proof (cases \<open>m0 $$ 0\<close>)
    case None
    then show ?thesis using assms
      by (meson fmdom'I fmdom'_notI h1 ws_dom_var)
  next
    case (Some tr)
    then show ?thesis 
    proof (cases tr)
      case (Leaf ts)   
      then have \<open>symbol.Star \<in> fmdom' m\<close>
        by (simp add: fmdom'I h1)
      then  have h3: \<open>fmdom' (m0 (0 $$:= insert_leaf tr t)) = {0}\<close>
        using h1 assms by auto
      then have \<open>\<forall>tr2. tr2 \<in> fmran' (m0 (0 $$:= insert_leaf tr t)) \<longrightarrow> (\<exists>ts. tr2 = Leaf ts)\<close>
        by (metis Leaf fmdom'I fmlookup_ran'_iff fmupd_lookup insert_leaf.simps(1) option.sel singleton_iff)
      then have \<open>well_structured_map_entry symbol.Star (m0 (0 $$:= insert_leaf tr t))\<close>
        by (metis h3 wsme_var Leaf fmupd_lookup insert_leaf.simps(1))
      then have \<open>well_structured (SymbolNode (m(symbol.Star $$:= m0(0 $$:= insert_leaf tr t))))\<close>
        using assms
        by (metis fmdom'_fmupd fmupd_lookup insert_iff option.sel trie.inject(2) well_structured.cases ws_node)
      then show ?thesis 
        by (simp add: h1 Some)
    next
      case (SymbolNode m2)
      then show ?thesis using assms
        by (metis Some h1 option.sel trie.distinct(1) ws_dom_var)
    qed
  qed
qed

lemma ws_insert_const: 
  assumes \<open>well_structured (SymbolNode m)\<close>
    shows \<open>well_structured (insert_aux (SymbolNode m) (Fun f []) t0)\<close>
  using assms
proof (cases \<open>m $$ F f 0\<close>)
  case None  
  from assms have h0: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow>  well_structured_map_entry s (m $$! s)\<close>
    by force
  then  have h3: \<open>well_structured_map_entry (F f 0) {0 $$:= Leaf {t0}}\<close>
    by (simp add: update_entry_ran wsme_const)
  then have h4 : \<open>F f 0 \<in> fmdom' m \<longrightarrow> well_structured_map_entry (F f 0) {0 $$:= Leaf {t0}}\<close>
    by simp
  then have \<open>well_structured (SymbolNode (m(F f 0 $$:= {0 $$:= Leaf {t0}})))\<close>
    by (simp add: h0 h3 ws_node)
  then show ?thesis by (simp add: None) 
next
  case (Some m2)
  then show ?thesis 
  proof (cases \<open>m2 $$ 0\<close>)
    case None
    then show ?thesis
      by (metis assms Some option.discI ws_dom_const)
  next
    case s: (Some n)
    then have \<open>F f 0  \<in> fmdom' m\<close>
      by (simp add: fmdom'I Some)
    then show ?thesis  
    proof (cases n)
      case (Leaf ts)
      then have h1: \<open>fmdom' (m2 (0 $$:= Leaf (insert t0 ts))) = {0}\<close>
        by (metis assms Some fmdom'I fmdom'_fmupd insert_absorb ws_dom_const)
      then have h0: \<open>well_structured_map_entry (F f 0) (m2 (0 $$:= Leaf (insert t0 ts)))\<close>
        by (metis fmupd_lookup wsme_const)
      then have h3: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow>  well_structured_map_entry s (m $$! s)\<close>
        using assms by fastforce
      then show ?thesis by (simp add: Some Leaf s h0 ws_node)
    next
      case (SymbolNode m3)
      then show ?thesis
        by (metis assms Some s option.sel trie.distinct(1) ws_dom_const)
    qed
  qed
qed

lemma insert_preserves_structure:
  assumes \<open>well_structured tr\<close>
    shows \<open>well_structured (insert_aux tr t t0)\<close>
  using assms
proof (induct tr t t0 rule: insert_aux.induct)
  case (1 s t t0)
  then show ?case by auto
next
  case (2 m x t0)
  then show ?case by (meson ws_insert_var)
next
  case (3 m f t0)
  then show ?case by (meson ws_insert_const)
next
  case (4 m f a f_args t0)
  then have dom_well_structured: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow> well_structured_map_entry s (m $$! s)\<close>
    using "4.prems" by blast
  show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    let ?m' = \<open>update_entries {$$} [0..<length (a # f_args)]
                 (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) 
                 empty_trie\<close>
    have dom_m': \<open>fmdom' ?m' = {..<length (a # f_args)}\<close>
      by (simp add: atLeast_upt update_entries_dom)
    have well_structured_fmran: \<open>\<And>t. t \<in> fmran' ?m' \<Longrightarrow> well_structured t\<close>
    proof -
      fix t 
      assume \<open>t \<in> fmran' ?m'\<close>
      then obtain i where in_dom': \<open>i \<in> fmdom' ?m'\<close> and \<open>?m' $$ i = Some t\<close>
        by (meson fmdom'I fmlookup_ran'_iff)
      then have k: \<open>insert_aux empty_trie ((a # f_args) ! i) t0 = t\<close>
        using dom_m' by (simp add: rew_upd_entries_none)
      then have \<open>i < length (a # f_args)\<close>
        using dom_m' in_dom' by blast
      then show  \<open>well_structured t\<close>
        by (metis "4.hyps" fmdom'_notI fmempty_lookup k ws_node)
    qed
    then have \<open>well_structured_map_entry (F f (length (a # f_args))) ?m'\<close>
      by (metis (no_types, lifting) dom_m' length_greater_0_conv list.distinct(1) list.size(3) wsme_func)
    then show ?thesis using None dom_well_structured
      by (simp add: ws_node)
  next
    case (Some m2)
    let ?m'' = \<open>update_entries m2 [0..<length (a # f_args)]
                 (\<lambda>i tr. if i < Suc (length f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) 
                 empty_trie\<close>
    have dom_m2: \<open>fmdom' m2 = {..<length (a # f_args)}\<close>
      by (metis "4.prems" Some length_Cons list.distinct(1) ws_fmdom')
    have all_well_structured: \<open>\<forall>i \<in> fmdom' m2. well_structured (m2 $$! i)\<close>
      by (metis "4.prems" Some fmdom'_notI length_greater_0_conv list.distinct(1) option.collapse ws_subtree)
    obtain i where in_dom': \<open>i \<in> fmdom' m2\<close>
      using dom_m2 by blast
    then have \<open>i < length (a # f_args)\<close>
      by (metis in_dom' dom_m2 lessThan_iff)
    then have insert_well_structured: \<open>well_structured (insert_aux (m2 $$! i) ((a # f_args) ! i) t0)\<close>
      using "4.hyps" all_well_structured in_dom' by blast
    have dom_m'': \<open>fmdom' ?m'' = {..<length (a # f_args)}\<close>
      by (simp add: atLeast_upt dom_m2 update_entries_dom)
    have ran_m'': \<open>fmran' ?m'' = (\<lambda>i. insert_aux (m2 $$! i) ((a # f_args) ! i) t0) ` set [0..<length (a # f_args)]\<close>
      using fmran_updt_entries[of \<open>[0..<length (a # f_args)]\<close> m2] atLeast_upt dom_m2 by auto
    have well_structured_fmran'': \<open>\<And>t. t \<in> fmran' ?m'' \<Longrightarrow> well_structured t\<close>
      using "4.hyps" all_well_structured dom_m2 ran_m'' by auto
    then show ?thesis using Some dom_m'' "4.prems" dom_well_structured
      by  (simp add: ws_node  dom_m'' wsme_func)
  qed
qed

lemma minimal_storage_drop [simp]:
  assumes \<open>minimal_storage (SymbolNode m)\<close>
  shows \<open>minimal_storage (SymbolNode (fmdrop s m))\<close>
proof -
  have \<open>\<And>m2 tr. m2\<in>fmran' (fmdrop s m) \<Longrightarrow> tr\<in>fmran' m2 \<Longrightarrow> minimal_storage tr \<and> tr \<noteq> empty_trie\<close>
  proof -
    fix m2 tr
    assume \<open>m2 \<in> fmran' (fmdrop s m)\<close> and h: \<open>tr \<in> fmran' m2\<close>
    then have \<open>m2 \<in> fmran' m\<close>
      by (metis fmlookup_drop fmlookup_ran'_iff option.simps(3))
    then show \<open>minimal_storage tr \<and> tr \<noteq> empty_trie\<close>
      using assms h minimal_storage.cases by auto
  qed
  then show ?thesis
    by (simp add: minimal_storage_node)
qed

lemma minimal_storage_udt: 
  assumes \<open>minimal_storage (SymbolNode m)\<close>
      and \<open>minimal_storage (SymbolNode {s $$:= m2})\<close>
    shows \<open>minimal_storage (SymbolNode (m(s $$:= m2)))\<close>
  by (smt (verit, del_insts) assms(1) assms(2) fmlookup_ran'_iff fmupd_lookup minimal_storage.cases minimal_storage_node trie.sel(3) trie.simps(4))

lemma insert_preserves_minimal: 
  assumes \<open>well_structured tr\<close>
      and \<open>minimal_storage tr\<close> 
    shows \<open>minimal_storage (insert_aux tr t t0)\<close>
  using assms
proof  (induction tr t t0  rule: insert_aux.induct)
  case (1 s t t0)
  then show ?case by blast 
next
  case (2 m x t0)
  then show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    have \<open>minimal_storage (SymbolNode ({symbol.Star $$:= {0 $$:= Leaf {t0}}}))\<close>
      by (metis fmran'_alt_def fmran_singleton fsingleton_iff insert_not_empty minimal_storage.simps trie.simps(4))
    then show ?thesis
      using "2.prems"(2) minimal_storage_udt None 
      by auto
  next
    case (Some m2)
    then obtain ts where h: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (meson "2.prems"(1) ws_dom_var)
    have \<open>minimal_storage (SymbolNode {Star $$:= m2(0 $$:= insert_leaf (Leaf ts) t0)})\<close>
      by (smt (verit, ccfv_threshold) "2.prems"(1) Some dom_res_singleton fmempty_lookup fmfilter_true fmlookup_dom'_iff fmran_empty' fmupd_idem insert_leaf.simps(1) insert_not_empty minimal_storage.simps singletonD trie.distinct(1) update_entry_ran ws_dom_var)
    then show ?thesis
      using "2.prems"(2) Some h minimal_storage_udt by auto
  qed
next
  case (3 m f t0)
  then show ?case
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    have \<open>minimal_storage (SymbolNode ({F f 0 $$:= {0 $$:= Leaf {t0}}}))\<close>
      by (metis fmempty_lookup fmran_empty' insert_not_empty minimal_storage.simps singletonD trie.simps(4) update_entry_ran)
    then show ?thesis
      using "3.prems"(2) minimal_storage_udt  None 
      by auto
  next
    case (Some m2)
    then obtain ts where h: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (meson "3.prems"(1) ws_dom_const)
    have \<open>minimal_storage (SymbolNode {F f 0 $$:= m2(0 $$:= insert_leaf (Leaf ts) t0)})\<close>
      by (smt (verit, best) "3.prems"(1) Some fmdom'I fmdom'_empty fmlookup_ran'_iff fmupd_lookup insert_absorb insert_leaf.simps(1) insert_not_empty minimal_storage.simps option.sel singletonD trie.distinct(1) ws_dom_const)
    then show ?thesis
      using "3.prems"(2) Some h minimal_storage_udt by auto
  qed
next
  case (4 m f a f_args t0)
  then show ?case 
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    let ?m' = \<open>update_entries {$$} [0..<length (a # f_args)]
          (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
    have hi: \<open>\<And>i. i < length (a # f_args) \<Longrightarrow> minimal_storage (insert_aux empty_trie ((a # f_args) ! i) t0)\<close>
      by (simp add: 4)
    have \<open>\<And>m2 tr. m2 \<in> fmran' {F f (length (a # f_args)) $$:= ?m'} \<Longrightarrow> tr \<in> fmran' m2 \<Longrightarrow> minimal_storage tr \<and> tr \<noteq> empty_trie\<close>
    proof -
      fix m2 tr2
      assume h1: \<open>m2 \<in> fmran' {F f (length (a # f_args)) $$:= ?m'}\<close>
      then have h2: \<open>m2 = ?m'\<close> by (simp add: update_entry_ran)
      assume h3: \<open>tr2 \<in> fmran' m2\<close>
      then obtain i where h4: \<open>m2 $$ i = Some tr2\<close> by auto
      then have h5: \<open>i < length (a # f_args)\<close> using h2 h3
        by (metis (no_types, lifting) add_0 diff_zero fmdom'I fmdom'_empty in_set_conv_nth length_upt nth_upt sup_bot.right_neutral update_entries_dom)
      then have h6: \<open>tr2 = insert_aux (SymbolNode {$$})  ((a # f_args) ! i) t0\<close> using rew_insert_none 
        by (smt (verit, ccfv_SIG) distinct_upt fmdom'I fmdom'_empty fmempty_lookup fmran'_alt_def fmran_singleton fsingleton_iff h1 h4 option.sel rew_upd_entries_none sup_bot.right_neutral update_entries_dom)
      then have h7: \<open>minimal_storage tr2\<close> using hi h1 h3 h4 h5 by blast
      then have \<open>tr2 \<noteq> empty_trie\<close> 
        using fmap_distinct(1) h6 insert_aux.elims trie.distinct(1) trie.sel(3) by force
      then show \<open>minimal_storage tr2 \<and> tr2 \<noteq> empty_trie\<close> 
        using h7 by auto 
    qed
    then have \<open>minimal_storage (SymbolNode {F f (length (a # f_args)) $$:= ?m'})\<close>
      using minimal_storage_node by blast
    then show ?thesis using "4.prems"(2)minimal_storage_udt None by auto  
  next
    case (Some m2)
    have dom_m2: \<open>fmdom' m2= {0..<length (a # f_args)}\<close>
      by (metis "4.prems"(1) Some atLeast_upt length_Cons list.distinct(1) set_upt ws_fmdom')
    have h0: \<open>\<And> i. i< length (a # f_args) \<Longrightarrow> minimal_storage (insert_aux (m2 $$! i) ((a # f_args) ! i) t0)\<close>
    proof-
      fix i 
      assume h1: \<open>i < length (a # f_args)\<close>
      then have in_dom: \<open>i \<in> fmdom' m2\<close>
        by (simp add: dom_m2)
      then have h2: \<open>well_structured (m2 $$! i)\<close>
        using "4.prems"(1) Some
        by (metis bot_nat_0.extremum_strict fmdom'_notI h1 length_greater_0_conv list.size(3) option.collapse ws_subtree)
      have \<open>minimal_storage (m2 $$! i)\<close>
        using "4.prems"(2) Some
        by (metis fmlookup_dom'_iff fmlookup_ran'_iff in_dom minimal_storage.simps option.sel trie.distinct(1) trie.sel(3))
      then show \<open>minimal_storage (insert_aux (m2 $$! i) ((a # f_args) ! i) t0)\<close>
        using 4 h1 h2 by presburger 
    qed
    have h3: \<open>minimal_storage empty_trie\<close> by auto
    have h4: \<open>minimal_storage (SymbolNode (fmdrop (F f (length (a # f_args))) m))\<close>
      by (simp add: "4.prems"(2))
    let ?m' = \<open>update_entries m2 [0..< length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
    have ir: \<open>\<And>i tr2 . ?m'$$ i = Some tr2 \<Longrightarrow> minimal_storage tr2 \<and> tr2 \<noteq> empty_trie\<close>
    proof-
      fix i tr2
      assume h5: \<open>?m'$$ i = Some tr2\<close>
      then have h6: \<open>i < length (a # f_args)\<close>
        by (metis (lifting) length_Cons ws_dom_fun2 "4.prems"(1) Some Un_iff dom_m2 fmdom'I set_upt update_entries_dom)
      then have h7: \<open>tr2 = insert_aux (m2 $$! i) ((a # f_args) ! i) t0\<close>
        using dom_m2 h5 insert_some_image by fastforce
      then have h8: \<open>minimal_storage tr2\<close>
        using h0 h6 by blast
      have \<open>well_structured (m2 $$! i)\<close>
        by (metis "4.prems"(1) Some bot_nat_0.extremum_strict fmdom'_notI h6 length_greater_0_conv list.size(3) option.collapse
            ws_dom_fun ws_subtree)
      then have \<open>tr2 \<noteq> empty_trie\<close>
        using h7 by (smt (verit, ccfv_SIG) fmap_distinct(1) insert_aux.elims trie.distinct(1) trie.sel(3) update_entry.elims well_structured.cases)
      then show \<open>minimal_storage tr2 \<and> tr2 \<noteq> empty_trie\<close>
        using h8 by blast
    qed
    then have \<open>minimal_storage (SymbolNode {F f (length (a # f_args)) $$:= ?m'})\<close>
      by (smt (verit, del_insts) fmempty.rep_eq fmran'E fmran_empty' minimal_storage_node singletonD update_entry_ran)
    then  show ?thesis
      using "4.prems"(2) minimal_storage_udt Some
      by (auto simp add: Some)
  qed
qed

lemma only_empty_trie_is_empty:
  assumes \<open>to_set tr = {}\<close>
      and \<open>minimal_storage tr\<close>
      and \<open>well_structured tr\<close>
    shows \<open>tr = empty_trie\<close>
  using assms
proof (induction tr)
  case (Leaf ts)
  then show ?case by auto
next
  case (SymbolNode m)
  have h0: \<open>\<And>m2 tr2. m2 \<in> fmran' m \<Longrightarrow> tr2 \<in> fmran' m2 \<Longrightarrow> to_set tr2 = {}\<close>
    using SymbolNode.prems(1) by auto
  moreover have h1: \<open>\<And>m2 tr2. m2 \<in> fmran' m \<Longrightarrow> tr2 \<in> fmran' m2 \<Longrightarrow> minimal_storage tr2 \<and> tr2 \<noteq> empty_trie\<close>
    using SymbolNode.prems(2) minimal_storage.simps [of \<open>SymbolNode m\<close>] by fast
  ultimately have h2: \<open>\<And>m2 tr2. m2 \<in> fmran' m \<Longrightarrow> tr2 \<in> fmran' m2 \<Longrightarrow> \<not> well_structured tr2\<close>
    using SymbolNode.IH by metis
  have \<open>\<And>s. m $$ s = None\<close>
  proof -
    fix s
    show \<open>m $$ s = None\<close>
    proof (rule ccontr)
      assume \<open>m $$ s \<noteq> None\<close>
      then obtain m2 where h3: \<open>m $$ s = Some m2\<close> by blast
      then have \<open>well_structured_map_entry s m2\<close>
        by (metis SymbolNode.prems(3) option.sel well_structured.cases trie.sel(3) fmdom'I)
      then show False
      proof (cases s)
        case (wsme_var ts)
        then show ?thesis
          by (metis h0 h1 h3 fmran'I to_set.simps(1) trie.distinct(1) minimal_storage.simps)
      next
        case (wsme_const ts f)
        then show ?thesis
          by (metis h0 h1 h3 fmran'I to_set.simps(1) trie.distinct(1) minimal_storage.simps)
      next
        case (wsme_func arity f)
        then show ?thesis
          by (metis h2 h3 fmlookup_ran'_iff bot_nat_0.not_eq_extremum fmdom'_notI not_Some_eq lessThan_iff)
      qed
    qed
  qed
  then show ?case
    by (simp add: fmap_ext)
qed

lemma fmran'_singleton: \<open>fmran' {k $$:= v} = {v}\<close>
  by (simp add: fmran'_alt_def fmran_singleton)

lemma insert_var_adds_element:
  assumes \<open>well_structured tr\<close>
    shows \<open>t \<in> to_set (insert_aux tr (Var x) t)\<close>
  using assms
proof (cases tr)
  case (ws_node m)
  then show ?thesis  
  proof (cases \<open>m $$ Star\<close>)
    case None
    then show ?thesis using ws_node None 
      by (simp add: update_entry_ran)
  next
    case (Some m2)
    then obtain ts where \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (metis assms local.ws_node(1) ws_dom_var)
    then show ?thesis
      by (smt (verit, ccfv_SIG) fmdom'I fmdom'_notI fmupd_lookup insertCI insert_aux.simps(2) insert_leaf.simps(1) local.ws_node(1) option.case_eq_if option.sel Some to_set.simps(1) entry_to_set update_entry.simps)
  qed
qed

lemma insert_var_keeps_elements:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>t \<in> to_set (SymbolNode m)\<close>
    shows \<open>t \<in> to_set (insert_aux (SymbolNode m) (Var x) t0)\<close>
proof (cases \<open>m $$ Star\<close>)
  case None
  then show ?thesis 
    using assms None by (simp add: update_entry_ran) 
next
  case (Some m2)
  then obtain ts where \<open>m2 $$ 0 = Some (Leaf ts)\<close>
    by (meson assms(1) ws_dom_var)
  then show ?thesis using Some assms
    by (simp, metis fmlookup_ran'_iff fmupd_lookup insert_iff option.sel to_set.simps(1))
qed

lemma insert_var_subset:
  assumes \<open>well_structured (SymbolNode m)\<close>
  shows \<open>to_set (insert_aux (SymbolNode m) (Var x) t) \<subseteq> insert t (to_set (SymbolNode m))\<close>
proof (cases \<open>m $$ Star\<close>)
  case None
  then show ?thesis
    by (clarsimp, metis fmempty_lookup fmran_empty' insertE singletonD to_set.simps(1) update_entry_ran)
next
  case (Some m2)
  then obtain ts where \<open>m2 $$ 0 = Some (Leaf ts)\<close>
    by (meson assms(1) ws_dom_var)
  then show ?thesis using Some assms
    by (simp, smt (verit, del_insts) UN_iff fmlookup_ran'_iff fmupd_lookup insert_iff option.sel subsetI to_set.simps(1))
qed

lemma insert_const_adds_element:
  assumes \<open>well_structured tr\<close>
   shows \<open>t \<in> to_set (insert_aux tr (Fun f []) t)\<close>
proof (cases tr)
  case (Leaf ts)
  then show ?thesis
    using assms by fastforce 
next
  case (SymbolNode m)
  then show ?thesis 
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    then show ?thesis 
      by (simp add: update_entry_ran SymbolNode)
  next
    case (Some m2)
    then obtain ts where \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (metis SymbolNode assms ws_dom_const)
    then show ?thesis using SymbolNode Some 
      by (simp, metis fmran'I fmupd_lookup insert_iff to_set.simps(1))
  qed
qed

lemma insert_const_keeps_elements:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>t \<in> to_set (SymbolNode m)\<close>
    shows \<open>t \<in> to_set (insert_aux (SymbolNode m) (Fun f []) t0)\<close>
  using assms
proof (cases \<open>m $$ F f 0\<close>)
  case None
  then show ?thesis using assms None by (simp add: update_entry_ran) 
next
  case s1: (Some m)
  then obtain ts where \<open>m $$ 0 = Some (Leaf ts)\<close>
    by (metis assms(1) ws_dom_const)
  then show ?thesis using s1 assms
    by (simp, metis fmlookup_ran'_iff fmupd_lookup insert_iff option.sel to_set.simps(1))
qed

lemma insert_const_subset:
  assumes \<open>well_structured (SymbolNode tr)\<close>
    shows \<open>to_set (insert_aux (SymbolNode tr) (Fun f []) t) \<subseteq> insert t (to_set (SymbolNode tr))\<close>
proof (cases \<open>tr $$ F f 0\<close>)
  case None
  then show ?thesis
    by (clarsimp, metis fmempty_lookup fmran_empty' insertE singletonD to_set.simps(1) update_entry_ran)
next
  case (Some m)
  then show ?thesis
  proof (cases \<open>m $$ 0\<close>)
    case None
    then show ?thesis using Some assms None
      by (clarsimp, metis fmdom'I fmdom'_notI option.sel singletonI symbol.inject well_structured_map_entry.simps)
  next
    case s2: (Some tr2)
    then show ?thesis
    proof (cases tr2)
      case (Leaf ts)
      then show ?thesis using s2 Some assms
        by (clarsimp, metis (no_types, lifting) fmlookup_ran'_iff fmupd_lookup insert_iff option.sel to_set.simps(1))
    next
      case (SymbolNode m2)
      then show ?thesis using s2 Some assms
        by (metis option.sel trie.distinct(1) ws_dom_const)
    qed
  qed
qed

lemma insert_aux_adds_element: 
  assumes \<open>well_structured tr\<close>
    shows \<open>t0 \<in> to_set (insert_aux tr t t0)\<close>
  using assms
proof (induction t arbitrary: tr)
  case (Var x)
  then show ?case by (meson insert_var_adds_element)
next
  case (Fun f f_args)
  then show ?case
  proof (cases f_args)
    case Nil
    then show ?thesis
      by (simp add: Fun.prems insert_const_adds_element)  
  next
    case (Cons a f_args')
    then show ?thesis
    proof (cases tr)
      case (Leaf ts)
      then show ?thesis 
        using Fun.prems by force
    next
      case (SymbolNode m)
      then show ?thesis
      proof (cases \<open>m $$ F f (Suc (length f_args'))\<close>)
        case None
        let ?m' = \<open> update_entries {$$} [0..<Suc (length f_args')] (\<lambda>i tr. if i < Suc (length f_args') then insert_aux tr ((a # f_args') ! i) t0 else undefined) empty_trie\<close>
        have \<open>t0 \<in> to_set (insert_aux empty_trie ((a # f_args') ! 0) t0)\<close>
          using Fun.IH by (simp add: Cons ws_node)
        then have \<open>\<exists>x\<in>fmran'?m' . t0 \<in> to_set x\<close> 
          by (simp only: rew_fmran_updt_entries_empty; force)
        then show ?thesis by (simp add: local.Cons None update_entry_ran SymbolNode)
      next
        case (Some m2)
        let ?m'' = \<open>update_entries m2 [0..<Suc (length f_args')]
        (\<lambda>i tr. if i < Suc (length f_args') then insert_aux tr ((a # f_args') ! i) t0 else undefined) empty_trie\<close>
        have h0: \<open>distinct [0..<Suc (length f_args')]\<close>
          using distinct_upt by blast
        then have h1: \<open>fmdom' m2 = set [0..<Suc (length f_args')]\<close>
          by (metis SymbolNode Fun.prems Some atLeast_upt length_Cons list.distinct(1) ws_fmdom')
        have h2: \<open>t0 \<in> to_set (insert_aux (m2 $$! 0) ((a # f_args') ! 0) t0)\<close>
          using Fun.IH by (metis SymbolNode Fun.prems Some fmdom'I fmdom'_notI fmran'I length_Cons list.set_intros(1) local.Cons nat.distinct(1) nth_Cons_0 option.collapse option.sel symbol.distinct(1) symbol.inject trie.sel(3) well_structured.cases well_structured_map_entry.cases ws_dom_fun zero_less_Suc) 
        have \<open>fmran' ?m'' = (\<lambda>i. insert_aux (m2 $$! i) ((a # f_args') ! i) t0) ` set  [0..<Suc (length f_args')]\<close>
          using fmran_updt_entries [of \<open>[0..<Suc (length f_args')]\<close> m2 ] h0 h1 
          by auto
        then have \<open>insert_aux (m2 $$! 0) ((a # f_args') ! 0) t0 \<in> fmran' ?m''\<close>
          by (simp add: upt_conv_Cons)
        then show ?thesis
          by (simp add: Some SymbolNode Cons, metis (no_types, lifting) h2 fmran'I fmupd_lookup nth_Cons_0)
      qed
    qed
  qed
qed 

lemma insert_aux_keeps_elements: 
  assumes \<open>well_structured tr\<close>
      and \<open>t \<in> to_set tr\<close>
    shows \<open>t \<in> to_set (insert_aux tr t1 t2)\<close>
    using assms
proof (induction tr t1 t2 rule: insert_aux.induct)
  case (1 s t t0)
  then show ?case by blast
next
  case (2 m x t0)
  then show ?case
    by (meson insert_var_keeps_elements)
next
  case (3 m f t0)
  then show ?case 
    by (meson insert_const_keeps_elements)
next
  case (4 m f a f_args t0)
  then show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    then have \<open>t \<in> to_set (SymbolNode m)\<close>
      using "4.prems"(2) by blast
    then show ?thesis using None by (simp add: update_entry_ran)
  next
    case (Some m2)
    then obtain m3 where h1: \<open>m3 \<in> fmran' m\<close> and h2: \<open>\<exists>xb\<in>fmran' m3. t \<in> to_set xb\<close>
      using "4.prems"(2) by auto
    then show ?thesis
    proof (cases \<open>m2 = m3\<close>)
      case True
      then have h3: \<open>fmdom' m2 = {0..< length (a # f_args)}\<close>
        by (metis "4.prems"(1) Some atLeast_upt list.distinct(1) set_upt ws_fmdom')
      then  obtain i where h4: \<open>t\<in>to_set (m2 $$! i)\<close> and h5: \<open>i \<in> fmdom' m2\<close>
        by (metis True fmdom'I fmran'E option.sel h2)
      then have ws: \<open>well_structured (m2 $$! i)\<close>
        by (metis "4.prems"(1) Some fmdom'_notI length_greater_0_conv list.distinct(1) option.collapse ws_subtree)
      then have \<open>i < length (a # f_args)\<close>
        by (metis h5 h3 atLeastLessThan_iff)
      then have gh: \<open>t \<in> to_set (insert_aux (m2 $$! i) ((a # f_args) ! i) t0)\<close>
        using "4.IH" h4 ws by presburger
      have di: \<open>distinct [0..<length (a # f_args)]\<close>
        using distinct_upt by blast
      then have fm: \<open>fmdom' m2 = set [0..<length (a # f_args)]\<close>
        using atLeastLessThan_upt h3 by presburger
      let ?m'' = \<open>update_entries m2 [0..<Suc (length f_args)]
        (\<lambda>i tr. if i < Suc (length f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
      have \<open>fmran' ?m'' = (\<lambda>i. (insert_aux (m2 $$! i) ((a # f_args) ! i) t0)) ` set  [0..<length (a # f_args)]\<close>
        using  fmran_updt_entries [of \<open>[0..<Suc (length f_args)]\<close> m2 ] di fm
        by auto
      then have h6: \<open>\<exists>m3\<in>fmran' ?m''. t \<in> to_set m3\<close>
        using fm gh h5 by blast
      then have \<open>?m''\<in> fmran' (m(F f (length (a # f_args)) $$:= ?m''))\<close>
        by (meson fmlookup_ran'_iff fmupd_lookup)
      then show ?thesis 
        using h6 Some 
        by auto
    next
      case False
      then show ?thesis using 4 h1 h2 Some
        by (simp, metis (no_types, lifting) fmlookup_ran'_iff fmupd_lookup option.inject)
    qed
  qed
qed

lemma insert_aux_subset:
  assumes \<open>well_structured tr\<close>
    shows \<open>to_set (insert_aux tr t t0 ) \<subseteq> insert t0 (to_set tr)\<close>
proof
  fix x
  assume \<open>x \<in> to_set (insert_aux tr t t0)\<close>
  then show \<open>x \<in> insert t0 (to_set tr)\<close>
    using assms
  proof (induction tr t t0 rule: insert_aux.induct)
    case (1 s t t0)
    then show ?case
      by blast 
  next
    case (2 m x t0)
    then show ?case
      by (meson subsetD insert_var_subset)
  next
    case (3 m f t0)
    then show ?case
      by (meson in_mono insert_const_subset)
  next
    case (4 m f a f_args t0)
    have h0: \<open>x \<in> to_set (insert_aux (SymbolNode m) (Fun f (a # f_args)) t0)\<close>
      using "4.prems" by blast
    then show ?case
    proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
      case None  
      let ?m' = \<open>update_entries {$$} [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
      obtain tr2 where h1: \<open>tr2 \<in> fmran' (children (insert_aux (SymbolNode m) (Fun f (a # f_args)) t0))\<close>
                   and h2: \<open>\<exists> tr2a \<in> fmran' tr2. x\<in>  to_set tr2a\<close>
        using None update_entry_ran h0 subtrie_at_path.cases subtrie_to_set by auto
      then have \<open>tr2 \<in> fmran' (m(F f (length (a # f_args)) $$:=?m'))\<close>
        using None by simp
      then have \<open>tr2 \<in> fmran' m \<or> tr2 = ?m'\<close>
        using None update_entry_ran by force
      then  show ?thesis  
      proof (rule  disjE)
        assume \<open>tr2 \<in> fmran' m\<close>
        then show ?thesis
          using h2 by fastforce 
      next
        assume h3: \<open>tr2 = ?m'\<close>
        then obtain tr3 where h4: \<open>tr3 \<in> fmran' tr2\<close> and h5: \<open>x \<in> to_set tr3\<close>
          using h1 h2 by blast
        obtain i where h1: \<open>tr2 $$ i = Some tr3\<close>
          using h4 by auto
        then have \<open>i\<in> fmdom' tr2\<close>
          by (simp add: fmdom'I)
        then have n0: \<open>i < length (a # f_args)\<close>
          by (simp add: h3 update_entries_dom)
        then have h6: \<open>tr3 = insert_aux empty_trie ((a # f_args) ! i) t0\<close>
          using h1 h3 by (simp add: rew_upd_entries_none)
        then show ?thesis 
          using h3 h5
          by (metis (no_types, lifting) "4.IH" empty_iff insert_iff n0 h6 no_subtrie_in_empty_trie non_empty_to_set_subtrie well_structured_empty_trie)
        qed
    next
      case (Some m2)
      let ?m' = \<open>update_entries m2 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
      obtain tr2 where h1: \<open>tr2 \<in> fmran' (children (insert_aux (SymbolNode m) (Fun f (a # f_args)) t0))\<close>
                   and h2: \<open>\<exists> xm2 \<in> fmran' tr2. x\<in>  to_set xm2\<close>
        using Some update_entry_ran h0 subtrie_at_path.cases subtrie_to_set by auto
      then   have \<open>tr2 \<in> fmran' (m(F f (length (a # f_args)) $$:=?m'))\<close>
        using Some by simp
      then  have \<open>tr2 \<in> fmran' m \<or> tr2 = ?m'\<close>
        using Some update_entry_ran
        by (smt (verit, best) fmlookup_ran'_iff fmupd_lookup option.inject) 
      then show ?thesis  
      proof (rule disjE)
        assume \<open>tr2 \<in> fmran' m\<close>
        then show ?thesis
          using h2 by fastforce 
      next
        assume h3: \<open>tr2 = ?m'\<close>
        then obtain tr3 where h4: \<open>tr3 \<in> fmran' tr2\<close> and h5: \<open>x \<in> to_set tr3\<close>
          using h1 h2 by blast
        obtain  i where h1: \<open>tr2 $$ i = Some tr3\<close>
          using h4 by auto
        then have r: \<open>i \<in> fmdom' tr2\<close>
          by (simp add: fmdom'I)
        then have b: \<open>fmdom' m2 = set [0..<length (a # f_args)]\<close>
          by (metis Some atLeast_upt length_Cons list.size(3) nat.distinct(1) "4.prems"(2) ws_fmdom')
        then have n0: \<open>i < length (a # f_args)\<close>
          using h3 b r by (simp add: update_entries_dom)
        then have  n3: \<open>tr3 = insert_aux (m2 $$!i ) ((a # f_args) ! i) t0\<close>
          using h3 h1 b n0 insert_some_image[of i f_args m2 a t0] by fastforce
        have n1:  \<open>well_structured (m2 $$! i)\<close>
          by (metis "4.prems"(2) Some fmdom'_notI length_greater_0_conv list.distinct(1) n0 option.collapse ws_dom_fun
              ws_subtree)
        then have g: \<open>x = t0 \<or> x \<in> to_set tr3\<close>
          by (simp add: h5)
        then show ?thesis proof (cases \<open>x = t0\<close>)
          case True
          then show ?thesis
            by blast 
        next
          case False
          then show ?thesis
            by (metis "4.IH" "4.prems"(2) Some entry_to_set fmdom'_notI h5 insert_iff n0 n1 n3 option.collapse ws_dom_fun)
        qed
      qed
    qed
  qed
qed

lemma elim_sound_fp:
  assumes h1: \<open>sound_storage_from_position (SymbolNode m) p\<close> 
      and h2: \<open>sound_storage_from_position (SymbolNode {s $$:= m1}) p\<close>
    shows \<open>sound_storage_from_position (SymbolNode (m(s $$:= m1))) p\<close>
  unfolding sound_storage_from_position_def
proof (intro allI impI)
  fix t p2 sa 
  assume h: \<open>subtrie_at_path (SymbolNode (m(s $$:= m1))) p2 (Leaf (insert t sa))\<close>
  show \<open>path_of_term t (p @ p2)\<close>
  proof (cases p2)
    case Nil
    then show ?thesis
      using h subtrie_at_nil by blast 
  next
    case (Cons a list)
    then show ?thesis 
    proof-
      from h1 have g1: \<open>subtrie_at_path (SymbolNode m) (a # list) (Leaf (insert t sa)) \<longrightarrow> path_of_term t (p @ (a # list))\<close>
        using Cons sound_storage_from_position_def by blast
      from  h2 have g2: \<open>subtrie_at_path (SymbolNode {s $$:= m1}) (a # list) (Leaf (insert t sa))\<longrightarrow> path_of_term t (p @ (a # list))\<close> 
        using Cons sound_storage_from_position_def by blast
      then show ?thesis
        by (smt (verit, ccfv_threshold) h fmupd_lookup g1 g2 list.distinct(1) local.Cons subtrie_at_path.simps trie.sel(3))
    qed
  qed
qed

lemma subtrie_at_path_step_simp:
  \<open>subtrie_at_path (SymbolNode m) ((k, val) # ps) (Leaf ts) =
    (\<exists>a m2. m $$ k = Some a \<and> a $$ val = Some m2 \<and> subtrie_at_path m2 ps (Leaf ts))\<close>
  using subtrie_cons subtrie_at_path_step by blast

declare well_structured_cases [rule del]

lemma insert_preserves_sound:
  assumes ws: \<open>well_structured f_args\<close>
      and sub: \<open>subterm_at_path t p t'\<close>
      and ss: \<open>sound_storage_from_position f_args p\<close>
  shows \<open>sound_storage_from_position (insert_aux f_args t' t) p\<close>
  using assms
proof (induction f_args t' t arbitrary: p rule: insert_aux.induct)
  case (1 s t t0)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x t0)
  then show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    have \<open>sound_storage_from_position (SymbolNode {Star $$:= {0 $$:= Leaf {t0}}}) p\<close>
      unfolding sound_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1 ts
      assume h0: \<open>subtrie_at_path (SymbolNode {symbol.Star $$:= {0 $$:= Leaf {t0}}}) p1 (Leaf (insert t1 ts))\<close>
      then have \<open>p1 = [(Star, 0)]\<close>
        by (meson subtrie_string_4)
      then show \<open>path_of_term t1 (p @ p1)\<close>
        using "2.prems"(2) h0 path_of_term_var subterm_at_path_path_of_term subtrie_string_1 by fastforce 
    qed
    then show ?thesis using 2 None
      by (auto intro: elim_sound_fp)
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      using "2.prems"(1) ws_dom_var by blast
    have \<open>sound_storage_from_position (SymbolNode ({Star $$:= {0 $$:= Leaf (insert t0 ts)}})) p\<close>
      unfolding sound_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1 ts1
      assume h1: \<open>subtrie_at_path (SymbolNode {Star $$:= {0 $$:= Leaf (insert t0 ts)}}) p1 (Leaf (insert t1 ts1))\<close>
      then have \<open>p1 = [(Star, 0)]\<close>
        by (meson subtrie_string_4)
      then show \<open>path_of_term t1 (p @ p1)\<close>
        using "2.prems" Some h0 h1
        by (smt (verit, ccfv_threshold) insertE insertI1 insert_Diff non_empty_to_set_subtrie path_of_term_var singletonD sound_storage_from_position_def subterm_at_path_path_of_term subtrie_at_path_cases subtrie_at_path_step subtrie_string_1 to_set.simps(1) trie.distinct(1))
    qed
    then have \<open>sound_storage_from_position (SymbolNode ({Star $$:= m2(0 $$:= Leaf (insert t0 ts))})) p\<close>
      by (metis (no_types, lifting) "2.prems"(1) dom_res_singleton fmdom'_notD fmfilter_true fmupd_idem option.distinct(1) Some ws_dom_var)
    then show ?thesis using 2 Some h0
      by (auto intro: elim_sound_fp)
  qed
next
  case (3 m f t0)
  then show ?case
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    have \<open>sound_storage_from_position (SymbolNode {F f 0 $$:= {0 $$:= Leaf {t0}}}) p\<close>
      unfolding sound_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1 ts
      assume h0: \<open>subtrie_at_path (SymbolNode { F f 0 $$:= {0 $$:= Leaf {t0}}}) p1 (Leaf (insert t1 ts))\<close>
      then have \<open>p1 = [(F f 0, 0)]\<close>
        by (meson subtrie_string_4)
      then show \<open>path_of_term t1 (p @ p1)\<close>
        using "3.prems"(2) h0 path_of_term_const subterm_at_path_path_of_term  subtrie_string_1 by fastforce
    qed
    then show ?thesis using 3 None
      by (auto intro: elim_sound_fp)
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (meson "3.prems"(1) ws_dom_const)
    have \<open>sound_storage_from_position (SymbolNode ({F f 0 $$:= {0 $$:= Leaf (insert t0 ts)}})) p\<close>
      unfolding sound_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1 ts1
      assume h1: \<open>subtrie_at_path (SymbolNode { F f 0 $$:= {0 $$:= Leaf (insert t0 ts)}}) p1 (Leaf (insert t1 ts1))\<close>
      then have \<open>p1 = [(F f 0, 0)]\<close>
        by (meson subtrie_string_4)
      then show \<open>path_of_term t1 (p @ p1)\<close>
        using "3.prems" h1 Some h0
        by (smt (verit, ccfv_threshold) insertE insertI1 insert_Diff path_of_term.intros(2) sound_storage_from_position_def subterm_at_path_path_of_term subtrie_at_path.simps subtrie_string_1)
    qed
    then have \<open>sound_storage_from_position (SymbolNode ({F f 0 $$:= m2(0 $$:= Leaf (insert t0 ts))})) p\<close>
      by (metis (no_types, lifting) "3.prems"(1) dom_res_singleton fmdom'_notD fmfilter_true fmupd_idem option.distinct(1) Some ws_dom_const)
    then show ?thesis using 3 h0 Some 
      by (auto intro: elim_sound_fp)
  qed
next
  case (4 m f a f_args t0)
  then show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    let ?m'= \<open>update_entries {$$} [0..<length (a # f_args)]
            (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
    have domm': \<open>fmdom' ?m' = {..<length (a # f_args)}\<close>
      by (simp add: atLeast_upt update_entries_dom)
    have hi: \<open>\<And>i. i < length (a # f_args) \<Longrightarrow> sound_storage_from_position (insert_aux empty_trie ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
    proof-
      fix i
      assume h1: \<open>i < length (a # f_args)\<close>
      show \<open>sound_storage_from_position (insert_aux empty_trie ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
      proof -
        have h2: \<open>well_structured empty_trie\<close>
          by (simp add: ws_node)
        then have h3: \<open>subterm_at_path t0 (p @ [(F f (length (a # f_args)), i)])((a # f_args) ! i)\<close>
          using "4.prems"(2) h1 subsubterm_at_path by fastforce
        then show ?thesis
          using "4.IH" [of i \<open>empty_trie\<close> \<open>(p @ [(F f (length (a # f_args)), i)])\<close>] h1 h2 
          by (metis sound_storage_from_position_def no_subtrie_in_empty_trie )
      qed
    qed
    have \<open>sound_storage_from_position(SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p\<close> 
      unfolding sound_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1 ts
      assume h0: \<open>subtrie_at_path (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p1 (Leaf (insert t1 ts))\<close>
      then obtain i ps where h1: \<open>p1 = (F f (length (a # f_args)), i) # ps\<close>
        by (smt (verit) h0 subtrie_string_2 subtrie_at_nil subtrie_at_path.simps)
      then have h2: \<open>i < length (a # f_args)\<close> using h0 subtrie_string_3 domm' by blast
      then have \<open>sound_storage_from_position (insert_aux empty_trie ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
        using hi by presburger
      then show \<open>path_of_term t1 (p @ p1)\<close>
        by (smt (verit, best) append.assoc append.left_neutral append_Cons atLeast_upt distinct_upt domm' elim_sub fmempty_lookup fmupd_lookup h0 h1 h2 rew_upd_entries_none sound_storage_from_position_def subtrie_string_3)
    qed
    then show ?thesis using None
      by (auto simp add: intro: elim_sound_fp "4.prems"(3))
  next
    case (Some m2)
    let ?m'= \<open>update_entries m2 [0..<length (a # f_args)]
            (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
    have domm2': \<open>fmdom' m2 = {..<length (a # f_args)}\<close>
      by (metis "4.prems"(1) Some length_Cons neq_Nil_conv ws_fmdom')
    then have domm': \<open>fmdom' ?m' = {..<length (a # f_args)}\<close>
      by (simp add: atLeast0LessThan update_entries_dom)
    have hi: \<open>\<And>i tr2. i < length (a # f_args) \<Longrightarrow> m2 $$ i = Some tr2 \<Longrightarrow> sound_storage_from_position (insert_aux tr2 ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)) , i)])\<close>
    proof -
      fix i tr2
      assume h1: \<open>i < length (a # f_args)\<close>
      assume h2: \<open>m2 $$ i = Some tr2\<close>
      then have h3: \<open>well_structured tr2\<close>
        by (metis "4.prems"(1) Some length_greater_0_conv list.distinct(1) ws_subtree)
      then  have \<open>subterm_at_path t0  (p @ [(F f (length (a # f_args)) , i)])((a # f_args) ! i)\<close>
        using "4.prems"(2) h1 subsubterm_at_path by fastforce 
      then show \<open>sound_storage_from_position (insert_aux tr2 ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
        using "4.IH" [of i tr2 \<open>(p @ [(F f (length (a # f_args)), i)])\<close>] h1 h2 h3
        by (metis "4.prems"(3) Some sound_storage_from_position_subtrie)
    qed
    have \<open>sound_storage_from_position (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p\<close> 
      unfolding sound_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1 ts
      assume h0: \<open>subtrie_at_path (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p1 (Leaf (insert t1 ts))\<close>
      then have \<open>p1 \<noteq> []\<close>
        using subtrie_at_nil by auto
      then obtain i ps where h1: \<open>p1 = (F f (length (a # f_args)), i) # ps\<close>
        using h0 subtrie_string_2 subtrie_at_path.simps [of \<open>(SymbolNode {F f (length (a # f_args)) $$:= ?m'})\<close> p1 \<open>(Leaf (insert t1 ts))\<close>] by blast
      then have h2: \<open>i < length (a # f_args)\<close> using h0 subtrie_string_3 domm' by blast
      then obtain tr2 where h42: \<open>m2 $$ i = Some tr2\<close>
        by (metis h2 fmdom'_notI not_None_eq lessThan_iff domm2')
      then have h3: \<open>?m' $$ i = Some (insert_aux tr2 ((a # f_args) ! i) t0)\<close>
        using insert_some_image [of i f_args m2] domm2' h2 by (simp add: atLeast_upt)
      have h4: \<open>sound_storage_from_position (insert_aux tr2 ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
        using h2 h42 hi by auto
      have h5: \<open>subtrie_at_path (insert_aux tr2 ((a # f_args) ! i) t0) ps (Leaf (insert t1 ts))\<close>
        using h0 h1 h3 h42
        by (metis (no_types, lifting) elim_sub fmupd_lookup)
      then show \<open>path_of_term t1 (p @ p1)\<close>
        by (metis append.assoc append_Cons append_Nil h1 h4 sound_storage_from_position_def)
    qed
    then show ?thesis using Some
      by (auto simp add: Some intro: elim_sound_fp "4.prems"(3))
  qed
qed

lemma elim_complete_fp:
  assumes \<open>m $$ s = None\<close>
      and \<open>complete_storage_from_position (SymbolNode m) p\<close>
      and \<open>complete_storage_from_position (SymbolNode {s $$:= a}) p\<close> 
    shows \<open>complete_storage_from_position (SymbolNode (m(s $$:= a))) p\<close>
  unfolding complete_storage_from_position_def
proof (intro allI impI)
  fix t p2
  assume h0: \<open>t \<in> to_set (SymbolNode (m(s $$:= a)))\<close> and h1: \<open>path_of_term t (p @ p2)\<close>
  then have \<open>p2 \<noteq> []\<close>
    by (smt (verit, del_insts) assms complete_storage_from_position_def entry_to_set fmupd_lookup subtrie_at_nil to_set_exists_entry)
  then obtain s2 i p3 where h2: \<open>p2 = (s2, i) # p3\<close>
    by (metis old.prod.exhaust list_4_cases)
  then show \<open>\<exists>ts. subtrie_at_path (SymbolNode (m(s $$:= a))) p2 (Leaf (insert t ts))\<close>
  proof (cases \<open>s = s2\<close>)
    case True
    then show ?thesis
      using h0 h1 h2 assms unfolding complete_storage_from_position_def
      by (smt (verit, del_insts) entry_to_set fmupd_lookup option.distinct(1) subtrie_at_path_step subtrie_cons to_set_exists_entry)
  next
    case False
    then show ?thesis
      using h0 h1 h2 assms unfolding complete_storage_from_position_def
      by (smt (verit, del_insts) entry_to_set fmupd_lookup subtrie_at_path_step subtrie_cons subtrie_string_2 to_set_exists_entry)
  qed
qed

lemma complete_var:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>subterm_at_path t0 p (Var x)\<close>
      and \<open>complete_storage_from_position (SymbolNode m) p\<close>
    shows \<open>complete_storage_from_position (insert_aux (SymbolNode m) (Var x) t0) p\<close>
  using assms
proof (cases \<open>m $$ Star\<close>)
  case None
  have \<open>\<And>p2. path_of_term t0 (p @ p2) \<Longrightarrow>
          \<exists>s. subtrie_at_path (SymbolNode {symbol.Star $$:= {0 $$:= Leaf {t0}}}) p2 (Leaf (insert t0 s))\<close> 
    using assms
    by (metis (no_types, lifting) fmupd_lookup path_var path_of_subterm subtrie_at_path_empty subtrie_at_path_step)
  then have \<open>complete_storage_from_position (SymbolNode {symbol.Star $$:= {0 $$:= Leaf {t0}}}) p\<close>
    by (simp add: fmran'_alt_def fmran_singleton complete_storage_from_position_def)
  then show ?thesis 
    using assms None by (auto intro: elim_complete_fp) 
next
  case (Some m2)
  then show ?thesis
  proof (cases \<open>m2 $$ 0\<close>)
    case None
    then show ?thesis
      using Some assms(1) ws_dom_var by fastforce
  next
    case s2: (Some tr2)
    then show ?thesis
    proof (cases tr2)
      case (Leaf ts)
      then show ?thesis unfolding complete_storage_from_position_def
      proof (intro allI impI)
        fix t1 p1
        assume h0: \<open>t1 \<in> to_set (insert_aux (SymbolNode m) (Var x) t0)\<close>
           and h1: \<open>path_of_term t1 (p @ p1)\<close>
        consider (a) \<open>t1 = t0\<close>
               | (b) \<open>t1 \<in> to_set (SymbolNode m)\<close>
          using assms(1) insert_aux_subset h0 by blast
        then show \<open>\<exists>ts. subtrie_at_path (insert_aux (SymbolNode m) (Var x) t0) p1 (Leaf (insert t1 ts))\<close>
        proof cases
          case a
          then have \<open>p1 = [(Star,0)]\<close>
            by (metis assms(2) h1 path_var path_of_subterm)
          then show ?thesis using h1 a Leaf s2 Some
            by (simp, meson fmupd_lookup subtrie_at_path_empty subtrie_at_path_step_simp)
        next
          case b
          then obtain ts1 where h3: \<open>subtrie_at_path (SymbolNode m) p1 (Leaf (insert t1 ts1))\<close>
            by (meson assms(3) complete_storage_from_position_def h1)
          then have \<open>p1 \<noteq> []\<close>
            using subtrie_at_nil by auto
          then obtain sym i list where h4: \<open>p1 = (sym, i) # list\<close>
            by (metis old.prod.inject delete_aux.cases)
          then show ?thesis
          proof (cases sym)
            case Star
            then have h5: \<open>i = 0 \<and> list = []\<close>
              using h1 assms end_path_var h1 h4 by blast 
            then have h6: \<open>p1 = [(Star,0)]\<close>
              using Star h4 by blast
            then obtain ts2 where t1: \<open>insert t0 ts = insert t1 ts2\<close>
              using Some s2 h3 h5 Leaf Star assms  
              by (metis (no_types, lifting) insert_absorb insert_iff subtrie_entry_to_set to_set.simps(1))
            then show ?thesis
              by (clarsimp simp add: Some s2 h6, metis (no_types, opaque_lifting) Leaf fmupd_lookup insert_leaf.simps(1) subtrie_at_path.simps)
          next
            case (F f n)
            obtain tr2 m2 where \<open>m $$ sym = Some tr2 \<and> tr2 $$ i = Some m2 \<and> subtrie_at_path m2 list (Leaf (insert t1 ts1))\<close>
              using subtrie_cons h3 h4 by metis
            then have \<open>subtrie_at_path (insert_aux (SymbolNode m) (Var x) t0) p1 (Leaf (insert t1 ts1))\<close>
              using subtrie_at_path.simps s2 h4 F by fastforce
            then show ?thesis 
              by meson 
          qed
        qed
      qed
    next
      case (SymbolNode m3)
      then show ?thesis
        using Some assms(1) s2 ws_dom_var by fastforce 
    qed
  qed
qed 

lemma complete_const:
  assumes \<open>well_structured (SymbolNode m)\<close>
      and \<open>subterm_at_path t0 p (Fun f [])\<close>
      and \<open>complete_storage_from_position (SymbolNode m) p\<close>
    shows \<open>complete_storage_from_position (insert_aux (SymbolNode m) (Fun f []) t0) p\<close>
  using assms
proof (cases \<open>m $$ F f 0\<close>)
  case None
  have \<open>\<And>p2. path_of_term t0 (p @ p2) \<Longrightarrow>
          \<exists>s. subtrie_at_path (SymbolNode {F f 0 $$:= {0 $$:= Leaf {t0}}}) p2 (Leaf (insert t0 s))\<close> 
    by  (metis (no_types, lifting) assms(2) fmupd_lookup path_const path_of_subterm subtrie_at_path_empty subtrie_at_path_step)
  then  have \<open>complete_storage_from_position (SymbolNode {F f 0 $$:= {0 $$:= Leaf {t0}}}) p\<close>
    by (simp add: fmran'_alt_def fmran_singleton complete_storage_from_position_def)
  then show ?thesis 
    using assms None by (auto intro: elim_complete_fp) 
next
  case (Some m2)
  then show ?thesis
  proof (cases \<open>m2 $$ 0\<close>)
    case None
    then show ?thesis
      using Some assms(1) ws_dom_const by fastforce
  next
    case s2: (Some tr2)
    then show ?thesis
    proof (cases tr2)
      case (Leaf ts)
      then show ?thesis
        unfolding complete_storage_from_position_def
      proof (intro allI impI)
        fix t1 p1
        assume h0: \<open>t1 \<in> to_set (insert_aux (SymbolNode m) (Fun f []) t0)\<close>
        assume h1: \<open>path_of_term t1 (p @ p1)\<close>
        consider (a) \<open>t1 = t0\<close>
              |  (b) \<open>t1 \<in> to_set (SymbolNode m)\<close>
          by (meson assms(1) h0 in_mono insertE insert_aux_subset)
        then show \<open>\<exists>ts1. subtrie_at_path (insert_aux (SymbolNode m) (Fun f []) t0) p1 (Leaf (insert t1 ts1))\<close>
        proof cases
          case a
          then have \<open>p1 = [(F f 0,0)]\<close>
            by (metis assms(2) h1 path_const path_of_subterm)
          then show ?thesis using h1 a Leaf s2 Some
            by (simp, meson fmupd_lookup subtrie_at_path_empty subtrie_at_path_step_simp)
        next
          case b
          then obtain ts1 where h2: \<open>subtrie_at_path (SymbolNode m) p1 (Leaf (insert t1 ts1))\<close>
            by (meson assms(3) h1 complete_storage_from_position_def)
          then have \<open>p1 \<noteq> []\<close>
            using subtrie_at_nil by auto
          then obtain s i ps where h3: \<open>p1 = (s, i) # ps\<close>
            by (metis old.prod.inject delete_aux.cases)
          then show ?thesis
          proof (cases \<open>s = F f 0\<close>)
            case True
            then have h4: \<open>i = 0 \<and> ps = []\<close>
              by (metis h1 h3 end_path_const)
            then have h5: \<open>p1 = [(F f 0,0)]\<close>
              using True h3 by blast
            then obtain s where t1: \<open>insert t0 ts = insert t1 s\<close>
              using Some s2 h2 h4 Leaf True assms  
              by (metis (no_types, lifting) insert_absorb insert_iff subtrie_entry_to_set to_set.simps(1))
            then show ?thesis
              by (simp add: Some s2 h5, metis (no_types, opaque_lifting) Leaf fmupd_lookup insert_leaf.simps(1) subtrie_at_path.simps)
          next
            case False
            obtain tr3 m3 where \<open>m $$ s = Some tr3 \<and> tr3 $$ i = Some m3 \<and> subtrie_at_path m3 ps (Leaf (insert t1 ts1))\<close>
              by (metis h2 h3 subtrie_cons)
            then have \<open>subtrie_at_path (insert_aux (SymbolNode m) (Fun f []) t0) p1 (Leaf (insert t1 ts1))\<close>
              by (simp add: h3, metis False fmupd_lookup subtrie_at_path_step_simp)
            then show ?thesis
              by meson 
          qed
        qed
      qed
    next
      case (SymbolNode m3)
      then show ?thesis
        using Some assms(1) s2 ws_dom_const by fastforce 
    qed
  qed
qed 

lemma exists_term_at_end_path: 
  assumes \<open>path_of_term t ((F f n, b) # list)\<close>
      and \<open>k < n\<close> 
    shows \<open>\<exists>list2. path_of_term t ((F f n, k) # list2)\<close> 
proof (cases t)
  case (Var x)
  then show ?thesis  using assms by(simp add: path_var)
next
  case (Fun f f_args)
  then show ?thesis
  proof (cases f_args)
    case Nil
    then show ?thesis using assms 
      by (simp add: Fun path_const)
  next
    case (Cons a f_args')
    then show ?thesis using assms Fun path_func 
      by (metis exists_path fst_conv length_Cons list.distinct(1) list.sel(1) path_of_term_func symbol.inject)
  qed
qed

lemma insert_preserves_complete:
  assumes \<open>well_structured f_args\<close>
      and \<open>subterm_at_path t p t'\<close>
      and \<open>complete_storage_from_position f_args p\<close>
    shows \<open>complete_storage_from_position (insert_aux f_args t' t) p\<close>
  using assms
proof (induction f_args t' t arbitrary:p rule:insert_aux.induct)
  case (1 s t t0)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x t0)
  then show ?case 
    by (meson complete_var)
next
  case (3 m f t0)
  then show ?case
    by (meson complete_const)
next
  case (4 m f a f_args t0)
  then show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    let ?m' = \<open>update_entries {$$} [0..<length (a # f_args)]
         (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined)
         empty_trie\<close>
    have dom': \<open>fmdom'?m' = {..<length (a # f_args)}\<close>
      by (simp add: atLeast_upt update_entries_dom)
    have h0: \<open>\<And>i. i < length (a # f_args) \<Longrightarrow> complete_storage_from_position (insert_aux empty_trie ((a # f_args) ! i) t0) (p @ [( F f (length (a # f_args)), i)])\<close>
      by (metis "4.IH" "4.prems"(2) complete_storage_from_position_def fmempty_lookup option.distinct(1) subsubterm_at_path
          to_set_exists_entry well_structured_empty_trie)
    then have \<open>complete_storage_from_position (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p\<close>
      unfolding complete_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1
      assume \<open>t1 \<in> to_set (SymbolNode {F f (length (a # f_args)) $$:= ?m'})\<close>
      then obtain tr2 j where h1: \<open>?m' $$ j = Some tr2 \<and> t1 \<in> to_set tr2 \<and> j < length (a # f_args)\<close>
        using fmran'_singleton [of \<open>F f (length (a # f_args))\<close>  ?m'] dom' by fastforce
      then have defxa: \<open>tr2 = insert_aux empty_trie ((a # f_args) ! j) t0\<close>
        using insert_none_image by fastforce
      then have h2: \<open>t1 = t0\<close>
        by (metis insert_aux_subset h1 empty_iff in_mono insert_iff no_subtrie_in_empty_trie non_empty_to_set_subtrie well_structured_empty_trie)
      assume h3: \<open>path_of_term t1 (p @ p1)\<close>
      then have \<open>path_of_term (Fun f (a # f_args)) p1\<close>
        using h2 path_of_subterm "4.prems"(2) by fast
      then obtain k ps where h4: \<open>p1 = ((F f (length (a # f_args))), k) # ps \<and> k < length (a # f_args) \<and> path_of_term ((a # f_args) ! k) ps\<close>
        using path_of_term.simps [of \<open>Fun f (a # f_args)\<close> p1] by blast
      then have \<open>path_of_term t0 (p @ [(F f (length (a # f_args)), k)] @ ps)\<close> using h2 h3 by force
      moreover have \<open>t0 \<in> to_set (insert_aux empty_trie ((a # f_args) ! k) t0)\<close>
        by (simp add: insert_aux_adds_element)
      ultimately obtain ts where \<open>subtrie_at_path (insert_aux empty_trie ((a # f_args) ! k) t0) ps (Leaf (insert t0 ts))\<close>
        using h0 [of k] h4 unfolding complete_storage_from_position_def by auto
      moreover have \<open>?m' $$ k = Some (insert_aux empty_trie ((a # f_args) ! k) t0)\<close>
        using h4 by (simp add: rew_upd_entries_none)
      ultimately show \<open>\<exists>ts. subtrie_at_path (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p1 (Leaf (insert t1 ts))\<close> using h2 h4
        by (smt (verit, best) fmupd_lookup subtrie_at_path.simps)
    qed
    then show ?thesis using elim_complete_fp None "4.prems"(3) by auto
  next
    case (Some m2)
    let ?m' = \<open>update_entries m2 [0..<length (a # f_args)]
         (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined)
         empty_trie\<close>
    have domm2: \<open>fmdom' m2 = {0..<length (a # f_args)}\<close>
      by (metis ws_fmdom' set_upt Some "4.prems"(1) atLeast_upt list.simps(3))
    then  have dom': \<open>fmdom'?m' = {0..<length (a # f_args)}\<close>
      using update_entries_dom by (metis atLeastLessThan_upt sup.idem)
    have fmran_image: \<open>\<And>i. i < length (a # f_args) \<Longrightarrow> ?m' $$ i = Some (insert_aux (m2 $$! i) ((a # f_args) ! i) t0)\<close>
      by (simp add: domm2 insert_some_image)
    have h0: \<open>\<And>i tr2. i < length (a # f_args) \<Longrightarrow> m2 $$ i = Some tr2 \<Longrightarrow> complete_storage_from_position (insert_aux tr2 ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
    proof - 
      fix i tr2
      assume h1: \<open>i < length (a # f_args)\<close>
         and h2: \<open>m2 $$ i = Some tr2\<close> 
      then have h3: \<open>well_structured tr2\<close> 
        using Some h1 "4.prems"(1) ws_subtree by fastforce
      have h4: \<open>subterm_at_path t0 (p @ [( F f (length (a # f_args)), i)]) ((a # f_args) ! i)\<close>
        using "4.prems"(2) h1 subsubterm_at_path by fastforce 
      have \<open>complete_storage_from_position tr2 (p @ [(F f (length (a # f_args)), i)])\<close>
        by (metis "4.prems"(3) h2 Some complete_storage_from_position_subtrie)
      then show \<open>complete_storage_from_position (insert_aux tr2 ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
        using 4 h1 h3 h4 by auto
    qed
    show ?thesis unfolding complete_storage_from_position_def
    proof (intro allI impI)
      fix t1 p1
      assume h1: \<open>t1 \<in> to_set (insert_aux (SymbolNode m) (Fun f (a # f_args)) t0)\<close>
      assume h2: \<open>path_of_term t1 (p @ p1)\<close>
      then obtain s i ps where h3: \<open>p1 = (s, i) # ps\<close>
        by (metis "4.prems"(2) surj_pair sub_path_not_path append.right_neutral neq_Nil_conv)
      then show \<open>\<exists>ts. subtrie_at_path (insert_aux (SymbolNode m) (Fun f (a # f_args)) t0) p1 (Leaf (insert t1 ts))\<close>
      proof (cases \<open>s = F f (length (a # f_args))\<close>)
        case True
        then have h4: \<open>i < length (a # f_args)\<close>
          using h2 h3 by (simp add: path_of_term_element)
        then obtain tr2 where h5: \<open>m2 $$ i = Some tr2\<close> using domm2 fmlookup_dom'_iff by force
        then have \<open>well_structured tr2\<close>
          by (metis "4.prems"(1) Some length_greater_0_conv list.distinct(1) ws_subtree)
        then have \<open>t1 \<in> to_set (insert_aux tr2 ((a # f_args) ! i) t0)\<close>
          by (smt (verit, best) "4.prems"(1,3) Some True complete_storage_from_position_def h1 h2 h3 h5 insert_aux_adds_element insert_aux_keeps_elements insert_aux_subset insert_iff
              subsetD subtrie_entry_to_set)
        moreover have \<open>complete_storage_from_position (insert_aux tr2 ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
          using h0 [of i] h3 h4 h5 by force
        ultimately obtain ts where \<open>subtrie_at_path (insert_aux tr2 ((a # f_args) ! i) t0) ps (Leaf (insert t1 ts))\<close>
          using True h2 h3 unfolding complete_storage_from_position_def by auto
        then have \<open>subtrie_at_path (SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))) p1 (Leaf (insert t1 ts))\<close>
          by (metis (no_types, lifting) h4 fmran_image fmupd_lookup True h3 h5 option.sel subtrie_at_path_step_simp)
        moreover have \<open>insert_aux (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))\<close>
          using Some by auto
        ultimately show ?thesis by auto
      next
        case False
        let ?m' = \<open>update_entries m2 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then insert_aux tr ((a # f_args) ! i) t0 else undefined) empty_trie\<close>
        obtain ts where \<open>subtrie_at_path (SymbolNode m) p1 (Leaf (insert t1 ts))\<close>
          by (metis False "4.prems"(1-3) path_func path_of_subterm insert_aux_subset add.right_neutral add_Suc_right complete_storage_from_position_def fst_conv h1 h2 h3 in_mono insert_iff list.sel(1) list.size(4))
        then obtain m3 tr2 where \<open>m $$ s = Some m3 \<and> m3 $$ i = Some tr2 \<and> subtrie_at_path tr2 ps (Leaf (insert t1 ts))\<close>
          using subtrie_at_path.simps [of \<open>SymbolNode m\<close> p1 \<open>Leaf (insert t1 ts)\<close>] h3 by blast
        then have \<open>subtrie_at_path (SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))) p1 (Leaf (insert t1 ts))\<close>
          using h3 False subtrie_at_path_step [of \<open>m(F f (length (a # f_args)) $$:= ?m')\<close> s m3 i tr2 ps \<open>Leaf (insert t1 ts)\<close>] by fastforce
        then show ?thesis using Some by auto
      qed
    qed
  qed
qed

subsection \<open>Term removal\<close>

fun remove_leaf :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) trie option\<close> where
  \<open>remove_leaf (Leaf ts) t = (if ts = {t} then None else Some (Leaf (ts - {t})))\<close>
| \<open>remove_leaf (SymbolNode m) t = undefined\<close>

function (sequential) remove_aux :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) trie option\<close> where
  \<open>remove_aux (Leaf ts) t t0 = undefined\<close>
| \<open>remove_aux (SymbolNode m) (Var x) t0 =
   (let nm = update_or_remove_entry m Star (\<lambda>m2. let nm2 = update_or_remove_entry m2 0 (\<lambda>tr. remove_leaf tr t0)
                                                 in if nm2 = {$$} then None else Some nm2)
    in if nm = {$$} then None else Some (SymbolNode nm))\<close>
| \<open>remove_aux (SymbolNode m) (Fun f []) t0 = 
   (let nm = update_or_remove_entry m (F f 0) (\<lambda>m2. let nm2 = update_or_remove_entry m2 0 (\<lambda>tr. remove_leaf tr t0)
                                                    in if nm2 = {$$} then None else Some nm2)
    in if nm = {$$} then None else Some (SymbolNode nm))\<close>
| \<open>remove_aux (SymbolNode m) (Fun f f_args) t0 =
   (let nm = update_or_remove_entry m (F f (length f_args)) (\<lambda>m2. let nm2 = update_or_remove_entries m2 [0..<length f_args]
                                                                                 (\<lambda>i tr. if i < length f_args
                                                                                         then remove_aux tr (f_args ! i) t0
                                                                                         else undefined)
                                                                       in if nm2 = {$$} then None else Some nm2)
    in if nm = {$$} then None else Some (SymbolNode nm))\<close>
  by pat_completeness auto
termination
proof (relation \<open>measure (\<lambda>(p, q, r). depth q)\<close>)
  show \<open>wf (measure (\<lambda>(p, q, r). depth q))\<close> by blast
next
  show \<open>\<And>m f a f_args t0 x xa xb. xa < length (a # f_args) \<Longrightarrow> ((xb, (a # f_args) ! xa, t0), SymbolNode m, Fun f (a # f_args), t0) \<in> measure (\<lambda>(p, q, r). depth q)\<close>
    by (clarsimp; metis List.finite_set Max_ge finite_imageI image_eqI image_insert le_imp_less_Suc length_Cons list.simps(15) nth_mem)
qed

fun remove_term :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) trie\<close> where
  \<open>remove_term tr t t0 = (case remove_aux tr t t0 of Some x \<Rightarrow> x | None \<Rightarrow> empty_trie)\<close>

lemma update_or_remove_entries_nth:
  assumes \<open>fmdom' m = {0..<length (a # f_args)}\<close>
      and \<open>k < length (a # f_args)\<close>
    shows \<open>update_or_remove_entries m [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined) $$ k = remove_aux (m $$! k) ((a # f_args) ! k) t0\<close> 
  by (smt (verit) assms atLeastLessThan_iff distinct_upt fmdom'_notI option.collapse set_upt update_or_remove_entries_some zero_order(1))

lemma exists_in_non_fmempty:
  assumes \<open>m \<noteq> {$$}\<close>
  shows \<open>\<exists>x\<in>fmdom' m. \<exists>z. m $$ x = Some z\<close>
  using assms by (metis fmap_ext fmdom'I fmempty.rep_eq not_Some_eq)

lemma remove_keeps_elements:
  assumes \<open>well_structured tr\<close>
    shows \<open>to_set tr - {t0} \<subseteq> to_set (remove_term tr t t0)\<close>
proof
  fix u
  assume \<open>u \<in> to_set tr - {t0}\<close>
  then show \<open>u \<in> to_set (remove_term tr t t0)\<close>
    using assms
  proof (induction tr t t0 rule: remove_aux.induct)
    case (1 ts t t0)
    then show ?case
      using well_structured.simps by blast
  next
    case (2 m x t0)
    then obtain s m2 i tr where h0: \<open>m $$ s = Some m2 \<and> m2 $$ i = Some tr \<and> u \<in> to_set tr \<and> u \<noteq> t0\<close>
      using to_set_exists_entry by blast
    show ?case
    proof (cases \<open>s = Star\<close>)
      case True
      then obtain ts where h1: \<open>i = 0 \<and> tr = Leaf ts \<and> u \<in> ts\<close> using h0
        by (metis "2.prems"(2) fmdom'I option.sel singletonD to_set.elims trie.distinct(1) ws_dom_var)
      then have h2: \<open>remove_leaf tr t0 \<noteq> None\<close>
        using h0 by auto
      then have \<open>u \<in> to_set (SymbolNode (m(s $$:= m2(0 $$:= Leaf (ts - {t0})))))\<close>
        by (metis h0 entry_to_set fmupd_lookup to_set.simps(1) insert_iff insert_Diff_single h1)
      then show ?thesis using h0 h1 h2 True by auto
    next
      case False
      then have \<open>\<And>v0. m(Star $$:= v0) $$ s = Some m2\<close> using h0 by auto
      then have h1: \<open>\<And>v0. u \<in> to_set (SymbolNode (m(Star $$:= v0)))\<close> using h0 entry_to_set by blast
      have \<open>fmdrop Star m $$ s = Some m2\<close> using h0 False by auto
      then have h2: \<open>u \<in> to_set (SymbolNode (fmdrop Star m))\<close> using h0 entry_to_set by blast
      have \<open>u \<in> to_set (SymbolNode m) \<and> u \<noteq> t0\<close> using 2 by auto
      then show ?thesis
         by (simp, smt (verit, del_insts) h1 h2 option.case_eq_if option.simps(5))
    qed
  next
    case (3 m f t0)
    then obtain s m2 i tr where h0: \<open>m $$ s = Some m2 \<and> m2 $$ i = Some tr \<and> u \<in> to_set tr\<close>
      using to_set_exists_entry by blast
    show ?case
    proof (cases \<open>s = F f 0\<close>)
      case True
      then obtain ts where h1: \<open>i = 0 \<and> tr = Leaf ts \<and> u \<in> ts\<close> using h0
        by (metis "3.prems"(2) fmdom'I option.sel singletonD to_set.elims trie.distinct(1) ws_dom_const)
      then have h2: \<open>remove_leaf tr t0 \<noteq> None\<close>
        using "3.prems"(1) by auto
      then have \<open>u \<in> to_set (SymbolNode (m(s $$:= m2(0 $$:= Leaf (ts - {t0})))))\<close>
        by (metis entry_to_set fmupd_lookup to_set.simps(1) "3.prems"(1) h1 Diff_iff)
      then show ?thesis using h0 h1 h2 True by auto
    next
      case False
      then have \<open>\<And>v0. m(F f 0 $$:= v0) $$ s = Some m2\<close> using h0 by auto
      then have h1: \<open>\<And>v0. u \<in> to_set (SymbolNode (m(F f 0 $$:= v0)))\<close> using h0 entry_to_set by blast
      have \<open>(fmdrop (F f 0) m) $$ s = Some m2\<close> using h0 False by auto
      then have h2: \<open>u \<in> to_set (SymbolNode (fmdrop (F f 0) m))\<close> using h0 entry_to_set by blast
      have \<open>u \<in> to_set (SymbolNode m) \<and> u \<noteq> t0\<close> using 3 by auto
      then show ?thesis
        by (simp, smt (verit, del_insts) h1 h2 option.case_eq_if option.simps(5))
    qed
  next
    case (4 m f a f_args t0)
    then obtain s m2 i tr where h0: \<open>m $$ s = Some m2 \<and> m2 $$ i = Some tr \<and> u \<in> to_set tr\<close>
      using to_set_exists_entry by blast
    then show ?case
    proof (cases \<open>s = F f (length (a # f_args))\<close>)
      case True
      then have h1: \<open>i < length (a # f_args)\<close> using h0
        using "4.prems"(2) ws_dom_fun2 by force
      then have \<open>well_structured tr\<close> using "4.prems"(2) h0 ws_subtree True by fast
      then have \<open>u \<in> to_set (remove_term tr ((a # f_args) ! i) t0)\<close> using 4 h0 h1 by blast
      then obtain tr2 where h2: \<open>remove_aux tr ((a # f_args) ! i) t0 = Some tr2 \<and> u \<in> to_set tr2\<close>
        by (metis remove_term.simps exists_leaf no_subtrie_in_empty_trie option.case_eq_if option.collapse)
      let ?upre = \<open>update_or_remove_entries m2 [0..<Suc (length f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
      have h3: \<open>?upre $$ i = Some tr2 \<and> u \<in> to_set tr2\<close>
        using h0 h1 h2 update_or_remove_entries_some [of \<open>[0..<Suc (length f_args)]\<close> i m2 tr] by auto
      then have h4: \<open>u \<in> to_set (SymbolNode (m(s $$:= ?upre)))\<close>
        using entry_to_set [of \<open>m(s $$:= ?upre)\<close> s ?upre i tr2 u] by auto
      have \<open>?upre \<noteq> {$$}\<close> using h3 by auto
      then show ?thesis using h0 h4 True by auto
    next
      case False
      then have \<open>\<And>v0. m(F f (Suc (length f_args)) $$:= v0) $$ s = Some m2\<close> using h0 by auto
      then have h1: \<open>\<And>v0. u \<in> to_set (SymbolNode (m(F f (Suc (length f_args)) $$:= v0)))\<close> using h0 entry_to_set by blast
      have \<open>(fmdrop (F f (Suc (length f_args))) m) $$ s = Some m2\<close> using h0 False by auto
      then have h2: \<open>u \<in> to_set (SymbolNode (fmdrop (F f ((Suc (length f_args)))) m))\<close> using h0 entry_to_set by blast
      have \<open>u \<in> to_set (SymbolNode m) \<and> u \<noteq> t0\<close> using 4 by auto
      then show ?thesis
        by (simp, smt (verit, del_insts) h1 h2 option.case_eq_if option.simps(5))
    qed
  qed
qed

lemma remove_term_subset:
  assumes \<open>well_structured tr\<close>
      and \<open>u \<in> to_set (remove_term tr t t0)\<close>
    shows \<open>u \<in> to_set tr\<close>
  using assms 
proof (induction tr t t0  rule: remove_aux.induct)
  case (1 s t t0)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x t0)
  then obtain m2 where h0: \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode m2\<close>
    by (smt (verit, ccfv_SIG) option.simps(4,5) remove_aux.simps(2) remove_term.elims)
  show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    then have \<open>m = m2\<close>
      by (smt (verit, ccfv_SIG) h0 option.simps(4,5) remove_aux.simps(2) remove_term.simps trie.sel(3) update_or_remove_entry.simps)
    then show ?thesis using h0 2 by auto
  next
    case (Some m3)
    then obtain ts where h1: \<open>m3 $$ 0 = Some (Leaf ts)\<close>
      using "2.prems"(1) ws_dom_var by blast
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then consider (a) \<open>m2 = fmdrop Star m\<close>
                  | (b) \<open>m2 = m(Star $$:= fmdrop 0 m3)\<close>
        using Some h0 h1
        by (simp, smt (verit, best) option.simps(4,5) trie.inject(2))
      then show ?thesis
      proof (cases)
        case a
        then show ?thesis using 2 h0
          by (metis entry_to_set fmlookup_drop option.distinct(1) to_set_exists_entry)
      next
        case b
        then show ?thesis using 2 h0
          by (metis (mono_tags, lifting) Diff_iff Some entry_to_set fmdom'_drop fmdom'_notD fmupd_lookup option.distinct(1) option.sel to_set_exists_entry ws_dom_var)
      qed
    next
      case False
      then have \<open>m2 = m(Star $$:= m3(0 $$:= Leaf (ts - {t0})))\<close>
        using Some h0 h1 by simp
      then show ?thesis using 2 h0
        by (smt (verit, ccfv_threshold) Diff_empty Diff_insert0 Some entry_to_set fmupd_lookup h1 insert_Diff insert_iff option.inject to_set.simps(1) to_set_exists_entry)
    qed
  qed
next
  case (3 m f t0)
  then obtain m2 where h0: \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode m2\<close>
    by (smt (verit, best) option.case_eq_if option.sel remove_aux.simps(3) remove_term.simps)
  show ?case
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    then have \<open>m = m2\<close>
      by (smt (verit, ccfv_SIG) h0 option.simps(4,5) remove_aux.simps(3) remove_term.simps trie.sel(3) update_or_remove_entry.simps)
    then show ?thesis using h0 3 by auto
  next
    case (Some m3)
    then obtain ts where h1: \<open>m3 $$ 0 = Some (Leaf ts)\<close>
      using "3.prems"(1) ws_dom_const by metis
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then consider (a) \<open>m2 = fmdrop (F f 0) m\<close>
        | (b) \<open>m2 = m(F f 0 $$:= fmdrop 0 m3)\<close>
        using Some h0 h1 by (simp, smt (verit, best) option.simps(4,5) trie.sel(3))
      then show ?thesis
      proof (cases)
        case a
        then show ?thesis using 3 h0
          by (metis entry_to_set fmlookup_drop option.distinct(1) to_set_exists_entry)
      next
        case b
        then show ?thesis using 3 h0
          by (metis (mono_tags, lifting) Diff_iff Some entry_to_set fmdom'_drop fmdom'_notD fmupd_lookup option.distinct(1) option.sel to_set_exists_entry ws_dom_const)
      qed
    next
      case False
      then have \<open>m2 = m(F f 0 $$:= m3(0 $$:= Leaf (ts - {t0})))\<close>
        using Some h0 h1 by simp
      then show ?thesis using 3 h0
        by (smt (verit, ccfv_threshold) Diff_empty Diff_insert0 Some entry_to_set fmupd_lookup h1 insert_Diff insert_iff option.inject to_set.simps(1) to_set_exists_entry)
    qed
  qed
next
  case (4 m f a f_args t0)
  then obtain m2 where h0: \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode m2\<close>
    by (smt (verit, best) option.case_eq_if option.sel remove_aux.simps(4) remove_term.simps)
  show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    then have \<open>m = m2\<close>
      by (smt (verit, ccfv_SIG) h0 option.simps(4,5) remove_aux.simps(4) remove_term.simps trie.sel(3) update_or_remove_entry.simps)
    then show ?thesis using h0 4 by auto
  next
    case (Some m3)
    let ?m' = \<open>update_or_remove_entries m3 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
    have domm3: \<open>fmdom' m3 = {0..<length (a # f_args)}\<close>
      by (metis "4.prems"(1) Some atLeast_upt list.distinct(1) set_upt ws_fmdom')
    then have domm: \<open>fmdom' ?m' \<subseteq> fmdom' m3\<close>
      using update_or_remove_entries_dom by force
    then have in_d: \<open>\<And>i. i \<in> fmdom' ?m' \<Longrightarrow> ?m' $$ i = remove_aux (m3 $$! i) ((a # f_args) ! i) t0\<close>
      by (metis (no_types, lifting) domm3 ext atLeastLessThan_iff subsetD update_or_remove_entries_nth)
    show ?thesis
    proof (cases \<open>?m' = {$$}\<close>)
      case True
      then show ?thesis
        using "4.prems"(2) True Some
        by (auto simp add: Let_def split: if_splits; metis (no_types, lifting) fmlookup_drop fmlookup_ran'_iff option.discI)
    next
      case False
      obtain s m1 tr2 where r: \<open>m(F f (length (a # f_args)) $$:= ?m') $$ s = Some m1 \<and> tr2 \<in> fmran' m1 \<and> u \<in> to_set tr2\<close>
        using "4.prems"(2) Some False by auto
      then show ?thesis 
      proof (cases \<open>s = F f (length (a # f_args))\<close>)
        case True
        then have g: \<open>m1 = ?m'\<close>
          using r by auto
        obtain m4 i where t0: \<open>m1 $$ i = Some m4\<close> and t2: \<open>u \<in> to_set m4\<close>
          using r by blast
        then have hj: \<open>i < length (a # f_args)\<close>
          using g domm domm3 by force
        then have th0: \<open>m4 = remove_term (m3 $$! i) ((a # f_args) ! i) t0\<close>
          using t0 fmdom'I in_d by (auto simp add: fmlookup_dom'_iff g)
        then show ?thesis
          using "4.prems"(2) True r t0 t2
          by (metis (no_types, lifting) "4.IH" "4.prems"(1) Some entry_to_set fmdom'_notI hj length_Cons length_greater_0_conv list.distinct(1) option.collapse th0 ws_dom_fun ws_subtree)
      next
        case False
        then show ?thesis
          using r entry_to_set by fastforce
      qed
    qed
  qed
qed

lemma remove_deletes_element:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path t0 p t\<close> 
      and \<open>remove_aux tr t t0 = Some tr2\<close>
    shows \<open>t0 \<notin> to_set tr2\<close>
  using assms
proof (induction tr t t0 arbitrary: p tr2 rule: remove_aux.induct)
  case (1 ts t t0)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x t0)
  have h0: \<open>path_of_term t0 (p @ [(Star, 0)])\<close>
    by (meson "2.prems"(3) path_var subterm_at_path_path_of_term)
  then show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    then show ?thesis
      using 2
      by (clarsimp, metis exists_leaf option.distinct(1) option.inject path_var sound_storage_from_position_def path_of_subterm subtrie_cons)
  next
    case (Some m2)
    then obtain ts where h1: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (metis ws_dom_var "2.prems"(1))
    have h2: \<open>\<And>m3 tr3. m3 \<in> fmran' (fmdrop Star m) \<Longrightarrow> tr3 \<in> fmran' m3 \<Longrightarrow> t0 \<in> to_set tr3 \<Longrightarrow> False\<close>
    proof (elim fmran'E)
      fix m3 tr3 s i
      assume \<open>t0 \<in> to_set tr3\<close> and \<open>fmdrop Star m $$ s = Some m3\<close> and \<open>m3 $$ i = Some tr3\<close>
      then have \<open>m $$ s = Some m3 \<Longrightarrow> s = Star\<close>
        by (smt (verit, del_insts) "2.prems"(2,3) h0 sound_storage_from_position_def path_var exists_leaf [of t0 tr3] list.inject path_var [of x p] prod.sel(1) path_of_subterm [of t0 p \<open>Var x\<close>] subtrie_at_path_step_simp)
      then show False
        by (metis \<open>fmdrop Star m $$ s = Some m3\<close> option.distinct(1) fmlookup_drop)
    qed
    show ?thesis    
    proof (cases \<open>ts = {t0}\<close>)
      case True
      have \<open>fmdrop 0 m2 = {$$}\<close>
        by (metis fmdrop_set_fmdom fmdrop_set_single Some ws_dom_var "2.prems"(1))
      then have \<open>tr2 = SymbolNode (fmdrop Star m)\<close> using "2.prems"(4)
        by (clarsimp simp add: Let_def Some h1 True split: if_splits)
      then show ?thesis using h2 by auto
    next
      case False
      then have h0: \<open>tr2 = SymbolNode (m(Star $$:= m2(0 $$:= Leaf (ts - {t0}))))\<close> using "2.prems"(4)
        by (clarsimp simp add: Let_def Some h1 split: if_splits)
      then have \<open>t0 \<in> to_set tr2 \<Longrightarrow> t0 \<in> to_set (SymbolNode (fmdrop Star m))\<close>
      proof -
        assume \<open>t0 \<in> to_set tr2\<close>
        then obtain s i m4 tr4 where h3: \<open>m(Star $$:= m2(0 $$:= Leaf (ts - {t0}))) $$ s = Some m4 \<and> m4 $$ i = Some tr4 \<and> t0 \<in> to_set tr4\<close> using h0 by force
        then have \<open>s \<noteq> Star\<close>
          by (metis "2.prems"(1) to_set.simps(1) Diff_idemp Diff_insert_absorb Some fmdom'_notD fmupd_lookup mk_disjoint_insert option.distinct(1) option.sel singletonD ws_dom_var)
        then show ?thesis
          by (metis (mono_tags, lifting) h3 entry_to_set fmlookup_drop fmupd_lookup)
      qed
      then show ?thesis using h2 by auto
    qed 
  qed
next
  case (3 m f t0)
  have h0: \<open>path_of_term t0 (p @ [(F f 0, 0)])\<close>
    by (meson "3.prems"(3) path_const subterm_at_path_path_of_term)
  then show ?case 
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    then show ?thesis using 3
      by (clarsimp, metis exists_leaf option.distinct(1) option.inject path_const sound_storage_from_position_def path_of_subterm subtrie_cons)
  next
    case (Some m2)
    then obtain ts where h1: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (meson "3.prems"(1) ws_dom_const)
    have h2: \<open>\<And>m3 tr3. m3 \<in> fmran' (fmdrop (F f 0) m) \<Longrightarrow> tr3 \<in> fmran' m3 \<Longrightarrow> t0 \<in> to_set tr3 \<Longrightarrow> False\<close>
    proof (elim fmran'E)
      fix m3 tr3 s i
      assume \<open>t0 \<in> to_set tr3\<close> and \<open>fmdrop (F f 0) m $$ s = Some m3\<close> and \<open>m3 $$ i = Some tr3\<close>
      then have \<open>m $$ s = Some m3 \<Longrightarrow> s = F f 0\<close>
        by (smt (verit, best) "3.prems"(2,3) h0 sound_storage_from_position_def path_var exists_leaf [of t0 tr3] list.inject path_const [of f] prod.sel(1) path_of_subterm [of t0 p] subtrie_at_path_step_simp subtrie_at_path_step)
      then show False
        by (metis \<open>fmdrop (F f 0) m $$ s = Some m3\<close> fmlookup_drop option.distinct(1))
    qed
    show ?thesis     
    proof (cases \<open>ts = {t0}\<close>)
      case True
      have \<open>fmdrop 0 m2 = {$$}\<close>
        by (metis "3.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single ws_dom_const)  
      then have \<open>tr2 = SymbolNode (fmdrop (F f 0) m)\<close> using "3.prems"(4)
        by (clarsimp simp add: Let_def Some h1 True split: if_splits)
      then show ?thesis using h2 by auto
    next
      case False
      then have h0: \<open>tr2 = SymbolNode (m(F f 0 $$:= m2(0 $$:= Leaf (ts - {t0}))))\<close> using "3.prems"(4)
        by (clarsimp simp add: Let_def Some h1 split: if_splits)
      then have \<open>t0 \<in> to_set tr2 \<Longrightarrow> t0 \<in> to_set (SymbolNode (fmdrop (F f 0) m))\<close>
      proof -
        assume \<open>t0 \<in> to_set tr2\<close>
        then obtain s i m4 tr4 where h3: \<open>m(F f 0 $$:= m2(0 $$:= Leaf (ts - {t0}))) $$ s = Some m4 \<and> m4 $$ i = Some tr4 \<and> t0 \<in> to_set tr4\<close> using h0 by force
        then have \<open>s \<noteq> F f 0\<close>
          by (metis "3.prems"(1) to_set.simps(1) Diff_idemp Diff_insert_absorb Some fmdom'_notD fmupd_lookup mk_disjoint_insert option.distinct(1) option.sel singletonD ws_dom_const)
        then show ?thesis
          by (metis (mono_tags, lifting) h3 entry_to_set fmlookup_drop fmupd_lookup)
      qed
      then show ?thesis using h2 by auto
    qed
  qed
next
  case (4 m f a f_args t0)
  then show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    then have \<open>tr2 = SymbolNode m\<close>
      using remove_aux.simps(4) [of m f a f_args t0] update_or_remove_entry.simps [of m \<open>F f (length (a # f_args))\<close>]
      by (smt (verit, best) "4.prems"(4) option.distinct(1) option.inject option.simps(4))
    moreover have \<open>t0 \<notin> to_set (SymbolNode m)\<close>
    proof
      assume \<open>t0 \<in> to_set (SymbolNode m)\<close>
      then obtain ts p2 where \<open>subtrie_at_path (SymbolNode m) p2 (Leaf (insert t0 ts))\<close> using exists_leaf by blast
      then obtain s i ps where h: \<open>subtrie_at_path (SymbolNode m) ((s, i) # ps) (Leaf (insert t0 ts))\<close> using subtrie_at_path.simps [of \<open>SymbolNode m\<close> p2 \<open>Leaf (insert t0 ts)\<close>] by auto
      then have \<open>path_of_term t0 (p @ (s, i) # ps)\<close> using sound_storage_from_position_def "4.prems"(2) by blast
      then have \<open>s = F f (length (a # f_args))\<close>
        by (metis "4.prems"(3) length_Cons list.sel(1) path_func path_of_subterm prod.sel(1))
      then show False
        using None h subtrie_cons by fastforce
    qed
    ultimately show ?thesis by auto
  next
    case (Some m2)
    let ?m' = \<open>update_or_remove_entries m2 [0..< length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
    show ?thesis
    proof (cases \<open>?m' = {$$}\<close>)
      case True
      then have \<open>tr2 = SymbolNode (fmdrop (F f (length (a # f_args))) m)\<close>
        using "4.prems"(4) Some by (simp add: Let_def split: if_splits)
      moreover have \<open>t0 \<notin> to_set (SymbolNode (fmdrop (F f (length (a # f_args))) m))\<close>
      proof
        assume \<open>t0 \<in> to_set (SymbolNode (fmdrop (F f (length (a # f_args))) m))\<close>
        then obtain ts p2 where \<open>subtrie_at_path (SymbolNode (fmdrop (F f (length (a # f_args))) m)) p2 (Leaf (insert t0 ts))\<close> using exists_leaf by blast
        then obtain s i ps where h: \<open>subtrie_at_path (SymbolNode (fmdrop (F f (length (a # f_args))) m)) ((s, i) # ps) (Leaf (insert t0 ts))\<close>
          using subtrie_at_path.simps [of \<open>SymbolNode (fmdrop (F f (length (a # f_args))) m)\<close> p2 \<open>Leaf (insert t0 ts)\<close>] by auto
        then have \<open>subtrie_at_path (SymbolNode m) ((s, i) # ps) (Leaf (insert t0 ts))\<close>
          by (smt (verit, best) fmlookup_drop option.distinct(1) subtrie_at_path.simps subtrie_cons)
        then have \<open>path_of_term t0 (p @ (s, i) # ps)\<close> using sound_storage_from_position_def "4.prems"(2) by blast
        then have \<open>s = F f (length (a # f_args))\<close>
          by (metis "4.prems"(3) length_Cons list.sel(1) path_func path_of_subterm prod.sel(1))
        then show False using h subtrie_cons by fastforce
      qed
      ultimately show ?thesis by auto
    next
      case False
      then have h0: \<open>tr2 = SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))\<close>
        using "4.prems"(4) Some by (simp add: Let_def split: if_splits)
      moreover have \<open>t0 \<notin> to_set (SymbolNode (m(F f (length (a # f_args)) $$:= ?m')))\<close>
      proof
        assume \<open>t0 \<in> to_set (SymbolNode (m(F f (length (a # f_args)) $$:= ?m')))\<close>
        then obtain s i m3 tr3 where h1: \<open>(m(F f (length (a # f_args)) $$:= ?m')) $$ s = Some m3 \<and> m3 $$ i = Some tr3 \<and> t0 \<in> to_set tr3\<close>
          by fastforce
        show False
        proof (cases \<open>s = F f (length (a # f_args))\<close>)
          case True
          then have h2: \<open>m3 = ?m'\<close> using h1 by auto
          then have h3: \<open>i < length (a # f_args)\<close>
            by (metis (no_types, lifting) "4.prems"(1) Some update_or_remove_entries_dom fmdom'I h1 length_Cons subset_eq ws_dom_fun2)
          then obtain tr4 where h4: \<open>m2 $$ i = Some tr4\<close>
            by (meson "4.prems"(1) Some fmlookup_dom'_iff ws_dom_fun)
          then have \<open>Some tr3 = remove_aux tr4  ((a # f_args) ! i) t0\<close>
            by (smt (verit, ccfv_SIG) h1 h2 h3 "4.prems"(1) Some atLeast_upt distinct_upt fmdom'_notD list.distinct(1) option.distinct(1) update_or_remove_entries_some ws_fmdom')
          then show False
            using "4.IH" [of i tr4] "4.prems"(1,2,3) Some h1 h3 h4 sound_storage_from_position_subtrie subsubterm_at_path ws_subtree by fastforce
        next
          case False
          then have h2: \<open>m $$ s = m(F f (length (a # f_args)) $$:= ?m') $$ s\<close> by auto
          then obtain ts p2 where \<open>subtrie_at_path tr2 ((s, i) # p2) (Leaf (insert t0 ts))\<close>
            using h0 h1 exists_leaf subtrie_at_path_step by blast
          then have \<open>path_of_term t0 (p @ (s, i) # p2)\<close>
            by (smt (verit, best) "4.prems"(2) h0 h2 sound_storage_from_position_def subtrie_at_path_step subtrie_cons)
          then show False
            using "4.prems"(3) False path_func path_of_subterm by fastforce
        qed
      qed
      ultimately show ?thesis by auto
    qed
  qed
qed

lemma term_removed_from_trie_set: 
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path t0 p t\<close>
    shows \<open>t0 \<notin> to_set (remove_term tr t t0)\<close>
  using assms
  by (metis exists_leaf option.case_eq_if option.collapse remove_deletes_element remove_term.simps no_subtrie_in_empty_trie)

lemma to_set_remove_none: 
  assumes \<open>well_structured tr\<close>
      and \<open>remove_aux tr t t0 = None\<close> 
    shows \<open>to_set tr \<subseteq> {t0}\<close>
  by (metis assms exists_leaf option.simps(4) all_not_in_conv no_subtrie_in_empty_trie remove_term.simps remove_keeps_elements Diff_single_insert)

lemma to_set_remove:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage tr\<close>
    shows \<open>to_set (remove_term tr t t) = to_set tr - {t}\<close>
  using assms remove_keeps_elements term_removed_from_trie_set sound_storage_alt_def subterm_at_path_empty remove_term_subset by blast

lemma remove_preserves_sound:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path t0 p t\<close>
    shows \<open>sound_storage_from_position (remove_term tr t t0) p\<close>
  using assms
proof (induction tr t t0 arbitrary: p rule: remove_aux.induct)
  case (1 s t t0)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x t0)
  then show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    then show ?thesis using 2 by force
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      using "2.prems"(1) ws_dom_var by blast
    then show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then have \<open>fmdrop 0 m2 = {$$}\<close>
        by (metis "2.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single ws_dom_var)
      then have \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode (fmdrop Star m)\<close>
        by (simp add: Let_def h0 Some True split: if_splits)
      then have \<open>\<And>p t ts. subtrie_at_path (remove_term (SymbolNode m) (Var x) t0) p (Leaf (insert t ts)) \<Longrightarrow> subtrie_at_path (SymbolNode m) p (Leaf (insert t ts))\<close>
        by (smt (verit, del_insts) subtrie_at_path.simps subtrie_at_path_fmdrop_subset trie.disc(1,2))
      then show ?thesis
        using sound_storage_from_position_def "2.prems"(2) by blast
    next
      case False
      have \<open>\<And>t. t \<in> ts \<Longrightarrow> path_of_term t (p @ [(Star, 0)])\<close>
        by (metis "2.prems"(2) Some h0 insert_Diff sound_storage_from_position_def subtrie_at_path_empty subtrie_at_path_step)
      then have \<open>sound_storage_from_position (SymbolNode {Star $$:= m2(0 $$:= Leaf (ts - {t0}))}) p\<close>
        by (smt (verit, ccfv_threshold) "2.prems"(1) Diff_iff Diff_iff Diff_insert_absorb Some fmdom'_fmupd fmupd_lookup fmupd_lookup insertCI insert_Diff_single option.sel option.sel
            singletonD sound_storage_from_position_def subtrie_at_path.simps subtrie_string_2 subtrie_string_3 to_set.simps(1) trie.distinct(1) trie.sel(3) ws_dom_var)
      then show ?thesis
        by (auto simp add: 2 Let_def Some h0 False intro: elim_sound_fp) 
    qed
  qed
next
  case (3 m f t0)
  then show ?case
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    then show ?thesis using 3 
      by force 
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      by (meson "3.prems"(1) ws_dom_const)
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then have \<open>fmdrop 0 m2 = {$$}\<close>
        by (metis "3.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single ws_dom_const)
      then have \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode (fmdrop (F f 0) m)\<close>
        by (simp add: Let_def Some h0 True split: if_splits)
      then show ?thesis
        by (smt (verit, ccfv_threshold) "3.prems"(1,2) fmlookup_drop option.discI sound_storage_from_position_def subtrie_at_path.simps subtrie_at_path_step trie.distinct(1) trie.sel(3)) 
    next
      case False
      have \<open>sound_storage_from_position (SymbolNode ({F f 0 $$:= m2(0 $$:= Leaf (ts - {t0}))})) p\<close>
        unfolding sound_storage_from_position_def
      proof (intro allI impI)
        fix t p2 s
        assume h1: \<open>subtrie_at_path (SymbolNode {F f 0 $$:= m2(0 $$:= Leaf (ts - {t0}))}) p2 (Leaf (insert t s))\<close>
        then have h2: \<open>p2 = [(F f 0, 0)]\<close> 
          by (smt (verit, del_insts) "3.prems"(1) Some fmdom'I fmupd_lookup option.sel singletonD subtrie_at_path.simps subtrie_string_2 trie.distinct(1) trie.sel(3) ws_dom_const)
        then have \<open>ts - {t0} = insert t s\<close> using h1
          by (metis fmupd_lookup option.sel subtrie_at_nil_iff_eq subtrie_cons trie.inject(1))
        then show \<open>path_of_term t (p @ p2)\<close>
          by (smt (verit, ccfv_threshold) "3.prems"(2) Diff_empty Diff_insert0 Some h2 h0 insert_Diff insert_commute sound_storage_from_position_def
              subtrie_at_path.simps)
      qed
      then show ?thesis 
        using 3 by (auto simp add: Some h0 False intro: elim_sound_fp)
    qed 
  qed
next
  case (4 m f a f_args t0)
  then show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    then show ?thesis using 4 by force 
  next
    case (Some m2)
    then have h0: \<open>fmdom' m2 = {0..<length (a # f_args)}\<close>
      by (metis Some ws_fmdom' set_upt "4.prems"(1) atLeast_upt list.simps(3))
    let ?m' = \<open>update_or_remove_entries m2 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
    show ?thesis
    proof (cases \<open>?m'= {$$}\<close>)
      case t1: True
      then show ?thesis
      proof (cases \<open>fmdrop (F f (length (a # f_args))) m = {$$}\<close>)
        case True
        then show ?thesis
          using 4 Some t1
          by (simp add: sound_storage_from_position_def no_subtrie_in_empty_trie)
      next
        case False
        then have \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (fmdrop (F f (length (a # f_args))) m)\<close>
          using Some t1 by simp
        then show ?thesis
          by (smt (verit, del_insts) "4.prems"(2) sound_storage_from_position_def subtrie_at_path.simps subtrie_at_path_fmdrop_subset trie.distinct(1))
      qed    
    next
      case False
      have h1: \<open>\<And>i. i < length (a # f_args) \<Longrightarrow> sound_storage_from_position (remove_term (m2 $$! i) ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
      proof-
        fix i 
        assume h2: \<open>i < length (a # f_args)\<close>
        then have indom: \<open>i \<in> fmdom' m2\<close>
          by (metis "4.prems"(1) Some ws_dom_fun)
        then  have wel: \<open>well_structured (m2 $$! i)\<close>
          by (metis "4.prems"(1) Some fmdom'_notI length_greater_0_conv list.distinct(1) option.collapse ws_subtree)
        then have so: \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length (a # f_args)), i)])\<close>
          by (metis "4.prems"(2) Some fmdom'_notI indom length_Cons option.collapse sound_storage_from_position_subtrie)
        then have \<open>subterm_at_path t0 (p @ [(F f (length (a # f_args)), i)]) ((a # f_args) ! i)\<close>
          using "4.prems"(3) subsubterm_at_path h2 by fastforce 
        then show \<open>sound_storage_from_position (remove_term (m2 $$! i) ((a # f_args) ! i) t0) (p @ [(F f (length (a # f_args)), i)])\<close>
          using "4.IH" so h2 wel by auto
      qed
      have \<open>sound_storage_from_position (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p\<close> 
        unfolding sound_storage_from_position_def
      proof (intro allI impI)
        fix t1 p1 ts
        assume h3: \<open>subtrie_at_path (SymbolNode {F f (length (a # f_args)) $$:= ?m'}) p1 (Leaf (insert t1 ts))\<close>
        then obtain j ps where h2: \<open>p1 = (F f (length (a # f_args)), j) # ps\<close>
          using subtrie_at_path.cases subtrie_string_2
          by (smt (verit, best) fmap_distinct(1) trie.sel(2,3))
        have \<open>?m' \<noteq> {$$}\<close> using False by auto
        then have h4: \<open>j < length (a # f_args)\<close>
          by (metis (no_types, lifting) h2 h3 subtrie_string_3 update_or_remove_entries_dom "4.prems"(1) Some length_Cons subsetD ws_dom_fun2)
        then obtain tr2 where h5: \<open>?m' $$ j = Some tr2\<close>
          by (metis (no_types, lifting) h2 h3 fmlookup_dom'_iff subtrie_string_3)
        then have \<open>Some tr2 = remove_aux (m2 $$! j) ((a # f_args) ! j) t0\<close>
          by (metis (no_types, lifting) h0 h4 ext update_or_remove_entries_nth h0)
        then have \<open>tr2 = remove_term (m2 $$! j) ((a # f_args) ! j) t0\<close>
          by (metis option.simps(5) remove_term.simps) 
        then have \<open>sound_storage_from_position tr2 (p @ [(F f (length (a # f_args)), j)])\<close> using h1 h4 by auto
        then show \<open>path_of_term t1 (p @ p1)\<close> using h3 h2 h5 subtrie_cons [of \<open>{F f (length (a # f_args)) $$:= ?m'}\<close> \<open>F f (length (a # f_args))\<close> j ps]
            sound_storage_from_position_def [of tr2 \<open>p @ [(F f (length (a # f_args)), j)]\<close>] by auto
      qed
      then show ?thesis using 4 Some False by (auto intro: elim_sound_fp)
    qed 
  qed 
qed

lemma remove_preserves_complete:
  assumes \<open>well_structured tr\<close>
      and \<open>complete_storage_from_position tr p\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path t0 p t\<close>
    shows \<open>complete_storage_from_position (remove_term tr t t0) p\<close>
  unfolding complete_storage_from_position_def
proof (intro allI impI)
  fix u p2
  assume \<open>u \<in> to_set (remove_term tr t t0)\<close>
  then have \<open>u \<noteq> t0 \<and> u \<in> to_set tr\<close>
    using assms(1,3,4) remove_term_subset term_removed_from_trie_set by blast
  then show \<open>path_of_term u (p @ p2) \<Longrightarrow> \<exists>s. subtrie_at_path (remove_term tr t t0) p2 (Leaf (insert u s))\<close>
    using assms
  proof (induction tr t t0 arbitrary: p p2 rule: remove_aux.induct)
    case (1 ts t t0)
    then show ?case using well_structured.simps by auto
  next
    case (2 m x t0)
    obtain ts where h0: \<open>subtrie_at_path (SymbolNode m) p2 (Leaf (insert u ts))\<close>
      using "2.prems"(1,2,4) unfolding complete_storage_from_position_def by blast
    obtain s i ps where h1: \<open>p2 = (s, i) # ps\<close>
      by (smt (verit, ccfv_SIG) "2.prems"(1,2,4,6) sub_path_not_path append.right_neutral complete_storage_from_position_def subtrie_at_path.cases)
    show ?case
    proof (cases \<open>m $$ Star\<close>)
      case None
      then have \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode m\<close> by simp
      then show ?thesis using h0 by auto
    next
      case (Some m2)
      then obtain ts2 where h2: \<open>m2 $$ 0 = Some (Leaf ts2)\<close>
        using "2.prems"(3) ws_dom_var by blast
      show ?thesis
      proof (cases \<open>ts2 = {t0}\<close>)
        case True
        then have \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode (fmdrop Star m)\<close>
          by (simp add: Some h2; smt (verit, ccfv_SIG) "2.prems"(3) Some fmdrop_set_fmdom fmdrop_set_single option.simps(4,5) ws_dom_var)
        moreover have \<open>s \<noteq> Star\<close>
          by (metis "2.prems"(1,2) Some True end_path_var h0 h1 h2 singletonD subtrie_entry_to_set to_set.simps(1))
        ultimately show ?thesis
          by (smt (verit, best) fmlookup_drop h0 h1 subtrie_at_path_step_simp)
      next
        case False
        then have h3: \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode (m(Star $$:= m2(0 $$:= Leaf (ts2 - {t0}))))\<close>
          by (simp add: Some h2)
        show ?thesis
        proof (cases s)
          case Star
          then have h4: \<open>i = 0 \<and> ps = []\<close> using "2.prems"(1) h1 end_path_var by fast
          then have \<open>m2 $$ 0 = Some (Leaf (insert u ts))\<close>
            using Some Star elim_sub h0 h1 h2 subtrie_at_nil_iff_eq by blast
          then have \<open>ts2 = insert u ts\<close> using h2 by auto
          then have \<open>subtrie_at_path (remove_term (SymbolNode m) (Var x) t0) [(s, i)] (Leaf (insert u ts - {t0}))\<close>
            using h3 subtrie_at_path_step_simp [of \<open>m(Star $$:= m2(0 $$:= Leaf (ts2 - {t0})))\<close> s i \<open>[]\<close> \<open>insert u ts - {t0}\<close>]
            by (metis Star fmupd_lookup h4 subtrie_at_path_empty)
          then show ?thesis
            by (metis "2.prems"(2) Diff_cancel Diff_iff h1 h4 insert_Diff_if insert_iff)
        next
          case (F f n)
          then obtain m3 tr2 where \<open>m $$ s = Some m3 \<and> m3 $$ i = Some tr2 \<and> subtrie_at_path tr2 ps (Leaf (insert u ts))\<close>
            using h0 h1 subtrie_at_path_step_simp by blast
          then have \<open>subtrie_at_path (remove_term (SymbolNode m) (Var x) t0) p2 (Leaf (insert u ts))\<close>
            using h1 h3 F subtrie_at_path_step_simp [of _ s i ps \<open>insert u ts\<close>] by simp
          then show ?thesis by blast
        qed
      qed
    qed
  next
    case (3 m f t0)
    obtain ts where h0: \<open>subtrie_at_path (SymbolNode m) p2 (Leaf (insert u ts))\<close>
      using "3.prems"(1,2,4) unfolding complete_storage_from_position_def by blast
    obtain s i ps where h1: \<open>p2 = (s, i) # ps\<close>
      by (smt (verit, ccfv_SIG) "3.prems"(1,2,4,6) sub_path_not_path append.right_neutral complete_storage_from_position_def subtrie_at_path.cases)
    show ?case
    proof (cases \<open>m $$ F f 0\<close>)
      case None
      then have \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode m\<close> by simp
      then show ?thesis using h0 by auto
    next
      case (Some m2)
      then obtain ts2 where h2: \<open>m2 $$ 0 = Some (Leaf ts2)\<close>
        using "3.prems"(3) ws_dom_const by metis
      show ?thesis
      proof (cases \<open>ts2 = {t0}\<close>)
        case True
        then have \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode (fmdrop (F f 0) m)\<close>
          by (simp add: Some h2; smt (verit, best) "3.prems"(3) Some fmdrop_set_fmdom fmdrop_set_single option.simps(4,5) ws_dom_const)
        moreover have \<open>s \<noteq> F f 0\<close>
          by (metis "3.prems"(1,2) Some True end_path_const h0 h1 h2 option.sel singleton_insert_inj_eq' subtrie_at_nil_iff_eq subtrie_cons to_set.simps(1))
        ultimately show ?thesis
          by (metis (mono_tags, lifting) fmlookup_drop h0 h1 subtrie_at_path_step_simp)
      next
        case False
        then have h3: \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode (m(F f 0 $$:= m2(0 $$:= Leaf (ts2 - {t0}))))\<close>
          by (simp add: Some h2)
        show ?thesis
        proof (cases \<open>s = F f 0\<close>)
          case True
          then have h4: \<open>i = 0 \<and> ps = []\<close> using "3.prems"(1) h1 end_path_const by fast
          then have \<open>m2 $$ 0 = Some (Leaf (insert u ts))\<close>
            by (metis h0 h1 Some True elim_sub subtrie_at_nil_iff_eq \<open>\<And>thesis. (\<And>ts2. m2 $$ 0 = Some (Leaf ts2) \<Longrightarrow> thesis) \<Longrightarrow> thesis\<close>)
          then have \<open>ts2 = insert u ts\<close> using h2 by auto
          then have \<open>subtrie_at_path (remove_term (SymbolNode m) (Fun f []) t0) [(s, i)] (Leaf (insert u ts - {t0}))\<close>
            using h3 subtrie_at_path_step_simp [of \<open>m(F f 0 $$:= m2(0 $$:= Leaf (ts2 - {t0})))\<close> s i \<open>[]\<close> \<open>insert u ts - {t0}\<close>]
            by (metis True fmupd_lookup h4 subtrie_at_path_empty)
          then show ?thesis
            by (metis "3.prems"(2) Diff_cancel Diff_iff h1 h4 insert_Diff_if insert_iff)
        next
          case False
          then obtain m3 tr2 where \<open>m $$ s = Some m3 \<and> m3 $$ i = Some tr2 \<and> subtrie_at_path tr2 ps (Leaf (insert u ts))\<close>
            using h0 h1 subtrie_at_path_step_simp by blast
          then have \<open>subtrie_at_path (remove_term (SymbolNode m) (Fun f []) t0) p2 (Leaf (insert u ts))\<close>
            using h1 h3 False subtrie_at_path_step_simp [of _ s i ps \<open>insert u ts\<close>] by simp
          then show ?thesis by blast
        qed
      qed
    qed
  next
    case (4 m f a f_args t0)
    obtain ts where h0: \<open>subtrie_at_path (SymbolNode m) p2 (Leaf (insert u ts))\<close>
      using "4.prems"(1,2,4) unfolding complete_storage_from_position_def by blast
    obtain s i ps where h1: \<open>p2 = (s, i) # ps\<close>
      by (smt (verit, ccfv_SIG) "4.prems"(1,2,4,6) sub_path_not_path append.right_neutral complete_storage_from_position_def subtrie_at_path.cases)
    show ?case
    proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
      case None
      then have \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode m\<close> by simp
      then show ?thesis using h0 by auto
    next
      case (Some m2)
      let ?m'= \<open>update_or_remove_entries m2 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
      show ?thesis
      proof (cases \<open>?m' = {$$}\<close>)
        case True
        then have \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (fmdrop (F f (length (a # f_args))) m)\<close>
          by (simp, smt (verit, best) Some length_Cons option.simps(4,5))
        moreover have \<open>s \<noteq> F f (length (a # f_args))\<close>
        proof
          assume h2: \<open>s = F f (length (a # f_args))\<close>
          then obtain tr2 where h3: \<open>m2 $$ i = Some tr2\<close> and \<open>subtrie_at_path tr2 ps (Leaf (insert u ts))\<close>
            by (metis Some h0 h1 option.inject subtrie_at_path_step_simp)
          then have \<open>remove_aux tr2 ((a # f_args) ! i) t0 \<noteq> None\<close>
            by (metis (no_types, lifting) "4.prems"(2,3) Some h2 empty_iff h0 h1 insert_iff length_greater_0_conv list.distinct(1) subsetD subtrie_entry_to_set
                to_set_remove_none ws_subtree)
          moreover have \<open>i < length (a # f_args)\<close>
            using "4.prems"(3) Some h3 ws_dom_fun2 by force
          ultimately show False
            using True Some h3 Update_Map_Entries.update_or_remove_entries_some [of \<open>[0..<length (a # f_args)]\<close> i m2 tr2]
            by (smt (verit, ccfv_threshold) atLeastLessThan_iff distinct_upt fmempty_lookup set_upt zero_le)
        qed
        ultimately show ?thesis
          by (metis (mono_tags, lifting) fmlookup_drop h0 h1 subtrie_at_path_step_simp)
      next
        case False
        then have h2: \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))\<close>
          using Some by auto
        show ?thesis
        proof (cases \<open>s = F f (length (a # f_args))\<close>)
          case True
          then obtain tr2 where h3: \<open>m2 $$ i = Some tr2\<close> and \<open>subtrie_at_path tr2 ps (Leaf (insert u ts))\<close>
            by (metis Some h0 h1 option.inject subtrie_at_path_step_simp)
          moreover have \<open>u \<in> to_set tr2\<close>
            using calculation(2) subtrie_to_set by blast
          moreover have \<open>well_structured tr2\<close>
            using "4.prems"(3) Some h3 ws_subtree by fastforce
          moreover have h4: \<open>i < length (a # f_args)\<close>
            using "4.prems"(3) Some h3 ws_dom_fun2 by force
          moreover have \<open>complete_storage_from_position tr2 (p @ [(s, i)])\<close>
            using h3 "4.prems"(4) Some True complete_storage_from_position_subtrie by blast
          moreover have \<open>sound_storage_from_position tr2 (p @ [(s, i)])\<close>
            using "4.prems"(5) Some True calculation(1) sound_storage_from_position_subtrie by blast
          moreover have \<open>subterm_at_path t0 (p @ [(s, i)]) ((a # f_args) ! i)\<close>
            using "4.prems"(6) calculation(5) True subsubterm_at_path by fast
          moreover have \<open>path_of_term u ((p @ [(s, i)]) @ ps)\<close>
            using "4.prems"(1) h1 by auto
          ultimately obtain ts2 where \<open>subtrie_at_path (remove_term tr2 ((a # f_args) ! i) t0) ps (Leaf (insert u ts2))\<close> 
            using "4.IH" [of i \<open>p @ [(s, i)]\<close> ps tr2] "4.prems"(2) by auto
          moreover have \<open>?m' $$ i = Some (remove_term tr2 ((a # f_args) ! i) t0)\<close>
            using h3 Update_Map_Entries.update_or_remove_entries_some [of \<open>[0..<length (a # f_args)]\<close> i m2 tr2 \<open>(\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>]
            by (simp, metis (no_types, lifting) calculation h4 length_Cons no_subtrie_in_empty_trie option.case_eq_if option.collapse remove_term.simps)
          ultimately have \<open>subtrie_at_path (remove_term (SymbolNode m) (Fun f (a # f_args)) t0) ((s, i) # ps) (Leaf (insert u ts2))\<close>
            using h2 h3 True subtrie_at_path_step_simp [of _ s i ps \<open>insert u ts2\<close>] by auto
          then show ?thesis using h1 by auto
        next
          case False
          then have \<open>subtrie_at_path (remove_term (SymbolNode m) (Fun f (a # f_args)) t0) ((s, i) # ps) (Leaf (insert u ts))\<close>
            by (smt (verit, ccfv_SIG) fmupd_lookup h0 h1 h2 list.inject prod.inject subtrie_at_path.simps trie.distinct(1) trie.inject(2))
          then show ?thesis using h1 by auto
        qed
      qed
    qed
  qed
qed


lemma remove_some_not_empty: 
  assumes \<open>well_structured tr\<close>
      and \<open>remove_aux tr t t0 = Some r\<close>
    shows \<open>r \<noteq> empty_trie\<close>
  using assms
  by (induction tr t t0 arbitrary: r rule: remove_aux.induct) (auto simp add: well_structured.simps Let_def split: if_splits)

lemma remove_preserves_minimal: 
  assumes \<open>well_structured tr\<close>
      and \<open>minimal_storage tr\<close> 
    shows \<open>minimal_storage (remove_term tr t t0)\<close>
  using assms 
proof (induct tr t t0 rule: remove_aux.induct)
  case (1 s t t0)
  then show ?case
    using well_structured.simps by blast 
next
  case (2 m x t0)
  show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    then show ?thesis
      using "2.prems"(2) by auto 
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      using "2.prems"(1) ws_dom_var by blast
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then have \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode (fmdrop Star m)\<close>
        by (simp add: Some h0; smt (verit, ccfv_SIG) "2.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single option.simps(4,5) ws_dom_var)
      then show ?thesis
        by (metis minimal_storage_drop "2.prems"(2))
    next
      case False
      then have h3: \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode (m(Star $$:= m2(0 $$:= Leaf (ts - {t0}))))\<close>
        by (simp add: Some h0)
      have h4: \<open>\<forall>m2\<in>fmran' m. \<forall>tr\<in>fmran' m2. minimal_storage tr \<and> tr \<noteq> empty_trie\<close> using "2.prems"(2) Some
        by (metis minimal_storage.simps trie.distinct(1) trie.sel(3))
      then have \<open>ts \<noteq> {}\<close>
        by (metis Some h0 fmran'I to_set.simps(1) trie.distinct(1) minimal_storage.simps)
      then have h5: \<open>minimal_storage (Leaf (ts - {t0}))\<close>
        by (metis False minimal_storage_leaf insert_Diff1 insert_Diff Diff_insert_absorb insertCI)
      have \<open>\<forall>m2\<in>fmran' (m(Star $$:= m2(0 $$:= Leaf (ts - {t0})))). \<forall>tr\<in>fmran' m2. minimal_storage tr \<and> tr \<noteq> empty_trie\<close>
        by (smt (verit) Some fmlookup_ran'_iff fmupd_lookup option.sel trie.distinct h4 h5)
      then show ?thesis
        by (metis h3 minimal_storage_node)
    qed
  qed
next
  case (3 m f t0)
  show ?case
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    then show ?thesis
      using "3.prems"(2) by auto 
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts)\<close>
      using "3.prems"(1) ws_dom_const by meson
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then have \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode (fmdrop (F f 0) m)\<close>
        by (simp add: Some h0; smt (verit, ccfv_SIG) "3.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single option.simps(4,5) ws_dom_const)
      then show ?thesis
        by (metis minimal_storage_drop "3.prems"(2))
    next
      case False
      then have h3: \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode (m(F f 0 $$:= m2(0 $$:= Leaf (ts - {t0}))))\<close>
        by (simp add: Some h0)
      have h4: \<open>\<forall>m2\<in>fmran' m. \<forall>tr\<in>fmran' m2. minimal_storage tr \<and> tr \<noteq> empty_trie\<close> using "3.prems"(2) Some
        by (metis minimal_storage.simps trie.distinct(1) trie.sel(3))
      then have \<open>ts \<noteq> {}\<close>
        by (metis Some h0 fmran'I to_set.simps(1) trie.distinct(1) minimal_storage.simps)
      then have h5: \<open>minimal_storage (Leaf (ts - {t0}))\<close>
        by (metis False minimal_storage_leaf insert_Diff1 insert_Diff Diff_insert_absorb insertCI)
      have \<open>\<forall>m2\<in>fmran' (m(F f 0 $$:= m2(0 $$:= Leaf (ts - {t0})))). \<forall>tr\<in>fmran' m2. minimal_storage tr \<and> tr \<noteq> empty_trie\<close>
        by (smt (verit) Some fmlookup_ran'_iff fmupd_lookup option.sel trie.distinct h4 h5)
      then show ?thesis
        by (metis h3 minimal_storage_node)
    qed
  qed
next
  case (4 m f a f_args t0)
  show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    then show ?thesis
      using "4.prems"(2) by auto
  next
    case (Some m2)
    let ?m' = \<open>update_or_remove_entries m2 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
    show ?thesis
    proof (cases \<open>?m' = {$$}\<close>)
      case True
      then have \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (fmdrop (F f (length (a # f_args))) m)\<close>
        by (simp, smt (verit, best) Some length_Cons option.simps(4,5))
      then show ?thesis
        by (simp add: "4.prems"(2))
    next
      case False
      then have h0: \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))\<close>
        using Some by auto
      have h1: \<open>\<forall>m2\<in>fmran' m. \<forall>tr\<in>fmran' m2. minimal_storage tr \<and> tr \<noteq> empty_trie\<close> using "4.prems"(2) Some
        by (metis minimal_storage.simps trie.distinct(1) trie.sel(3))
      have \<open>\<forall>m3\<in>fmran' (m(F f (length (a # f_args)) $$:= ?m')). \<forall>tr3\<in>fmran' m3. minimal_storage tr3 \<and> tr3 \<noteq> empty_trie\<close>
        unfolding Ball_def
      proof (intro allI impI)
        fix m3 tr3
        assume \<open>m3 \<in> fmran' (m(F f (length (a # f_args)) $$:= ?m'))\<close> and h2: \<open>tr3 \<in> fmran' m3\<close>
        then obtain s where h3: \<open>m(F f (length (a # f_args)) $$:= ?m') $$ s = Some m3\<close> by fast
        show \<open>minimal_storage tr3 \<and> tr3 \<noteq> empty_trie\<close>
        proof (cases \<open>s = F f (length (a # f_args))\<close>)
          case True
          then have \<open>m3 = ?m'\<close>
            using h3 by auto
          then obtain i where h10: \<open>?m' $$ i = Some tr3\<close>
            using h2 by blast
          then have h4: \<open>i < length (a # f_args)\<close>
            by (metis (no_types, lifting) "4.prems"(1) update_or_remove_entries_dom [of m2] Some fmdom'I length_Cons subsetD ws_dom_fun2)
          then obtain tr2 where h11: \<open>m2 $$ i = Some tr2\<close>
            by (meson "4.prems"(1) Some fmlookup_dom'_iff ws_dom_fun)
          then have h5: \<open>well_structured tr2 \<and> minimal_storage tr2\<close>
            by (metis "4.prems"(1) Some fmran'I h1 length_greater_0_conv list.distinct(1) ws_subtree)
          then have h6: \<open>minimal_storage (remove_term tr2 ((a # f_args) ! i) t0)\<close>
            using "4.hyps" [of i tr2] h4 by auto
          have \<open>remove_aux tr2 ((a # f_args) ! i) t0 = Some tr3\<close>
            using h4 h10 h11 update_or_remove_entries_some [of \<open>[0..<length (a # f_args)]\<close> i m2 tr2 \<open>(\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>]
            by auto
          then show ?thesis
            by (metis option.simps(5) h6 h5 remove_term.simps remove_some_not_empty)
        next
          case False
          then show ?thesis using h1 h2 h3 fmran'I by force
        qed
      qed
      then show ?thesis using minimal_storage_node h0 by auto
    qed
  qed
qed

lemma remove_preserves_structure:
  assumes \<open>well_structured tr\<close>
      and \<open>complete_storage_from_position tr p\<close>
      and \<open>minimal_storage tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path t0 p t\<close>
    shows \<open>well_structured (remove_term tr t t0)\<close>
  using assms
proof (induction tr t t0 arbitrary: p rule: remove_aux.induct)
  case (1 s t t0)
  then show ?case using well_structured.simps by blast
next
  case (2 m x t0)
  show ?case
  proof (cases \<open>m $$ Star\<close>)
    case None
    then show ?thesis
      using "2.prems"(1) by force
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts) \<and> fmdom' m2 = {0}\<close>
      using "2.prems"(1) ws_dom_var by blast
    have h1: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow> well_structured_map_entry s (m $$! s)\<close>
      using "2.prems"(1) by (simp add: well_structured.simps)
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then have \<open>remove_term (SymbolNode m) (Var x) t0 = SymbolNode (fmdrop Star m)\<close>
        by (simp add: Some h0; smt (verit, ccfv_SIG) "2.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single option.simps(4,5) ws_dom_var)
      then show ?thesis
        by (simp add: "2.prems"(1))
    next
      case False
      have \<open>well_structured_map_entry Star (m2(0 $$:= Leaf (ts - {t0})))\<close> using wsme_var h0
        by (metis Diff_insert_absorb fmdom'_fmupd fmupd_lookup insert_Diff_single mk_disjoint_insert)
      then have \<open>well_structured (SymbolNode (m(Star $$:= m2(0 $$:= Leaf (ts - {t0})))))\<close>
        by (simp add: h1 well_structured.simps)
      then show ?thesis by (simp add: False Some h0)
    qed
  qed
next
  case (3 m f t0)
  show ?case
  proof (cases \<open>m $$ F f 0\<close>)
    case None
    then show ?thesis
      using "3.prems"(1) by force
  next
    case (Some m2)
    then obtain ts where h0: \<open>m2 $$ 0 = Some (Leaf ts) \<and> fmdom' m2 = {0}\<close>
      using "3.prems"(1) ws_dom_const by metis
    have h1: \<open>\<forall>s. s \<in> fmdom' m \<longrightarrow> well_structured_map_entry s (m $$! s)\<close>
      using "3.prems"(1) by (simp add: well_structured.simps)
    show ?thesis
    proof (cases \<open>ts = {t0}\<close>)
      case True
      then have \<open>remove_term (SymbolNode m) (Fun f []) t0 = SymbolNode (fmdrop (F f 0) m)\<close>
        by (simp add: Some h0; smt (verit, ccfv_SIG) "3.prems"(1) Some fmdrop_set_fmdom fmdrop_set_single option.simps(4,5) ws_dom_const)
      then show ?thesis
        by (simp add: "3.prems"(1))
    next
      case False
      have \<open>well_structured_map_entry (F f 0) (m2(0 $$:= Leaf (ts - {t0})))\<close> using wsme_const h0
        by (metis Diff_insert_absorb fmdom'_fmupd fmupd_lookup insert_Diff_single mk_disjoint_insert)
      then have \<open>well_structured (SymbolNode (m(F f 0 $$:= m2(0 $$:= Leaf (ts - {t0})))))\<close>
        by (simp add: h1 well_structured.simps)
      then show ?thesis
        by (simp add: False Some h0)
    qed
  qed
next
  case (4 m f a f_args t0)
  then show ?case
  proof (cases \<open>m $$ F f (length (a # f_args))\<close>)
    case None
    then show ?thesis 
      using "4.prems"(1) None by force
  next
    case (Some m2)
    let ?m' = \<open>update_or_remove_entries m2 [0..<length (a # f_args)] (\<lambda>i tr. if i < length (a # f_args) then remove_aux tr ((a # f_args) ! i) t0 else undefined)\<close>
    have h0: \<open>fmdom' m2 = {0..<length (a # f_args)}\<close>
      by (metis set_upt ws_fmdom' Some atLeast_upt "4.prems"(1) list.simps(3))
    then obtain tr2 where h1: \<open>m2 $$ 0 = Some tr2\<close>
      by (metis "4.prems"(1) Some fmlookup_dom'_iff length_greater_0_conv list.distinct(1) ws_dom_fun)
    show ?thesis
    proof (cases \<open>to_set tr2 \<subseteq> {t0}\<close>)
      case True
      have \<open>\<And>i. ?m' $$ i = None\<close>
      proof -
        fix i
        show \<open>?m' $$ i = None\<close>
        proof (cases \<open>i < length (a # f_args)\<close>)
          case t0: True
          then obtain tr3 where h2: \<open>m2 $$ i = Some tr3\<close>
            by (meson "4.prems"(1) Some fmlookup_dom'_iff ws_dom_fun)
          then have h3: \<open>to_set tr3 \<subseteq> {t0}\<close>
            using True Some h1 sibling_nodes_to_set [of m p f \<open>length (a # f_args)\<close> m2 0 tr2 i tr3] 4 by blast
          have h4: \<open>well_structured tr3\<close>
            using "4.prems"(1) Some h2 ws_subtree by fastforce
          have h5: \<open>complete_storage_from_position tr3 (p @ [(F f (length (a # f_args)), i)])\<close>
            using "4.prems"(2) Some complete_storage_from_position_subtrie h2 by blast
          have h6: \<open>minimal_storage tr3\<close>
            by (metis fmran'I "4.prems"(3) trie.sel(3) h2 minimal_storage.simps Some trie.distinct(1))
          have h7: \<open>sound_storage_from_position tr3 (p @ [(F f (length (a # f_args)), i)])\<close>
            using "4.prems"(4) Some h2 sound_storage_from_position_subtrie by blast
          have h8: \<open>subterm_at_path t0 (p @ [(F f (length (a # f_args)), i)]) ((a # f_args) ! i)\<close>
            by (meson "4.prems"(5) subsubterm_at_path t0)
          have \<open>remove_aux tr3 ((a # f_args) ! i) t0 = None\<close>
          proof (rule ccontr)
            assume \<open>remove_aux tr3 ((a # f_args) ! i) t0 \<noteq> None\<close>
            then obtain tr4 where h5: \<open>remove_aux tr3 ((a # f_args) ! i) t0 = Some tr4\<close> by auto
            then have h9: \<open>remove_term tr3 ((a # f_args) ! i) t0 = tr4\<close> by auto
            then have \<open>to_set tr4 \<subseteq> {t0}\<close>
              using h3 h4 remove_term_subset [of tr3 _ \<open>((a # f_args) ! i)\<close> t0] by auto
            then have \<open>to_set tr4 = {}\<close>
              using remove_deletes_element [of tr3 \<open>p @ [(F f (length (a # f_args)), i)]\<close> t0 \<open>((a # f_args) ! i)\<close> tr4] h4 h5 h7 h8 by blast
            moreover have \<open>minimal_storage tr4\<close>
              using remove_preserves_minimal [of tr3 \<open>((a # f_args) ! i)\<close> t0] h4 h6 h9 by auto
            moreover have \<open>well_structured tr4\<close>
              using "4.IH" [of i tr3 \<open>p @ [(F f (length (a # f_args)), i)]\<close>] "4.prems"(2) Some complete_storage_from_position_subtrie h2 h4 h6 h7 h8 h9 t0 by blast
            ultimately show False
              using h5 h4 remove_some_not_empty only_empty_trie_is_empty by blast
          qed
          then show ?thesis
            using update_or_remove_entries_some [of \<open>[0..<length (a # f_args)]\<close> i m2] t0 h2 by auto
        next
          case False
          then show ?thesis using update_or_remove_entries_dom h0 by force
        qed
      qed
      then have \<open>?m' = {$$}\<close>
        using exists_in_non_fmempty by fastforce
      then have \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (fmdrop (F f (length (a # f_args))) m)\<close>
        by (simp, smt (verit, best) Some length_Cons option.simps(4,5))
      then show ?thesis
        by (simp add: "4.prems"(1))
    next
      case False
      then obtain t1 where h3: \<open>t1 \<noteq> t0 \<and> t1 \<in> to_set tr2\<close> by auto
      then have h4: \<open>\<And>i. i < length (a # f_args) \<Longrightarrow> (\<exists>tr3. ?m' $$ i = Some tr3 \<and> well_structured tr3)\<close>
      proof
        fix i
        assume h5: \<open>i < length (a # f_args)\<close>
        then obtain tr2 where h6: \<open>m2 $$ i = Some tr2\<close>
          by (meson "4.prems"(1) Some fmlookup_dom'_iff ws_dom_fun)
        then have h7: \<open>t1 \<in> to_set tr2\<close>
          by (metis "4.prems"(1,2,4) Some h1 h3 sibling_nodes_to_set)
        have h8: \<open>well_structured tr2\<close>
          using h6 "4.prems"(1) Some ws_subtree by fastforce
        have h9: \<open>complete_storage_from_position tr2 (p @ [(F f (length (a # f_args)), i)])\<close> using h6 "4.prems"(2) Some complete_storage_from_position_subtrie by blast
        have h10: \<open>minimal_storage tr2\<close>
          by (metis h6 Some "4.prems"(3) trie.sel(3) trie.distinct(1) fmran'I minimal_storage.simps)
        have h11: \<open>sound_storage_from_position tr2 (p @ [(F f (length (a # f_args)), i)])\<close>
          using "4.prems"(4) Some h6 sound_storage_from_position_subtrie by blast
        have h12: \<open>subterm_at_path t0 (p @ [(F f (length (a # f_args)), i)]) ((a # f_args) ! i)\<close>
          by (metis subsubterm_at_path h5 "4.prems"(5))
        obtain tr3 where h13: \<open>remove_aux tr2 ((a # f_args) ! i) t0 = Some tr3\<close>
          by (metis "4.prems"(1) Some h3 h6 h7 insert_absorb insert_iff insert_not_empty length_Cons option.collapse subset_singleton_iff to_set_remove_none ws_subtree
              zero_less_Suc)
        then have \<open>remove_term tr2 ((a # f_args) ! i) t0 = tr3\<close> by auto
        then have \<open>well_structured tr3\<close>
          by (meson "4.prems"(5) "4.IH" [of i tr2 \<open>p @ [(F f (length (a # f_args)), i)]\<close>] h5 h6 h7 h8 h9 h10 h11 h12)
        then show \<open>(\<exists>tr3. ?m' $$ i = Some tr3 \<and> well_structured tr3)\<close>
          by (metis (no_types, lifting) ext h0 h5 h6 h13 option.sel update_or_remove_entries_nth)
      qed
      have h5: \<open>fmdom' ?m' = {..<length (a # f_args)}\<close>
      proof
        show \<open>fmdom' ?m' \<subseteq> {..<length (a # f_args)}\<close>
          by (metis (no_types, lifting) atLeast0LessThan h0 update_or_remove_entries_dom)
      next
        show \<open>{..<length (a # f_args)} \<subseteq> fmdom' ?m'\<close>
          using h4 fmdom'_notD by fastforce
      qed
      then have h6: \<open>?m' \<noteq> {$$}\<close> by force
      have \<open>\<forall>tr3. tr3 \<in> fmran' ?m' \<longrightarrow> well_structured tr3\<close>
      proof (intro allI impI)
        fix tr3
        assume \<open>tr3 \<in> fmran' ?m'\<close>
        then obtain i where h7: \<open>?m' $$ i = Some tr3\<close> by auto
        then have \<open>i < length (a # f_args)\<close> using h5 by force
        then show \<open>well_structured tr3\<close> using h4 h7 by force
      qed
      then have \<open>well_structured_map_entry (F f (length (a # f_args))) ?m'\<close>
        using wsme_func [of \<open>length (a # f_args)\<close>] h5 by auto
      moreover have \<open>remove_term (SymbolNode m) (Fun f (a # f_args)) t0 = SymbolNode (m(F f (length (a # f_args)) $$:= ?m'))\<close>
        using Some h6 by simp
      ultimately show ?thesis
        by (metis (lifting) "4.prems"(1) fmdom'_notD fmdom'_notI fmupd_lookup option.sel trie.inject(2) well_structured.simps)
    qed
  qed
qed

subsection \<open>Retrieval operations\<close>

fun var_terms :: \<open>(('f symbol , (nat, ('f, 'v) trie) fmap) fmap) \<Rightarrow> ('f, 'v) term set\<close> where 
  \<open>var_terms m = (case m $$ Star of
                    None \<Rightarrow> {}
                  | Some m2 \<Rightarrow> to_set (m2 $$! 0))\<close>

fun retrieve_generalizations :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> where
  \<open>retrieve_generalizations (Leaf ts) t = undefined\<close>
| \<open>retrieve_generalizations (SymbolNode m) (Var x) = var_terms m\<close>
| \<open>retrieve_generalizations (SymbolNode m) (Fun f f_args) =
     var_terms m \<union> (case m $$ (F f (length f_args)) of
                      None \<Rightarrow> {}
                    | Some m2 \<Rightarrow> if f_args = []
                                 then to_set (m2 $$! 0)
                                 else \<Inter> i \<in> fmdom' m2. retrieve_generalizations (m2 $$! i) (f_args ! i))\<close>

fun retrieve_unifications :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> where
  \<open>retrieve_unifications (Leaf ts) t = undefined\<close>
| \<open>retrieve_unifications (SymbolNode m) (Var x) = to_set (SymbolNode m)\<close>
| \<open>retrieve_unifications (SymbolNode m) (Fun f f_args) =
     var_terms m \<union> (case m $$ (F f (length f_args)) of
                      None \<Rightarrow> {}
                    | Some m2 \<Rightarrow> if f_args = []
                                 then to_set (m2 $$! 0)
                                 else \<Inter> i \<in> fmdom' m2. retrieve_unifications (m2 $$! i) (f_args ! i))\<close>

fun retrieve_instances :: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> where
  \<open>retrieve_instances (Leaf ts) t = undefined\<close>
| \<open>retrieve_instances (SymbolNode m) (Var x) = to_set (SymbolNode m)\<close>
| \<open>retrieve_instances (SymbolNode m) (Fun f f_args) =
     (case m $$ (F f (length f_args)) of
        None \<Rightarrow> {}
      | Some m2 \<Rightarrow> if f_args = []
                   then to_set (m2 $$! 0)
                   else \<Inter> i \<in> fmdom' m2. retrieve_instances (m2 $$! i) (f_args ! i))\<close>

fun retrieve_variants:: \<open>('f, 'v) trie \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> where
  \<open>retrieve_variants (Leaf ts) t = undefined\<close>
| \<open>retrieve_variants (SymbolNode m) (Var x) = var_terms m\<close>
| \<open>retrieve_variants (SymbolNode m) (Fun f f_args) =
     (case m $$ (F f (length f_args)) of
        None \<Rightarrow> {}
      | Some m2 \<Rightarrow> if f_args = []
                   then to_set (m2 $$! 0)
                   else \<Inter> i \<in> fmdom' m2. retrieve_variants (m2 $$! i) (f_args ! i))\<close>

lemma var_terms_in_set: 
  assumes \<open>well_structured (SymbolNode m)\<close>
    shows \<open>var_terms m \<subseteq> to_set (SymbolNode m)\<close>
proof (cases \<open>m $$ Star\<close>)
  case None
  then show ?thesis by force
next
  case (Some m2)
  then have \<open>well_structured_map_entry Star m2\<close>
    by (metis assms fmdom'I option.sel trie.inject(2) well_structured.simps)
  then have dom: \<open>fmdom' m2 = { 0 }\<close>
    by (simp add: well_structured_map_entry.simps)
  have \<open>m2 \<in> fmran' m\<close>
    by (meson Some fmran'I)
  then have \<open>to_set (m2 $$! 0) \<subseteq> \<Union> (to_set ` \<Union> (fmran' ` (fmran' m)))\<close>
    by (metis Sup_upper UN_I dom fmdom'_notI fmran'I image_eqI insertI1 option.collapse)
  then show ?thesis
    using Some by auto
qed

lemma simp_storage :
  assumes \<open>complete_storage_from_position tr p\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>t \<in> to_set tr\<close>
    shows \<open>path_of_term t (p @ p') \<longleftrightarrow>  (\<exists>ts. subtrie_at_path tr p' (Leaf (insert t ts)))\<close>
  using assms complete_storage_from_position_def sound_storage_from_position_def 
  by metis  

lemma sound_storage_subterm_symbol_fun : 
  assumes \<open>well_structured (SymbolNode m1)\<close>
      and \<open>sound_storage_from_position (SymbolNode m1) p\<close>
      and \<open>subterm_at_path t p t'\<close> 
      and \<open>t \<in> to_set (m2 $$! 0)\<close> 
      and \<open>m1 $$ F f (length f_args) = Some m2\<close>
    shows \<open>root_symbol t' = F f (length f_args)\<close>
  by (smt (verit) Pair_inject assms exists_leaf fmdom'_notI length_greater_0_conv list.inject list.size(3) option.collapse option.sel path_of_subterm
      path_of_term.simps sound_storage_from_position_def subtrie_at_path_step symbol.distinct(1) root_symbol.simps(2) ws_dom_const ws_dom_fun)

lemma sound_storage_subterm_symbol_var: 
  assumes \<open>well_structured (SymbolNode m1)\<close>
      and \<open>sound_storage_from_position (SymbolNode m1) p\<close>
      and \<open>subterm_at_path t p t'\<close>
      and \<open>t \<in> to_set (m2 $$! 0)\<close>
      and \<open>m1 $$ Star = Some m2\<close>
    shows \<open>root_symbol t' = Star\<close>
  by (smt (verit, ccfv_threshold) Pair_inject assms exists_leaf fmdom'I fmdom'_notI list.simps(1) list.size(3) option.collapse path_of_subterm
      path_of_term.simps sound_storage_from_position_def subtrie_at_path_step root_symbol.simps(1,2) ws_dom_var)

lemma retrieve_generalizations_in_set:
  assumes \<open>well_structured tr\<close>
      and \<open>t \<in> retrieve_generalizations tr t'\<close>
    shows \<open>t \<in> to_set tr\<close>
  using assms 
proof (induction arbitrary: t rule: retrieve_generalizations.induct)
  case (1 ts t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case
    using var_terms_in_set by fastforce
next
  case (3 m f f_args)
  then consider (a) \<open>t \<in> var_terms m\<close>
              | (b) \<open>t \<in> (case m $$ F f (length f_args) of
                            None \<Rightarrow> {}
                          | Some m2 \<Rightarrow> if f_args = []
                                       then to_set (m2 $$! 0)
                                       else \<Inter>i\<in>fmdom' m2. retrieve_generalizations (m2 $$! i) (f_args ! i))\<close> by force
  then show ?case
  proof cases
    case a
    then show ?thesis
      using var_terms_in_set "3.prems"(1) by blast
  next
    case b
    then show ?thesis
    proof (cases f_args)
      case Nil
      then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                       and h1: \<open>t \<in> to_set (m2 $$! 0)\<close>
        by (smt (verit, best) b emptyE option.exhaust_sel option.split_sel)
      then show ?thesis
        by (metis "3.prems"(1) list.size(3) local.Nil option.sel entry_to_set ws_dom_const)
    next
      case (Cons _ _)
      then obtain m2 i where \<open>m $$ F f (length f_args) = Some m2\<close>
                         and \<open>i \<in> fmdom' m2\<close>
                         and \<open>t \<in> retrieve_generalizations (m2 $$! i) (f_args ! i)\<close>
        by (smt (verit, ccfv_SIG) "3.prems"(1) b empty_iff length_greater_0_conv list.distinct(1) mem_simps(10) option.case_eq_if option.collapse ws_dom_fun)
      then show ?thesis
        by (metis (no_types, lifting) "3.IH" "3.prems"(1) fmlookup_dom'_iff fmran'I length_0_conv length_Cons list.simps(3) local.Cons
            local.Cons option.sel symbol.inject symbol.simps(3) entry_to_set trie.inject(2) well_structured.simps well_structured_map_entry.cases)
    qed
  qed
qed

lemma retrieve_generalizations_sound:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path e p e'\<close>
      and \<open>e \<in> retrieve_generalizations tr t'\<close>
    shows \<open>linear_instance t' e'\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_generalizations.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then obtain m2 where \<open>m $$ Star = Some m2 \<and> e \<in> to_set (m2 $$! 0)\<close>
    by (metis (no_types, lifting) empty_iff option.exhaust_sel option.split_sel_asm retrieve_generalizations.simps(2) var_terms.simps)
  then obtain y where \<open>e' = Var y\<close>
    by (metis "2.prems"(1,2,3) sound_storage_subterm_symbol_var symbol.distinct(1) root_symbol.elims)
  then show ?case
    by (simp add: li_var)
next
  case (3 m f f_args)
  then consider (a) \<open>e \<in> var_terms m\<close>
              | (b) \<open>e \<in> (case m $$ F f (length f_args) of
                            None \<Rightarrow> {}
                          | Some m2 \<Rightarrow> if f_args = []
                                       then to_set (m2 $$! 0)
                                       else \<Inter>i\<in>fmdom' m2. retrieve_generalizations (m2 $$! i) (f_args ! i))\<close> by force
  then show ?case
  proof cases
    case a
    then obtain m2 where \<open>m $$ Star = Some m2 \<and> e \<in> to_set (m2 $$! 0)\<close>
      by (metis (no_types, lifting) empty_iff option.case_eq_if option.exhaust_sel var_terms.simps)
    then obtain x where \<open>e' = Var x\<close>
      by (metis "3.prems"(1,2,3) sound_storage_subterm_symbol_var symbol.distinct(1) root_symbol.elims)
    then show ?thesis
      by (simp add: li_var)
  next
    case b
    then show ?thesis
    proof (cases f_args)
      case Nil
      then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                       and h1: \<open>e \<in> to_set (m2 $$! 0)\<close>
        by (smt (verit, del_insts) b empty_iff option.case_eq_if option.collapse)
      then have \<open>e' = Fun f []\<close>
        by (smt (verit, best) "3.prems"(1,2,3) length_0_conv local.Nil sound_storage_subterm_symbol_fun symbol.distinct(1) symbol.inject root_symbol.elims
            root_symbol.simps(2))
      then show ?thesis
        by (simp add: li_func local.Nil)
    next
      case (Cons _ _)
      then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                       and h1: \<open>\<forall>i \<in> fmdom' m2. e \<in> retrieve_generalizations (m2 $$! i) (f_args ! i)\<close>
        by (smt (verit, ccfv_threshold) b empty_iff list.distinct(1) mem_simps(10) option.case_eq_if option.collapse)
      then have \<open>e \<in> to_set (m2 $$! 0)\<close>
        by (metis (no_types, lifting) "3.prems"(1) fmlookup_dom'_iff fmran'I length_0_conv length_greater_0_conv list.distinct(1) local.Cons option.sel
            retrieve_generalizations_in_set symbol.distinct(1) symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.cases ws_dom_fun)
      then obtain f_args' where h2: \<open>e' = Fun f f_args'\<close>
                            and h3: \<open>length f_args' = length f_args\<close>
        using sound_storage_subterm_symbol_fun [of m p e e' m2 f f_args]
        by (metis "3.prems"(1,2,3) h0 symbol.distinct(1) symbol.inject root_symbol.elims)
      have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> linear_instance (f_args ! i) (f_args' ! i)\<close>
      proof -
        fix i
        assume h4: \<open>i \<in> fmdom' m2\<close>
        moreover have \<open>e \<in> retrieve_generalizations (m2 $$! i) (f_args ! i)\<close> using h1 h4 by auto
        moreover have \<open>well_structured (m2 $$! i)\<close>
          by (metis "3.prems"(1) h4 fmlookup_dom'_iff fmran'I h0 length_0_conv list.distinct(1) local.Cons option.sel symbol.distinct(1) symbol.inject
              trie.inject(2) well_structured.simps well_structured_map_entry.cases)
        moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
          by (metis "3.prems"(2) fmlookup_dom'_iff h0 h4 option.sel sound_storage_from_position_subtrie)
        moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (f_args' ! i)\<close>
          by (metis "3.prems"(1,3) h0 h2 h3 h4 lessThan_iff list.distinct(1) local.Cons subsubterm_at_path ws_fmdom')
        ultimately show \<open>linear_instance (f_args ! i) (f_args' ! i)\<close>
          using "3.IH" h0 local.Cons by blast
      qed
      then show ?thesis using li_func h0 h2 h3
        by (metis "3.prems"(1) ws_dom_fun)
    qed
  qed
qed

lemma retrieve_generalizations_complete:
  assumes \<open>linear_instance t e'\<close>
      and \<open>well_structured tr\<close>
      and \<open>complete_storage_from_position tr p\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>e \<in> to_set tr\<close>
      and \<open>subterm_at_path e p e'\<close>
    shows \<open>e \<in> retrieve_generalizations tr t\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_generalizations.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then obtain y where \<open>e' = Var y\<close>
    using linear_instance.cases by blast
  then obtain m2 ts where \<open>m $$ Star = Some m2\<close>
                      and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                      and \<open>e \<in> ts\<close>
    by (smt (verit, ccfv_threshold) "2.prems"(3,5,6) complete_storage_from_position_def insertI1 list.distinct(1) path_var subterm_at_path_path_of_term
        subtrie_at_path.cases subtrie_cons)
  then show ?case by simp
next
  case (3 m f f_args)
  then show ?case
  proof (cases e')
    case (Var x)
    then obtain m2 ts where \<open>m $$ Star = Some m2\<close>
                        and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                        and \<open>e \<in> ts\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4,5,6) exists_leaf insertI1 list.distinct(1) path_of_subterm path_var sound_storage_from_position_def
          subtrie_at_path.cases subtrie_cons)
    then show ?thesis by simp
  next
    case (Fun g g_args)
    then have h0: \<open>g = f \<and> length g_args = length f_args \<and> (\<forall>i<length f_args. linear_instance (f_args ! i) (g_args ! i))\<close>
      using "3.prems"(1) linear_instance.cases by fastforce
    show ?thesis
    proof (cases f_args)
      case Nil
      then obtain m2 ts where \<open>m $$ F f (length f_args) = Some m2\<close>
                          and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                          and \<open>e \<in> ts\<close>
        by (smt (verit, ccfv_threshold) "3.prems"(2,4,5,6) Fun exists_leaf h0 insertI1 length_0_conv no_subtrie_in_empty_trie option.sel path_const path_of_subterm
            sound_storage_from_position_def subtrie_at_path.cases subtrie_cons trie.sel(2,3) ws_dom_const)
      then show ?thesis
        by (simp add: local.Nil)
    next
      case (Cons _ _)
      then obtain m2 where h1: \<open>m $$ F f (length f_args) = Some m2\<close>
        by (smt (verit, ccfv_threshold) "3.prems"(4,5,6) Fun Term.term.simps(4) exists_leaf h0 list.simps(1) list.size(3) no_subtrie_in_empty_trie path_of_subterm
            path_of_term.simps prod.sel(1) sound_storage_from_position_def subtrie_at_path.cases root_symbol.simps(2) trie.sel(2,3))
      have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> e \<in> retrieve_generalizations (m2 $$! i) (f_args ! i)\<close>
      proof -
        fix i
        assume h3: \<open>i \<in> fmdom' m2\<close>
        moreover have \<open>linear_instance (f_args ! i) (g_args ! i)\<close>
          by (metis "3.prems"(2) h0 h1 h3 key_map_entry_simp length_0_conv list.distinct(1) local.Cons)
        moreover have \<open>well_structured (m2 $$! i)\<close>
          by (metis "3.prems"(2) fmlookup_dom'_iff fmran'I h1 h3 length_greater_0_conv less_not_refl list.distinct(1) local.Cons option.sel symbol.distinct(1)
              symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.cases)
        moreover have \<open>complete_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
          by (meson "3.prems"(3) complete_storage_from_position_subtrie fmdom'_notI h1 h3 option.exhaust_sel)
        moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
          by (meson "3.prems"(4) fmdom'_notI h1 h3 option.exhaust_sel sound_storage_from_position_subtrie)
        moreover have \<open>e \<in> to_set (m2 $$! i)\<close>
        proof - 
          obtain p2 where \<open>path_of_term (Fun f g_args) ((F f (length g_args), i) # p2)\<close>
            by (metis "3.prems"(2) exists_path h0 h1 h3 key_map_entry length_0_conv list.distinct(1) local.Cons path_of_term_func)
          then have \<open>path_of_term e (p @ ((F f (length f_args), i) # p2))\<close>
            using "3.prems"(6) Fun h0 subterm_at_path_path_of_term by auto
          then show ?thesis
            by (meson "3.prems"(3-5) fmdom'_notI h1 h3 option.exhaust_sel simp_storage subtrie_entry_to_set)
        qed
        moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (g_args ! i)\<close>
          by (metis "3.prems"(2,6) Fun h0 h1 h3 lessThan_iff list.distinct(1) local.Cons subsubterm_at_path ws_fmdom')
        ultimately show \<open>e \<in> retrieve_generalizations (m2 $$! i) (f_args ! i)\<close>
          using "3.IH" h1 local.Cons by blast
      qed
      then show ?thesis
        using h1 local.Cons by auto
    qed
  qed
qed

lemma retrieve_instances_in_set:
  assumes ws : \<open>well_structured tr\<close>
      and ret: \<open>e \<in> retrieve_instances tr t\<close>
    shows \<open>e \<in> to_set tr\<close>
  using assms 
proof (induction arbitrary: e rule: retrieve_instances.induct)
  case (1 ts t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case
    using var_terms_in_set by fastforce
next
  case (3 m f f_args)
  then show ?case
  proof (cases f_args)
    case Nil
    then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                     and h1: \<open>e \<in> to_set (m2 $$! 0)\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(2) empty_iff option.collapse option.split_sel_asm retrieve_instances.simps(3))
    then show ?thesis
      by (metis "3.prems"(1) list.size(3) local.Nil option.sel entry_to_set ws_dom_const)
  next
    case (Cons _ _)
    then obtain m2 i where \<open>m $$ F f (length f_args) = Some m2\<close>
                       and \<open>i \<in> fmdom' m2\<close>
                       and \<open>e \<in> retrieve_instances (m2 $$! i) (f_args ! i)\<close>
      by (smt (verit, best) "3.prems"(1,2) empty_iff length_greater_0_conv list.distinct(1) mem_simps(10) option.case_eq_if option.collapse
          retrieve_instances.simps(3) ws_dom_fun)
    then show ?thesis
      by (metis (no_types, lifting) "3.IH" "3.prems"(1) fmlookup_dom'_iff fmran'I length_0_conv length_Cons list.simps(3) local.Cons
          local.Cons option.sel symbol.inject symbol.simps(3) entry_to_set trie.inject(2) well_structured.simps well_structured_map_entry.cases)
  qed
qed

lemma retrieve_instances_sound:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path e p e'\<close>
      and \<open>e \<in> retrieve_instances tr t\<close>
    shows \<open>linear_instance e' t\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_instances.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case
    by (simp add: li_var)
next
  case (3 m f f_args)
  then show ?case
  proof (cases f_args)
    case Nil
    then obtain m2 where \<open>m $$ F f (length f_args) = Some m2\<close>
                     and \<open>e \<in> to_set (m2 $$! 0)\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4) empty_iff option.collapse option.split_sel_asm retrieve_instances.simps(3))
    then have \<open>e' = Fun f []\<close>
      by (smt (verit, best) "3.prems"(1,2,3) length_0_conv local.Nil sound_storage_subterm_symbol_fun symbol.distinct(1) symbol.inject root_symbol.elims
          root_symbol.simps(2))
    then show ?thesis
      by (simp add: li_func local.Nil)
  next
    case (Cons _ _)
    then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                     and h1: \<open>\<forall>i \<in> fmdom' m2. e \<in> retrieve_instances (m2 $$! i) (f_args ! i)\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4) emptyE list.distinct(1) mem_simps(10) not_Some_eq option.simps(5) option.split_sel_asm
          retrieve_instances.simps(3))
    then have \<open>e \<in> to_set (m2 $$! 0)\<close>
      by (metis (no_types, lifting) "3.prems"(1) fmlookup_dom'_iff fmran'I length_greater_0_conv list.distinct(1) list.size(3) local.Cons option.sel
          retrieve_instances_in_set symbol.distinct(1) symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.cases ws_dom_fun)
    then obtain f_args' where h2: \<open>e' = Fun f f_args'\<close>
                          and h3: \<open>length f_args' = length f_args\<close>
      using sound_storage_subterm_symbol_fun [of m p e e' m2 f f_args]
      by (metis "3.prems"(1,2,3) h0 symbol.distinct(1) symbol.inject root_symbol.elims)
    have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> linear_instance (f_args' ! i) (f_args ! i)\<close>
    proof -
      fix i
      assume h4: \<open>i \<in> fmdom' m2\<close>
      moreover have \<open>e \<in> retrieve_instances (m2 $$! i) (f_args ! i)\<close> using h1 h4 by auto
      moreover have \<open>well_structured (m2 $$! i)\<close>
        by (metis "3.prems"(1) h4 fmlookup_dom'_iff fmran'I h0 length_0_conv list.distinct(1) local.Cons option.sel symbol.distinct(1) symbol.inject
            trie.inject(2) well_structured.simps well_structured_map_entry.cases)
      moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
        by (metis "3.prems"(2) fmlookup_dom'_iff h0 h4 option.sel sound_storage_from_position_subtrie)
      moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (f_args' ! i)\<close>
        by (metis "3.prems"(1,3) h0 h2 h3 h4 lessThan_iff list.distinct(1) local.Cons subsubterm_at_path ws_fmdom')
      ultimately show \<open>linear_instance (f_args' ! i) (f_args ! i)\<close>
        using "3.IH" h0 local.Cons by blast
    qed
    then show ?thesis using li_func h0 h2 h3
      by (metis "3.prems"(1) ws_dom_fun)
  qed
qed

lemma retrieve_instances_complete: 
  assumes \<open>linear_instance  e' t\<close>
      and \<open>well_structured tr\<close>
      and \<open>complete_storage_from_position tr p\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>e \<in> to_set tr\<close> 
      and \<open>subterm_at_path e p e'\<close>
    shows \<open>e \<in> retrieve_instances tr t\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_instances.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case by auto
next
  case (3 m f f_args)
  then obtain f_args' where h0: \<open>e' = Fun f f_args'\<close>
                        and h1: \<open>length f_args = length f_args'\<close>
                        and h2: \<open>\<forall>i<length f_args. linear_instance (f_args' ! i) (f_args ! i)\<close>
    by (metis linear_instance.cases term.distinct(1) term.inject(2))
  show ?case
  proof (cases f_args)
    case Nil
    then obtain m2 ts where \<open>m $$ F f (length f_args) = Some m2\<close>
                        and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                        and \<open>e \<in> ts\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(1,4,5,6) exists_leaf length_0_conv linear_instance.simps list.distinct(1) path_const path_of_subterm
          sound_storage_from_position_def subtrie_at_path.cases subtrie_cons subtrie_to_set term.distinct(1) term.inject(2) to_set.simps(1))
    then show ?thesis
      by (simp add: local.Nil)
  next
    case (Cons _ _)
    obtain m2 where h3: \<open>m $$ F f (length f_args) = Some m2\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4,5,6) Term.term.simps(4) exists_leaf h0 h1 length_greater_0_conv list.distinct(1) local.Cons path_of_subterm
          path_of_term.simps sound_storage_from_position_def subtrie_cons term.inject(2))
    have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> e \<in> retrieve_instances (m2 $$! i) (f_args ! i)\<close>
    proof -
      fix i
      assume h4: \<open>i \<in> fmdom' m2\<close>
      moreover have \<open>linear_instance (f_args' ! i) (f_args ! i)\<close>
        by (metis "3.prems"(2) h2 h3 h4 key_map_entry_simp length_0_conv list.distinct(1) local.Cons)
      moreover have \<open>well_structured (m2 $$! i)\<close>
        by (metis "3.prems"(2) fmlookup_dom'_iff fmran'I h3 h4 length_0_conv list.distinct(1) local.Cons option.sel symbol.distinct(1) symbol.inject trie.inject(2)
            well_structured.simps well_structured_map_entry.cases)
      moreover have \<open>complete_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
        by (metis "3.prems"(3) complete_storage_from_position_subtrie fmdom'_notI h3 h4 option.collapse)
      moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
        by (metis "3.prems"(4) fmdom'_notI h3 h4 option.collapse sound_storage_from_position_subtrie)
      moreover have \<open>e \<in> to_set (m2 $$! i)\<close>
      proof - 
        obtain p2 where \<open>path_of_term (Fun f f_args') ((F f (length f_args), i) # p2)\<close>
          by (metis "3.prems"(2) append_Nil append_eq_append_conv exists_path h1 h3 h4 lessThan_iff list.distinct(1) local.Cons path_of_term_func ws_fmdom')
        then have \<open>path_of_term e (p @ ((F f (length f_args), i) # p2))\<close>
          using "3.prems"(6) h0 subterm_at_path_path_of_term by auto
        then show ?thesis
          by (meson "3.prems"(3,4,5) fmdom'_notI h3 h4 option.exhaust_sel simp_storage subtrie_entry_to_set)
      qed
      moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (f_args' ! i)\<close>
        by (metis "3.prems"(2,6) h0 h1 h3 h4 key_map_entry_simp length_0_conv list.distinct(1) local.Cons subsubterm_at_path)
      ultimately show \<open>e \<in> retrieve_instances (m2 $$! i) (f_args ! i)\<close>
        using "3.IH" h3 local.Cons by blast
    qed
    then show ?thesis
      using h3 local.Cons by force
  qed
qed

lemma retrieve_unifications_in_set:
  assumes \<open>well_structured tr\<close>
      and \<open>e \<in> retrieve_unifications tr t\<close>
    shows \<open>e \<in> to_set tr\<close>
  using assms
proof (induction arbitrary: e rule: retrieve_unifications.induct)
  case (1 ts t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case by auto
next
  case (3 m f f_args)
  then consider (a) \<open>e \<in> var_terms m\<close>
              | (b) \<open>e \<in> (case m $$ F f (length f_args) of
                            None \<Rightarrow> {}
                          | Some m2 \<Rightarrow> if f_args = []
                                       then to_set (m2 $$! 0)
                                       else \<Inter>i\<in>fmdom' m2. retrieve_unifications (m2 $$! i) (f_args ! i))\<close> by force
  then show ?case
  proof cases
    case a
    then show ?thesis
      using var_terms_in_set "3.prems"(1) by blast
  next
    case b
    then show ?thesis
    proof (cases f_args)
      case Nil
      then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                       and h1: \<open>e \<in> to_set (m2 $$! 0)\<close>
        by (smt (verit, best) b emptyE option.exhaust_sel option.split_sel)
      then show ?thesis
        by (metis "3.prems"(1) list.size(3) local.Nil option.sel entry_to_set ws_dom_const)
    next
      case (Cons _ _)
      then obtain m2 i where \<open>m $$ F f (length f_args) = Some m2\<close>
                         and \<open>i \<in> fmdom' m2\<close>
                         and \<open>e \<in> retrieve_unifications (m2 $$! i) (f_args ! i)\<close>
        by (smt (verit, ccfv_SIG) "3.prems"(1) b empty_iff length_greater_0_conv list.distinct(1) mem_simps(10) option.case_eq_if option.collapse ws_dom_fun)
      then show ?thesis
        by (metis (no_types, lifting) "3.IH" "3.prems"(1) fmlookup_dom'_iff fmran'I length_0_conv length_Cons list.simps(3) local.Cons
            local.Cons option.sel symbol.inject symbol.simps(3) entry_to_set trie.inject(2) well_structured.simps well_structured_map_entry.cases)
    qed
  qed
qed

lemma retrieve_unifications_sound:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path e p e'\<close>
      and \<open>e \<in> retrieve_unifications tr t\<close>
    shows \<open>linear_unification t e'\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_unifications.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case
    by (simp add: lu_varl)
next
  case (3 m f f_args)
  then consider (a) \<open>e \<in> var_terms m\<close>
              | (b) \<open>e \<in> (case m $$ F f (length f_args) of
                            None \<Rightarrow> {}
                          | Some m2 \<Rightarrow> if f_args = []
                                       then to_set (m2 $$! 0)
                                       else \<Inter>i\<in>fmdom' m2. retrieve_unifications (m2 $$! i) (f_args ! i))\<close> by force
  then show ?case
  proof cases
    case a
    then obtain m2 where \<open>m $$ Star = Some m2 \<and> e \<in> to_set (m2 $$! 0)\<close>
      by (metis (no_types, lifting) empty_iff option.case_eq_if option.exhaust_sel var_terms.simps)
    then obtain x where \<open>e' = Var x\<close>
      by (metis "3.prems"(1,2,3) sound_storage_subterm_symbol_var symbol.distinct(1) root_symbol.elims)
    then show ?thesis
      by (simp add: lu_varr)
  next
    case b
    then show ?thesis
    proof (cases f_args)
      case Nil
      then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                       and h1: \<open>e \<in> to_set (m2 $$! 0)\<close>
        by (smt (verit, del_insts) b empty_iff option.case_eq_if option.collapse)
      then have \<open>e' = Fun f []\<close>
        by (smt (verit, best) "3.prems"(1,2,3) length_0_conv local.Nil sound_storage_subterm_symbol_fun symbol.distinct(1) symbol.inject root_symbol.elims
            root_symbol.simps(2))
      then show ?thesis
        by (simp add: lu_func local.Nil)
    next
      case (Cons _ _)
      then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                       and h1: \<open>\<forall>i \<in> fmdom' m2. e \<in> retrieve_unifications (m2 $$! i) (f_args ! i)\<close>
        by (smt (verit, ccfv_threshold) b empty_iff list.distinct(1) mem_simps(10) option.case_eq_if option.collapse)
      then have \<open>e \<in> to_set (m2 $$! 0)\<close>
        by (metis (no_types, lifting) "3.prems"(1) fmlookup_dom'_iff fmran'I length_0_conv length_greater_0_conv list.distinct(1) local.Cons option.sel
            retrieve_unifications_in_set symbol.distinct(1) symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.cases ws_dom_fun)
      then obtain f_args' where h2: \<open>e' = Fun f f_args'\<close>
                            and h3: \<open>length f_args' = length f_args\<close>
        using sound_storage_subterm_symbol_fun [of m p e e' m2 f f_args]
        by (metis "3.prems"(1,2,3) h0 symbol.distinct(1) symbol.inject root_symbol.elims)
      have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> linear_unification (f_args ! i) (f_args' ! i)\<close>
      proof -
        fix i
        assume h4: \<open>i \<in> fmdom' m2\<close>
        moreover have \<open>e \<in> retrieve_unifications (m2 $$! i) (f_args ! i)\<close> using h1 h4 by auto
        moreover have \<open>well_structured (m2 $$! i)\<close>
          by (metis "3.prems"(1) h4 fmlookup_dom'_iff fmran'I h0 length_0_conv list.distinct(1) local.Cons option.sel symbol.distinct(1) symbol.inject
              trie.inject(2) well_structured.simps well_structured_map_entry.cases)
        moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
          by (metis "3.prems"(2) fmlookup_dom'_iff h0 h4 option.sel sound_storage_from_position_subtrie)
        moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (f_args' ! i)\<close>
          by (metis "3.prems"(1,3) h0 h2 h3 h4 lessThan_iff list.distinct(1) local.Cons subsubterm_at_path ws_fmdom')
        ultimately show \<open>linear_unification (f_args ! i) (f_args' ! i)\<close>
          using "3.IH" h0 local.Cons by blast
      qed
      then show ?thesis using lu_func h0 h2 h3
        by (metis "3.prems"(1) ws_dom_fun)
    qed
  qed
qed

lemma retrieve_unifications_complete:
  assumes \<open>linear_unification t e'\<close>
      and \<open>well_structured tr\<close>
      and \<open>complete_storage_from_position tr p\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>e \<in> to_set tr\<close>
      and \<open>subterm_at_path e p e'\<close>
    shows \<open>e \<in> retrieve_unifications tr t\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_unifications.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case by auto
next
  case (3 m f f_args)
  then show ?case
  proof (cases e')
    case (Var x)
    then obtain m2 ts where \<open>m $$ Star = Some m2\<close>
                        and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                        and \<open>e \<in> ts\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4,5,6) exists_leaf insertI1 list.distinct(1) path_of_subterm path_var sound_storage_from_position_def
          subtrie_at_path.cases subtrie_cons)
    then show ?thesis by simp
  next
    case (Fun g g_args)
    then have h0: \<open>g = f \<and> length g_args = length f_args \<and> (\<forall>i<length f_args. linear_unification (f_args ! i) (g_args ! i))\<close>
      using "3.prems"(1) linear_unification.cases by fastforce
    show ?thesis
    proof (cases f_args)
      case Nil
      then obtain m2 ts where \<open>m $$ F f (length f_args) = Some m2\<close>
                          and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                          and \<open>e \<in> ts\<close>
        by (smt (verit, ccfv_threshold) "3.prems"(2,4,5,6) Fun exists_leaf h0 insertI1 length_0_conv no_subtrie_in_empty_trie option.sel path_const path_of_subterm
            sound_storage_from_position_def subtrie_at_path.cases subtrie_cons trie.sel(2,3) ws_dom_const)
      then show ?thesis
        by (simp add: local.Nil)
    next
      case (Cons _ _)
      then obtain m2 where h1: \<open>m $$ F f (length f_args) = Some m2\<close>
        by (smt (verit, ccfv_threshold) "3.prems"(4,5,6) Fun Term.term.simps(4) exists_leaf h0 list.simps(1) list.size(3) no_subtrie_in_empty_trie path_of_subterm
            path_of_term.simps prod.sel(1) sound_storage_from_position_def subtrie_at_path.cases root_symbol.simps(2) trie.sel(2,3))
      have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> e \<in> retrieve_unifications (m2 $$! i) (f_args ! i)\<close>
      proof -
        fix i
        assume h3: \<open>i \<in> fmdom' m2\<close>
        moreover have \<open>linear_unification (f_args ! i) (g_args ! i)\<close>
          by (metis "3.prems"(2) h0 h1 h3 key_map_entry_simp length_0_conv list.distinct(1) local.Cons)
        moreover have \<open>well_structured (m2 $$! i)\<close>
          by (metis "3.prems"(2) fmlookup_dom'_iff fmran'I h1 h3 length_greater_0_conv less_not_refl list.distinct(1) local.Cons option.sel symbol.distinct(1)
              symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.cases)
        moreover have \<open>complete_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
          by (meson "3.prems"(3) complete_storage_from_position_subtrie fmdom'_notI h1 h3 option.exhaust_sel)
        moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
          by (meson "3.prems"(4) fmdom'_notI h1 h3 option.exhaust_sel sound_storage_from_position_subtrie)
        moreover have \<open>e \<in> to_set (m2 $$! i)\<close>
        proof - 
          obtain p2 where \<open>path_of_term (Fun f g_args) ((F f (length g_args), i) # p2)\<close>
            by (metis "3.prems"(2) exists_path h0 h1 h3 key_map_entry length_0_conv list.distinct(1) local.Cons path_of_term_func)
          then have \<open>path_of_term e (p @ ((F f (length f_args), i) # p2))\<close>
            using "3.prems"(6) Fun h0 subterm_at_path_path_of_term by auto
          then show ?thesis
            by (meson "3.prems"(3-5) fmdom'_notI h1 h3 option.exhaust_sel simp_storage subtrie_entry_to_set)
        qed
        moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (g_args ! i)\<close>
          by (metis "3.prems"(2,6) Fun h0 h1 h3 lessThan_iff list.distinct(1) local.Cons subsubterm_at_path ws_fmdom')
        ultimately show \<open>e \<in> retrieve_unifications (m2 $$! i) (f_args ! i)\<close>
          using "3.IH" h1 local.Cons by blast
      qed
      then show ?thesis
        using h1 local.Cons by auto
    qed
  qed
qed

lemma retrieve_variants_in_set:
  assumes \<open>well_structured tr\<close>
      and \<open>e \<in> retrieve_variants tr t\<close>
    shows \<open>e \<in> to_set tr\<close>
  using assms
proof (induction arbitrary: e rule: retrieve_unifications.induct)
  case (1 ts t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then show ?case
    using var_terms_in_set by fastforce
next
  case (3 m f f_args)
  then show ?case
  proof (cases f_args)
    case Nil
    then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                     and h1: \<open>e \<in> to_set (m2 $$! 0)\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(2) empty_iff option.collapse option.split_sel_asm retrieve_variants.simps(3))
    then show ?thesis
      by (metis "3.prems"(1) list.size(3) local.Nil option.sel entry_to_set ws_dom_const)
  next
    case (Cons _ _)
    then obtain m2 i where \<open>m $$ F f (length f_args) = Some m2\<close>
                       and \<open>i \<in> fmdom' m2\<close>
                       and \<open>e \<in> retrieve_variants (m2 $$! i) (f_args ! i)\<close>
      by (smt (verit, best) "3.prems"(1,2) empty_iff length_greater_0_conv list.distinct(1) mem_simps(10) option.case_eq_if option.collapse
          retrieve_variants.simps(3) ws_dom_fun)
    then show ?thesis
      by (metis (no_types, lifting) "3.IH" "3.prems"(1) fmlookup_dom'_iff fmran'I length_0_conv length_Cons list.simps(3) local.Cons
          local.Cons option.sel symbol.inject symbol.simps(3) entry_to_set trie.inject(2) well_structured.simps well_structured_map_entry.cases)
  qed
qed

lemma retrieve_variants_sound:
  assumes \<open>well_structured tr\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>subterm_at_path e p e'\<close>
      and \<open>e \<in> retrieve_variants tr t\<close>
    shows \<open>linear_variant  e' t\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_variants.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then obtain m2 where \<open>m $$ Star = Some m2 \<and> e \<in> to_set (m2 $$! 0)\<close>
    by (metis (no_types, lifting) empty_iff option.exhaust_sel option.split_sel_asm retrieve_variants.simps(2) var_terms.simps)
  then obtain y where \<open>e' = Var y\<close>
    by (metis "2.prems"(1,2,3) sound_storage_subterm_symbol_var symbol.distinct(1) root_symbol.elims)
  then show ?case
    by (simp add: lv_var)
next
  case (3 m f f_args)
  then show ?case
  proof (cases f_args)
    case Nil
    then obtain m2 where \<open>m $$ F f (length f_args) = Some m2\<close>
                     and \<open>e \<in> to_set (m2 $$! 0)\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4) empty_iff option.collapse option.split_sel_asm retrieve_variants.simps(3))
    then have \<open>e' = Fun f []\<close>
      by (smt (verit, best) "3.prems"(1,2,3) length_0_conv local.Nil sound_storage_subterm_symbol_fun symbol.distinct(1) symbol.inject root_symbol.elims
          root_symbol.simps(2))
    then show ?thesis
      by (simp add: lv_func local.Nil)
  next
    case (Cons _ _)
    then obtain m2 where h0: \<open>m $$ F f (length f_args) = Some m2\<close>
                     and h1: \<open>\<forall>i \<in> fmdom' m2. e \<in> retrieve_variants (m2 $$! i) (f_args ! i)\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4) emptyE list.distinct(1) mem_simps(10) not_Some_eq option.simps(5) option.split_sel_asm
          retrieve_variants.simps(3))
    then have \<open>e \<in> to_set (m2 $$! 0)\<close>
      by (metis (no_types, lifting) "3.prems"(1) fmlookup_dom'_iff fmran'I length_greater_0_conv list.distinct(1) list.size(3) local.Cons option.sel
          retrieve_variants_in_set symbol.distinct(1) symbol.inject trie.inject(2) well_structured.simps well_structured_map_entry.cases ws_dom_fun)
    then obtain f_args' where h2: \<open>e' = Fun f f_args'\<close>
                          and h3: \<open>length f_args' = length f_args\<close>
      using sound_storage_subterm_symbol_fun [of m p e e' m2 f f_args]
      by (metis "3.prems"(1,2,3) h0 symbol.distinct(1) symbol.inject root_symbol.elims)
    have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> linear_variant (f_args' ! i) (f_args ! i)\<close>
    proof -
      fix i
      assume h4: \<open>i \<in> fmdom' m2\<close>
      moreover have \<open>e \<in> retrieve_variants (m2 $$! i) (f_args ! i)\<close> using h1 h4 by auto
      moreover have \<open>well_structured (m2 $$! i)\<close>
        by (metis "3.prems"(1) h4 fmlookup_dom'_iff fmran'I h0 length_0_conv list.distinct(1) local.Cons option.sel symbol.distinct(1) symbol.inject
            trie.inject(2) well_structured.simps well_structured_map_entry.cases)
      moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
        by (metis "3.prems"(2) fmlookup_dom'_iff h0 h4 option.sel sound_storage_from_position_subtrie)
      moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (f_args' ! i)\<close>
        by (metis "3.prems"(1,3) h0 h2 h3 h4 lessThan_iff list.distinct(1) local.Cons subsubterm_at_path ws_fmdom')
      ultimately show \<open>linear_variant (f_args' ! i) (f_args ! i)\<close>
        using "3.IH" h0 local.Cons by blast
    qed
    then show ?thesis using lv_func h0 h2 h3
      by (metis "3.prems"(1) ws_dom_fun)
  qed
qed

lemma retrieve_variants_complete:
  assumes \<open>linear_variant e' t\<close>
      and \<open>well_structured tr\<close>
      and \<open>complete_storage_from_position tr p\<close>
      and \<open>sound_storage_from_position tr p\<close>
      and \<open>e \<in> to_set tr\<close>
      and \<open>subterm_at_path e p e'\<close>
    shows \<open>e \<in> retrieve_variants tr t\<close>
  using assms
proof (induction arbitrary: e p e' rule: retrieve_instances.induct)
  case (1 s t)
  then show ?case
    using well_structured.simps by blast
next
  case (2 m x)
  then obtain y where \<open>e' = Var y\<close>
    using linear_variant.cases by blast
  then obtain m2 ts where \<open>m $$ Star = Some m2\<close>
                      and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                      and \<open>e \<in> ts\<close>
    by (smt (verit, ccfv_threshold) "2.prems"(3,5,6) complete_storage_from_position_def insertI1 list.distinct(1) path_var subterm_at_path_path_of_term
        subtrie_at_path.cases subtrie_cons)
  then show ?case by simp
next
  case (3 m f f_args)
  then obtain f_args' where h0: \<open>e' = Fun f f_args'\<close>
                        and h1: \<open>length f_args = length f_args'\<close>
                        and h2: \<open>\<forall>i<length f_args. linear_variant (f_args' ! i) (f_args ! i)\<close>
    by (metis linear_variant.cases term.distinct(1) term.inject(2))
  show ?case
  proof (cases f_args)
    case Nil
    then obtain m2 ts where \<open>m $$ F f (length f_args) = Some m2\<close>
                        and \<open>m2 $$ 0 = Some (Leaf ts)\<close>
                        and \<open>e \<in> ts\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(1,4,5,6) exists_leaf length_0_conv linear_variant.simps list.distinct(1) path_const path_of_subterm
          sound_storage_from_position_def subtrie_at_path.cases subtrie_cons subtrie_to_set term.distinct(1) term.inject(2) to_set.simps(1))
    then show ?thesis
      by (simp add: local.Nil)
  next
    case (Cons _ _)
    obtain m2 where h3: \<open>m $$ F f (length f_args) = Some m2\<close>
      by (smt (verit, ccfv_threshold) "3.prems"(4,5,6) Term.term.simps(4) exists_leaf h0 h1 length_greater_0_conv list.distinct(1) local.Cons path_of_subterm
          path_of_term.simps sound_storage_from_position_def subtrie_cons term.inject(2))
    have \<open>\<And>i. i \<in> fmdom' m2 \<Longrightarrow> e \<in> retrieve_variants (m2 $$! i) (f_args ! i)\<close>
    proof -
      fix i
      assume h4: \<open>i \<in> fmdom' m2\<close>
      moreover have \<open>linear_variant (f_args' ! i) (f_args ! i)\<close>
        by (metis h4 h2 key_map_entry_simp local.Cons length_0_conv "3.prems"(2) h3 list.distinct(1))
      moreover have \<open>well_structured (m2 $$! i)\<close>
        by (metis "3.prems"(2) fmlookup_dom'_iff fmran'I h3 h4 length_0_conv list.distinct(1) local.Cons option.sel symbol.distinct(1) symbol.inject trie.inject(2)
            well_structured.simps well_structured_map_entry.cases)
      moreover have \<open>complete_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
        by (metis "3.prems"(3) complete_storage_from_position_subtrie fmdom'_notI h3 h4 option.collapse)
      moreover have \<open>sound_storage_from_position (m2 $$! i) (p @ [(F f (length f_args), i)])\<close>
        by (metis "3.prems"(4) fmdom'_notI h3 h4 option.collapse sound_storage_from_position_subtrie)
      moreover have \<open>e \<in> to_set (m2 $$! i)\<close>
      proof - 
        obtain p2 where \<open>path_of_term (Fun f f_args') ((F f (length f_args), i) # p2)\<close>
          by (metis "3.prems"(2) append_Nil append_eq_append_conv exists_path h1 h3 h4 lessThan_iff list.distinct(1) local.Cons path_of_term_func ws_fmdom')
        then have \<open>path_of_term e (p @ ((F f (length f_args), i) # p2))\<close>
          using "3.prems"(6) h0 subterm_at_path_path_of_term by auto
        then show ?thesis
          by (meson "3.prems"(3,4,5) fmdom'_notI h3 h4 option.exhaust_sel simp_storage subtrie_entry_to_set)
      qed
      moreover have \<open>subterm_at_path e (p @ [(F f (length f_args), i)]) (f_args' ! i)\<close>
        by (metis "3.prems"(2,6) h0 h1 h3 h4 key_map_entry_simp length_Cons local.Cons nat.simps(3) subsubterm_at_path)
      ultimately show \<open>e \<in> retrieve_variants (m2 $$! i) (f_args ! i)\<close>
        using "3.IH" h3 local.Cons by blast
    qed
    then show ?thesis
      using h3 local.Cons by force
  qed
qed

subsection \<open>Index type and main theorems\<close>

typedef ('f, 'v) index =
  \<open>{ t :: ('f, 'v) trie. well_structured t \<and> sound_storage t \<and> complete_storage t \<and> minimal_storage t }\<close>
  by (rule exI [of _ \<open>empty_trie\<close>]) auto

setup_lifting type_definition_index

lift_definition index_to_set :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term set\<close> is to_set .

lift_definition index_insert :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) index\<close> is \<open>\<lambda>tr. \<lambda>t. insert_aux tr t t\<close>
  by (simp add: complete_storage_alt_def insert_preserves_complete insert_preserves_sound insert_preserves_structure insert_preserves_minimal sound_storage_alt_def subterm_at_path.intros(1))

theorem index_insert_spec: \<open>index_to_set (index_insert tr t) = insert t (index_to_set tr)\<close>
  using insert_aux_keeps_elements insert_aux_subset insert_aux_adds_element
  by (metis (mono_tags, lifting) eq_iff Rep_index index_insert.rep_eq index_to_set.rep_eq insertE mem_Collect_eq subsetI)

lift_definition index_remove :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) index\<close> is \<open>\<lambda>tr. \<lambda>t. remove_term tr t t\<close>
  by (metis complete_storage_alt_def remove_preserves_complete remove_preserves_minimal remove_preserves_structure remove_preserves_sound sound_storage_alt_def subterm_at_path.intros(1))

theorem index_remove_spec: \<open>index_to_set (index_remove tr t) = index_to_set tr - {t}\<close>
  by (metis (no_types, lifting) Rep_index index_remove.rep_eq index_to_set.rep_eq mem_Collect_eq to_set_remove)

lift_definition index_retrieve_unifications :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> is retrieve_unifications.

theorem index_retrieve_unifications_spec: \<open>index_retrieve_unifications tr t1 = {t2. t2 \<in> index_to_set tr \<and> linear_unification t1 t2}\<close>
  using retrieve_unifications_in_set retrieve_unifications_sound retrieve_unifications_complete sound_storage_alt_def complete_storage_alt_def subterm_at_path_empty
  by (smt (verit, best) Rep_index index_retrieve_unifications.rep_eq index_to_set.rep_eq mem_Collect_eq set_eqI)

lift_definition index_retrieve_variants :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> is retrieve_variants.

theorem index_retrieve_variant_spec: \<open>index_retrieve_variants tr t1 = {t2. t2 \<in> index_to_set tr \<and> linear_variant t2 t1}\<close>
  using retrieve_variants_in_set retrieve_variants_sound retrieve_variants_complete sound_storage_alt_def complete_storage_alt_def subterm_at_path_empty
  by (smt (verit, best) Rep_index index_retrieve_variants.rep_eq index_to_set.rep_eq mem_Collect_eq set_eqI)

lift_definition index_retrieve_instances :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> is retrieve_instances.

theorem index_retrieve_instances_spec: \<open>index_retrieve_instances tr t1 = {t2. t2 \<in> index_to_set tr \<and> linear_instance t2 t1}\<close>
  using retrieve_instances_in_set retrieve_instances_sound retrieve_instances_complete sound_storage_alt_def complete_storage_alt_def subterm_at_path_empty
  by (smt (verit, best) Rep_index index_retrieve_instances.rep_eq index_to_set.rep_eq mem_Collect_eq set_eqI)

lift_definition index_retrieve_generalizations :: \<open>('f, 'v) index \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term set\<close> is retrieve_generalizations.

theorem index_retrieve_generalizations_spec: \<open>index_retrieve_generalizations tr t1 = {t2. t2 \<in> index_to_set tr \<and> linear_instance t1 t2}\<close>
  using retrieve_generalizations_in_set retrieve_generalizations_sound retrieve_generalizations_complete sound_storage_alt_def complete_storage_alt_def subterm_at_path_empty
  by (smt (verit, best) Rep_index index_retrieve_generalizations.rep_eq index_to_set.rep_eq mem_Collect_eq set_eqI)

end