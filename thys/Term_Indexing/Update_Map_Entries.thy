theory Update_Map_Entries
  imports
    "Finite-Map-Extras.Finite_Map_Extras"
begin

section \<open>Updates to map entries\<close>

text \<open>This section defines functions used to update entries in a finite map. These are used to
      construct and update the index trees.\<close>

fun update_entry :: \<open>('a, 'b) fmap \<Rightarrow> 'a \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> ('a, 'b) fmap\<close> where
  \<open>update_entry m k f v = m(k $$:= f (case m $$ k of None \<Rightarrow> v | Some v0 \<Rightarrow> v0))\<close>

lemma update_entry_preservation: \<open>\<forall>x \<in> fmran' m. P x \<Longrightarrow>
                                  \<forall>v0. m $$ k = Some v0 \<longrightarrow> P (f v0) \<Longrightarrow>
                                  P (f v) \<Longrightarrow>
                                  \<forall>x \<in> fmran' (update_entry m k f v). P x\<close>
  by (smt (verit, best) fmlookup_ran'_iff fmupd_lookup option.case_eq_if option.collapse option.sel update_entry.simps)

lemma update_entry_ran:
  assumes \<open>m $$ k = None\<close>
    shows \<open>fmran' (m(k $$:= v)) = insert v (fmran' m)\<close>
proof (rule set_eqI)
  show \<open>\<And>x. (x \<in> fmran' (m(k $$:= v))) = (x \<in> insert v (fmran' m))\<close>
    by (metis assms fmlookup_ran'_iff fmupd_lookup insert_iff option.sel option.simps(3))
qed

fun update_entries :: \<open>('a, 'b) fmap \<Rightarrow> 'a list \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> 'b) \<Rightarrow> 'b \<Rightarrow> ('a, 'b) fmap\<close> where
  \<open>update_entries m [] f v = m\<close>
| \<open>update_entries m (k # ks) f v = update_entries (update_entry m k (f k) v) ks f v\<close>

lemma update_entries_dom: \<open>fmdom' (update_entries m ls f v) = set ls \<union> fmdom' m\<close>
  by (induction ls arbitrary: m) auto

lemma updt_entries_some:
  assumes \<open>k \<notin> set ks\<close>
      and \<open>m $$ k = Some v0\<close>
    shows \<open>update_entries m (k # ks) f v $$ k = Some (f k v0)\<close>
  using assms
proof (induction ks arbitrary: m)
  case Nil
  then show ?case
    by simp 
next
  case (Cons _ _)
  then show ?case
    by (smt (z3) fmupd_lookup fmupd_reorder_neq list.sel(1) list.sel(3) list.set_intros(1) list.set_intros(2) update_entries.simps(2) update_entry.simps) 
qed

lemma upd_entries_some:
  assumes \<open>distinct ks\<close>
      and \<open>k \<in> set ks\<close>
      and \<open>m $$ k = Some v0\<close>
    shows \<open>update_entries m ks f v $$ k = Some (f k v0)\<close>
  using assms
proof (induction ks arbitrary: m)
  case Nil
  then show ?case
    by simp 
next
  case (Cons a ks)
  then show ?case
    by (metis distinct.simps(2) fmupd_lookup set_ConsD updt_entries_some update_entries.simps(2) update_entry.simps) 
qed

lemma rew_ran_upd_entries_none:
  assumes \<open>distinct ls\<close>
      and \<open>\<forall>k\<in>set ls. m $$ k = None\<close>
    shows \<open>fmran' (update_entries m ls f v) = (\<lambda>y. f y v) ` set ls \<union> fmran' m\<close>
  using assms
proof (induction ls arbitrary: m)
  case Nil
  then show ?case 
    by simp
next
  case (Cons a ls)
  assume distinct_ls: \<open>distinct (a # ls)\<close>
  assume none_m_ls: \<open>\<forall>k\<in>set (a # ls). m $$ k = None\<close>
  have \<open>m $$ a = None\<close> and \<open>\<forall>k\<in>set ls. m $$ k = None\<close>
    using none_m_ls by auto
  let ?m' = \<open>m(a $$:= f a v)\<close>
  have \<open>fmran' (update_entries m (a # ls) f v) = fmran' (update_entries ?m' ls f v)\<close>
    by (simp add: none_m_ls)
  have IH: \<open>fmran' (update_entries ?m' ls f v) = (\<lambda>y. f y v) ` set ls \<union> fmran' ?m'\<close>
    by (metis Cons.IH distinct.simps(2) distinct_ls fmupd_lookup none_m_ls set_subset_Cons subsetD)
  have \<open>fmran' ?m' = insert (f a v) (fmran' m)\<close>
    by (simp add: \<open>m $$ a = None\<close> update_entry_ran)
  show \<open>fmran' (update_entries m (a # ls) f v) = (\<lambda>y. f y v) ` set (a # ls) \<union> fmran' m\<close>
    by (simp add: IH \<open>m $$ a = None\<close> update_entry_ran)
qed

fun update_or_remove_entry :: \<open>('a, 'b) fmap \<Rightarrow> 'a \<Rightarrow> ('b \<Rightarrow> 'b option) \<Rightarrow> ('a, 'b) fmap\<close> where
  \<open>update_or_remove_entry m k f = (case m $$ k of
                                    None \<Rightarrow> m
                                  | Some v \<Rightarrow> (case f v of
                                                None \<Rightarrow> fmdrop k m
                                              | Some v0 \<Rightarrow> m(k $$:= v0)))\<close>

lemma update_or_remove_entry_preservation: \<open>\<forall>x \<in> fmran' m. P x \<Longrightarrow>
                                            \<forall>v0 y. m $$ k = Some v0 \<and> f v0 = Some y \<longrightarrow> P y \<Longrightarrow>
                                            \<forall>x \<in> fmran' (update_or_remove_entry m k f). P x\<close>
  by (smt (verit, best) fmlookup_drop fmlookup_ran'_iff fmupd_lookup option.case_eq_if option.collapse update_or_remove_entry.simps)

lemma update_or_remove_entry_dom: \<open>fmdom' (update_or_remove_entry m k f) \<subseteq> fmdom' m\<close>
  by (simp add: fmlookup_dom'_iff option.case_eq_if)

fun update_or_remove_entries :: \<open>('a, 'b) fmap \<Rightarrow> 'a list \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> 'b option) \<Rightarrow> ('a, 'b) fmap\<close> where
  \<open>update_or_remove_entries m [] f = m\<close>
| \<open>update_or_remove_entries m (k # ks) f = update_or_remove_entries (update_or_remove_entry m k (f k)) ks f\<close>

lemma update_or_remove_entries_dom : \<open>fmdom' (update_or_remove_entries m ks f) \<subseteq> fmdom' m\<close>
proof (induction ks arbitrary: m)
  case Nil
  then show ?case by simp
next
  case (Cons _ _)
  then show ?case
    by (metis dual_order.trans update_or_remove_entries.simps(2) update_or_remove_entry_dom)
qed 

lemma update_or_remove_entries_hd:
  assumes \<open>k \<notin> set ks\<close>
      and \<open>m $$ k = Some v\<close>
    shows \<open>update_or_remove_entries m (k # ks) f $$ k = f k v\<close>
  using assms proof (induction ks arbitrary: m)
  case Nil
  then show ?case 
    by (simp add: option.case_eq_if) 
next
  case (Cons a ks)
  then show ?case
  proof (cases \<open>f k v\<close>)
    case None
    then show ?thesis using Cons 
      by (metis (mono_tags, lifting) fmdom'_drop fmdom'_notD option.case_eq_if option.distinct(1) option.sel subset_Diff_insert update_or_remove_entries.simps(2) update_or_remove_entries_dom update_or_remove_entry.simps)  
  next
    case (Some v)
    then show ?thesis
    proof (cases \<open>m $$ a\<close>)
      case None
      then show ?thesis 
        using Cons.IH Cons.prems(1) Cons.prems(2) Some by force
    next
      case s1:(Some u)
      then show ?thesis
      proof (cases \<open>f a u\<close>)
        case None
        then show ?thesis using s1 Some Cons  by (clarsimp simp add: fmdrop_fmupd)
      next
        case s2: (Some x)
        then show ?thesis using s1 Some Cons
          by (simp, metis fmupd_lookup fmupd_reorder_neq)
      qed
    qed
  qed
qed

lemma update_or_remove_entries_some: 
  assumes \<open>distinct ks\<close>
      and \<open>k \<in> set ks\<close>
      and \<open>m $$ k = Some v\<close>
    shows \<open>update_or_remove_entries m ks f $$ k = f k v\<close>
  using assms
proof (induction ks arbitrary: m)
  case Nil
  then show ?case 
    by simp
next
  case (Cons a ks)
  then show ?case
  proof (cases \<open>m $$ a\<close>)
    case None
    then show ?thesis using Cons
      by auto
  next
    case (Some v0)
    then show ?thesis using Cons  
      by (smt (verit, del_insts) distinct.simps(2) fmlookup_drop fmupd_lookup option.case_eq_if set_ConsD update_or_remove_entries.simps(2) update_or_remove_entry.simps update_or_remove_entries_hd) 
  qed
qed

end