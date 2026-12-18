(*
Title:   RG Verification of the MCS Lock -- the Concrete Version
Author(s):     Robert Colvin, Scott Heiner, Peter Hoefner, Roger Su
Year:          2026
License:       BSD 2-Clause
Maintainer(s): Robert Colvin <r.colvin@uq.edu.au>
               Peter Hoefner <peter@hoefner-online.de>
               Roger Su <roger.c.su@proton.me>
*)

section \<open>MCS: Concrete Version\label{sec:MCS-2}\<close>

theory MCS_2

imports
  "RG_Locks.Concurrent_Queue_Contract"
  "RG_Locks.RG_Syntax_Extensions"
  Pointers

begin

type_synonym thread_id = nat

consts NumThreads :: nat

record node =
  wait :: bool
  next_node :: pointer

record mcs2_state = \<open>node heap\<close> +
  tail  :: pointer
  prev  :: \<open>thread_id \<Rightarrow> pointer\<close>
  succ  :: \<open>thread_id \<Rightarrow> pointer\<close>
  myptr :: \<open>thread_id \<Rightarrow> pointer\<close>
  aux_queue :: \<open>thread_id list\<close>
  aux_cas_result :: \<open>thread_id \<Rightarrow> bool\<close>

abbreviation mynode :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> node\<close> where
  \<open>mynode s i \<equiv> heap s (myptr s i)\<close>

definition mcs2_init :: \<open>mcs2_state set\<close> where
  \<open>mcs2_init \<equiv> \<lbrace> \<acute>aux_queue = [] \<and> \<acute>tail = Null \<and> \<acute>prev = (\<lambda>_.Null) \<and> \<acute>myptr = (\<lambda> i. Ptr i) \<rbrace>\<close>

abbreviation pred_sat :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> (thread_id \<Rightarrow> bool) \<Rightarrow> bool\<close> where
  \<open>pred_sat s i F \<equiv> \<forall> h. sublist [h,i] (aux_queue s) \<longrightarrow> F h\<close>

abbreviation next_of_pred_is_none :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>next_of_pred_is_none s i \<equiv> pred_sat s i (\<lambda>h. next_node (heap s (myptr s h)) = Null)\<close>

abbreviation next_of_pred_not_none :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>next_of_pred_not_none s i \<equiv> pred_sat s i (\<lambda>h. next_node (heap s (myptr s h)) \<noteq> Null)\<close>

(*==================================================================*)
subsection \<open>Invariant\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>Inherited from Intermediate MCS\<close>

definition mcs2_inv_prev :: \<open>mcs2_state set\<close> where
  \<open>mcs2_inv_prev \<equiv> \<lbrace> \<forall> i. i \<in> set \<acute>aux_queue \<longrightarrow>
      (\<acute>prev i = Null \<longrightarrow> at_head i \<acute>aux_queue)
    \<and> (\<acute>prev i \<noteq> Null \<longrightarrow> wait (\<acute>mynode i) = (\<not> at_head i \<acute>aux_queue))
    \<and> \<acute>pred_sat i (\<lambda>h. \<acute>prev i = \<acute>myptr h) \<rbrace>\<close>

definition mcs2_inv_last :: \<open>mcs2_state set\<close> where
  \<open>mcs2_inv_last \<equiv> \<lbrace> \<acute>aux_queue \<noteq> [] \<longrightarrow> next_node (\<acute>mynode (last \<acute>aux_queue)) = Null \<rbrace>\<close>

definition mcs2_inv_queue :: \<open>mcs2_state set\<close> where
  \<open>mcs2_inv_queue \<equiv> \<lbrace> distinct \<acute>aux_queue \<and> set \<acute>aux_queue \<subseteq> {..< NumThreads} \<rbrace>\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>New Clauses for the Present Version\<close>

definition mcs2_inv_tail :: \<open>mcs2_state set\<close> where
  \<open>mcs2_inv_tail \<equiv> \<lbrace> \<acute>tail = (if \<acute>aux_queue \<noteq> []
    then \<acute>myptr (last \<acute>aux_queue)
    else Null) \<rbrace>\<close>

definition mcs2_inv_next :: \<open>mcs2_state set\<close> where
  \<open>mcs2_inv_next \<equiv> \<lbrace> \<forall> i. i \<in> set \<acute>aux_queue \<longrightarrow>
      next_node (\<acute>mynode i) = Null
    \<or> (\<exists> j. next_node (\<acute>mynode i) = \<acute>myptr j \<and> sublist [i,j] \<acute>aux_queue) \<rbrace>\<close>

definition mcs2_inv_ptr :: \<open>mcs2_state set\<close> where
  \<open>mcs2_inv_ptr \<equiv> \<lbrace> inj \<acute>myptr \<and> (\<forall> i. \<acute>myptr i \<noteq> Null) \<rbrace>\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>Combined Invariant\<close>

definition mcs2_invar :: \<open>mcs2_state set\<close> where
  \<open>mcs2_invar \<equiv> mcs2_inv_prev \<inter> mcs2_inv_last \<inter> mcs2_inv_queue
              \<inter> mcs2_inv_tail \<inter> mcs2_inv_next \<inter> mcs2_inv_ptr\<close>

lemma mcs2_invar_subgoals:
  assumes \<open>s \<in> mcs2_inv_prev\<close>
      and \<open>s \<in> mcs2_inv_last\<close>
      and \<open>s \<in> mcs2_inv_queue\<close>
      and \<open>s \<in> mcs2_inv_tail\<close>
      and \<open>s \<in> mcs2_inv_next\<close>
      and \<open>s \<in> mcs2_inv_ptr\<close>
    shows \<open>s \<in> mcs2_invar\<close>
  using assms by (fastforce simp: mcs2_invar_def)

method method_mcs2_invar = rule mcs2_invar_subgoals,
  goal_cases mcs2_inv_prev mcs2_inv_last mcs2_inv_queue mcs2_inv_tail mcs2_inv_next mcs2_inv_ptr

lemmas defs_invar [simp] =
  mcs2_inv_prev_def
  mcs2_inv_last_def
  mcs2_inv_queue_def
  mcs2_inv_tail_def
  mcs2_inv_next_def
  mcs2_inv_ptr_def
  mcs2_invar_def

lemma init_invar:
  \<open>s \<in> mcs2_init \<Longrightarrow> s \<in> mcs2_invar\<close>
  by (method_mcs2_invar; simp_all add: inj_def mcs2_init_def)

(*==================================================================*)
subsection \<open>Rely and Guarantee\<close>

text \<open>All the rely- and guarantee-clauses are inherited from the
intermediate version of MCS.\<close>

definition mcs2_contract_locals_id :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_contract_locals_id i \<equiv> ids({prev, succ} @ i)
                            \<inter> id(aux_cas_result @ i)
                            \<inter> id(myptr)\<close>

definition mcs2_contract_queue :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_contract_queue i \<equiv> \<lbrace> queue_contract i \<ordmasculine>aux_queue \<ordfeminine>aux_queue \<rbrace>\<close>

definition mcs2_contract_wait :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_contract_wait i \<equiv> \<lbrace> wait (\<ordfeminine>mynode i) \<noteq> wait (\<ordmasculine>mynode i)
    \<longrightarrow> (i \<in> set \<ordmasculine>aux_queue \<and> hd \<ordmasculine>aux_queue \<noteq> i \<and> hd \<ordfeminine>aux_queue = i
        \<and> wait (\<ordmasculine>mynode i) \<and> \<not> wait (\<ordfeminine>mynode i)) \<rbrace>\<close>

definition mcs2_rely_knows_succ :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_rely_knows_succ i \<equiv> \<lbrace> next_node (\<ordfeminine>mynode i) \<noteq> next_node (\<ordmasculine>mynode i)
    \<longrightarrow> i \<in> set \<ordfeminine>aux_queue \<and> i \<noteq> last \<ordfeminine>aux_queue \<and>
        next_node (\<ordmasculine>mynode i) = Null \<rbrace>\<close>

definition mcs2_rely_head :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_rely_head i \<equiv> \<lbrace> \<ordmasculine>pred_sat i (\<lambda>h. next_node (\<ordmasculine>mynode h) = Null \<longrightarrow> sublist [h,i] \<ordfeminine>aux_queue) \<rbrace>\<close>

definition mcs2_rely_prev :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_rely_prev i \<equiv> \<lbrace> \<ordmasculine>pred_sat i (\<lambda>h. next_node (\<ordmasculine>mynode h) = next_node (\<ordfeminine>mynode h)) \<rbrace>\<close>

definition mcs2_guar_knows_succ :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_guar_knows_succ i \<equiv> \<lbrace>
    (next_node (\<ordmasculine>mynode i) \<noteq> next_node (\<ordfeminine>mynode i)
      \<longrightarrow> i \<notin> set \<ordmasculine>aux_queue \<and> next_node (\<ordfeminine>mynode i) = Null)
  \<and> (\<forall> h. h \<noteq> i
      \<longrightarrow> next_node (\<ordmasculine>mynode h) \<noteq> next_node (\<ordfeminine>mynode h)
        \<longrightarrow> next_node (\<ordmasculine>mynode h) = Null
          \<and> next_node (\<ordfeminine>mynode h) \<noteq> Null
          \<and> \<ordmasculine>prev i = \<ordmasculine>myptr h
          \<and> sublist [h,i] \<ordmasculine>aux_queue) \<rbrace>\<close>

definition mcs2_guar_head :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_guar_head i \<equiv> \<lbrace> \<forall> j.
    sublist [i,j] \<ordmasculine>aux_queue \<and> next_node (\<ordmasculine>mynode i) = Null
    \<longrightarrow> sublist [i,j] \<ordfeminine>aux_queue \<rbrace>\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>Combined Rely and Guarantee\<close>

definition mcs2_rely :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_rely i \<equiv> mcs2_contract_locals_id i
              \<inter> mcs2_contract_queue i
              \<inter> mcs2_contract_wait i
              \<inter> mcs2_rely_knows_succ i
              \<inter> mcs2_rely_prev i
              \<inter> mcs2_rely_head i\<close>

definition mcs2_guar :: \<open>thread_id \<Rightarrow> mcs2_state rel\<close> where
  \<open>mcs2_guar i \<equiv> for_others mcs2_contract_locals_id i
              \<inter> for_others mcs2_contract_queue i
              \<inter> for_others mcs2_contract_wait i
              \<inter> mcs2_guar_knows_succ i
              \<inter> mcs2_guar_head i\<close>

lemmas defs_rg [simp] =
  mcs2_contract_locals_id_def
  mcs2_contract_queue_def
  mcs2_contract_wait_def
  mcs2_rely_prev_def
  mcs2_rely_knows_succ_def
  mcs2_guar_knows_succ_def
  mcs2_rely_head_def
  mcs2_guar_head_def
  mcs2_rely_def
  mcs2_guar_def

lemma mcs2_guar_subgoals:
  assumes \<open>(s1, s2) \<in> for_others mcs2_contract_locals_id i\<close>
      and \<open>(s1, s2) \<in> for_others mcs2_contract_queue i\<close>
      and \<open>(s1, s2) \<in> for_others mcs2_contract_wait i\<close>
      and \<open>(s1, s2) \<in> mcs2_guar_knows_succ i\<close>
      and \<open>(s1, s2) \<in> mcs2_guar_head i\<close>
    shows \<open>(s1, s2) \<in> mcs2_guar i\<close>
  using assms by fastforce

method method_mcs2_guar =
  rule mcs2_guar_subgoals,
  goal_cases locals queue wait knows_succ head_nod

(*==================================================================*)
subsection \<open>Invariant and RG Combined\<close>

lemma mcs2_guar_inv_subgoals:
  assumes \<open>(s1, s2) \<in> mcs2_guar i\<close>
      and \<open>s1 \<in> mcs2_invar \<and> s2 \<in> mcs2_invar\<close>
    shows \<open>(s1, s2) \<in> lift_guar mcs2_invar (mcs2_guar i)\<close>
  using assms lift_guar_def by blast

method method_mcs2_guar_inv =
  rule mcs2_guar_inv_subgoals,
  goal_cases guar invar

abbreviation mcs2_stable :: \<open>thread_id \<Rightarrow> mcs2_state set \<Rightarrow> bool\<close> where
  \<open>mcs2_stable i S \<equiv> stable (S \<inter> mcs2_invar)
                            (lift_rely mcs2_invar (mcs2_rely i))\<close>

lemma mcs2_stable_subgoals:
  assumes \<open>\<And> s1 s2.
           \<lbrakk> s1 \<in> S \<inter> mcs2_invar ; (s1,s2) \<in> lift_rely mcs2_invar (mcs2_rely i) \<rbrakk> \<Longrightarrow> s2 \<in> S\<close>
    shows \<open>mcs2_stable i S\<close>
  using assms unfolding stable_def lift_rely_def by blast

method method_mcs2_stable = rule mcs2_stable_subgoals

lemma mcs2_stable_decompose_conjunction:
  \<open>\<lbrakk> mcs2_stable i \<lbrace> p1 \<rbrace> ; mcs2_stable i \<lbrace> p2 \<rbrace> \<rbrakk> \<Longrightarrow> mcs2_stable i \<lbrace> p1 \<and> p2 \<rbrace>\<close>
  unfolding stable_def by blast

lemma mcs2_stable_decompose_conjunction':
  \<open>\<lbrakk> mcs2_stable i \<lbrace> \<acute>p1 \<rbrace> ; mcs2_stable i \<lbrace> \<acute>p2 \<rbrace> \<rbrakk> \<Longrightarrow> mcs2_stable i \<lbrace> \<acute>p1 \<and> \<acute>p2 \<rbrace>\<close>
  unfolding stable_def by blast

lemma mcs2_stable_decompose_intersection:
  \<open>\<lbrakk> mcs2_stable i S1 ; mcs2_stable i S2 \<rbrakk> \<Longrightarrow> mcs2_stable i (S1 \<inter> S2)\<close>
  unfolding stable_def by blast

lemma stable_if_then_else:
  assumes b:  \<open>stable (\<lbrace> \<acute>B \<rbrace> \<inter> I) R\<close>
      and nb: \<open>stable (\<lbrace> \<not> \<acute>B \<rbrace> \<inter> I) R\<close>
      and p:  \<open>stable (\<lbrace> \<acute>P \<rbrace> \<inter> I) R\<close>
      and q:  \<open>stable (\<lbrace> \<acute>Q \<rbrace> \<inter> I) R\<close>
    shows \<open>stable (\<lbrace> if \<acute>B then \<acute>P else \<acute>Q \<rbrace> \<inter> I) R\<close>
  unfolding stable_def
proof (intro allI impI)
  fix x y
  assume x: \<open>x \<in> \<lbrace> if \<acute>B then \<acute>P else \<acute>Q \<rbrace> \<inter> I\<close> and xy: \<open>(x, y) \<in> R\<close>
  show \<open>y \<in> \<lbrace> if \<acute>B then \<acute>P else \<acute>Q \<rbrace> \<inter> I\<close>
  proof (cases \<open>B x\<close>)
    case True
    hence \<open>x \<in> \<lbrace> \<acute>B \<rbrace> \<inter> I\<close> and \<open>x \<in> \<lbrace> \<acute>P \<rbrace> \<inter> I\<close>
      using x by fastforce+
    hence \<open>y \<in> \<lbrace> \<acute>B \<rbrace> \<inter> I\<close> and \<open>y \<in> \<lbrace> \<acute>P \<rbrace> \<inter> I\<close>
      using b p xy unfolding stable_def by blast+
    thus ?thesis by fastforce
  next
    case False
    hence \<open>x \<in> \<lbrace> \<not> \<acute>B \<rbrace> \<inter> I\<close> and \<open>x \<in> \<lbrace> \<acute>Q \<rbrace> \<inter> I\<close>
      using x by auto
    hence \<open>y \<in> \<lbrace> \<not> \<acute>B \<rbrace> \<inter> I\<close> and \<open>y \<in> \<lbrace> \<acute>Q \<rbrace> \<inter> I\<close>
      using nb q xy unfolding stable_def by blast+
    thus ?thesis
      by fastforce
  qed
qed

lemma at_head_not_last_has_succ:
  assumes \<open>i \<noteq> last xs\<close>
      and \<open>at_head i xs\<close>
    shows \<open>\<exists> j. sublist [i,j] xs\<close>
  using assms
  by (fastforce simp: opt_last_not_none opt_last_some_last)

text \<open>Stability lemmas of simple clauses that are used in both Acquire
and Release.\<close>

lemma mcs2_stable_in_queue:
  shows \<open>mcs2_stable i \<lbrace> i \<in> set \<acute>aux_queue \<rbrace>\<close>
    and \<open>mcs2_stable i \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace>\<close>
  by (method_mcs2_stable, simp)+

lemma mcs2_stable_cas_result:
  shows \<open>mcs2_stable i \<lbrace> \<acute>aux_cas_result i \<rbrace>\<close>
    and \<open>mcs2_stable i \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>\<close>
  by (method_mcs2_stable, simp)+

lemma mcs2_stable_succ_null:
  shows \<open>mcs2_stable i \<lbrace> \<acute>succ i = Null \<rbrace>\<close>
    and \<open>mcs2_stable i \<lbrace> \<acute>succ i \<noteq> Null \<rbrace>\<close>
  by (method_mcs2_stable, simp)+

lemma mcs2_stable_prev_null:
  shows \<open>mcs2_stable i \<lbrace> \<acute>prev i \<noteq> Null \<rbrace>\<close>
  by (method_mcs2_stable, simp)

lemma mcs2_stable_at_head:
  \<open>mcs2_stable i \<lbrace> at_head i \<acute>aux_queue \<rbrace>\<close>
proof method_mcs2_stable
  fix s1 s2
  assume a1: \<open>(s1, s2) \<in> lift_rely mcs2_invar (mcs2_rely i)\<close> and
         a2: \<open>s1 \<in> \<lbrace> at_head i \<acute>aux_queue \<rbrace> \<inter> mcs2_invar\<close>
  hence \<open>queue_contract i (aux_queue s1) (aux_queue s2)\<close>
    by simp
  thus \<open>s2 \<in> \<lbrace> at_head i \<acute>aux_queue \<rbrace>\<close> using stable_at_head
    using a2 by fast
qed

(*==================================================================*)
subsection \<open>Acquire\<close>

abbreviation mcs2_swap :: \<open>thread_id \<Rightarrow> mcs2_state \<Rightarrow> mcs2_state\<close> where
  \<open>mcs2_swap i \<equiv> (\<acute>prev[i] \<leftarrow> \<acute>tail) \<circ>>
                (\<acute>tail \<leftarrow> \<acute>myptr i) \<circ>>
                (\<acute>aux_queue \<leftarrow> \<acute>aux_queue @ [i])\<close>

abbreviation mcs2_acq :: \<open>thread_id \<Rightarrow> mcs2_state com\<close> where
  \<open>mcs2_acq i \<equiv>
    (\<acute>myptr@i\<rightarrow>\<acute>wait := True) ;;
    (\<acute>myptr@i\<rightarrow>\<acute>next_node := Null) ;;
    Basic (mcs2_swap i) ;;
    (IF \<acute>prev i \<noteq> Null THEN
      (\<acute>prev@i\<rightarrow>\<acute>next_node := \<acute>myptr i) ;;
      (WHILE wait (\<acute>heap (\<acute>myptr i)) DO SKIP OD)
    FI)\<close>

abbreviation pre_swap :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>pre_swap i \<equiv> \<lbrace> i \<notin> set \<acute>aux_queue
    \<and> wait (\<acute>mynode i)
    \<and> next_node (\<acute>mynode i) = Null \<rbrace>\<close>

abbreviation post_swap :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>post_swap i \<equiv> \<lbrace> i \<in> set \<acute>aux_queue
    \<and> wait (\<acute>mynode i)
    \<and> \<acute>next_of_pred_is_none i \<rbrace>\<close>

abbreviation pre_acq_loop :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>pre_acq_loop i \<equiv> \<lbrace> i \<in> set \<acute>aux_queue
    \<and> \<acute>next_of_pred_not_none i
    \<and> \<acute>prev i \<noteq> Null \<rbrace>\<close>

lemma mcs2_stable_post_swap:
  \<open>mcs2_stable i (post_swap i)\<close>
proof method_mcs2_stable
  fix s1 s2
  assume a1: \<open>s1 \<in> (post_swap i) \<inter> mcs2_invar\<close>
  assume a2: \<open>(s1,s2) \<in> lift_rely mcs2_invar (mcs2_rely i)\<close>
  have \<open>s2 \<in> \<lbrace> i \<in> set \<acute>aux_queue \<rbrace>\<close>
    using a1 a2 by simp
  moreover
  have \<open>s2 \<in> \<lbrace> wait (\<acute>mynode i) \<rbrace>\<close>
  proof (rule ccontr)
    assume \<open>s2 \<notin> \<lbrace> wait (\<acute>mynode i) \<rbrace>\<close>
    hence hd: \<open>hd (aux_queue s1) \<noteq> i \<and> hd (aux_queue s2) = i\<close>
      using a1 a2 by auto
    moreover have \<open>i \<in> set (aux_queue s1)\<close>
      using a1 by simp
    ultimately obtain h where \<open>sublist [h,i] (aux_queue s1)\<close>
      using in_queue_not_hd_pred by force
    hence \<open>sublist [h,i] (aux_queue s2)\<close>
      using a1 a2 by simp
    moreover have \<open>distinct (aux_queue s2)\<close>
      using a1 a2 by simp
    ultimately show False
      using hd sublist_ij_j_not_hd by fastforce
  qed
  moreover
  have \<open>s2 \<in> \<lbrace> \<acute>pred_sat i (\<lambda>h. next_node (\<acute>mynode h) = Null) \<rbrace>\<close>
  proof-
    { fix h assume h: \<open>sublist [h,i] (aux_queue s2)\<close>
      have d1: \<open>distinct (aux_queue s1)\<close> and d2: \<open>distinct (aux_queue s2)\<close>
        using a1 a2 by simp_all
      have qc: \<open>queue_contract i (aux_queue s1) (aux_queue s2)\<close>
        using a2 by simp
      have i1: \<open>i \<in> set (aux_queue s1)\<close>
        using a1 by simp
      have \<open>i \<noteq> hd (aux_queue s2)\<close>
        using sublist_ij_j_not_hd[OF d2 h] .
      hence \<open>i \<noteq> hd (aux_queue s1)\<close>
        using stable_at_head[OF qc] i1 by auto
      then obtain h0 where h0: \<open>sublist [h0,i] (aux_queue s1)\<close>
        using in_queue_not_hd_pred[OF i1] by blast
      hence \<open>next_node (mynode s1 h0) = Null\<close>
        using a1 by blast
      hence h0': \<open>sublist [h0,i] (aux_queue s2) \<and> next_node (mynode s2 h0) = Null\<close>
        using a2 h0 by auto
      hence \<open>h = h0\<close>
        using sublist_ij_prefix_last[OF d2 h] sublist_ij_prefix_last[OF d2, of h0 i] h0' by simp
      hence \<open>next_node (mynode s2 h) = Null\<close>
        using h0' by simp }
    thus ?thesis by simp
  qed
  ultimately show \<open>s2 \<in> post_swap i\<close> unfolding stable_def by blast
qed

lemma mcs2_stable_next_of_pred_not_none:
  \<open>mcs2_stable i \<lbrace> \<acute>next_of_pred_not_none i \<rbrace>\<close>
proof method_mcs2_stable
  fix s1 s2
  assume a1: \<open>s1 \<in> \<lbrace> \<acute>next_of_pred_not_none i \<rbrace> \<inter> mcs2_invar\<close>
     and a2: \<open>(s1, s2) \<in> lift_rely mcs2_invar (mcs2_rely i)\<close>
  { fix h
    assume \<open>sublist [h,i] (aux_queue s2)\<close>
    moreover have \<open>queue_contract i (aux_queue s1) (aux_queue s2)
                 \<and> distinct (aux_queue s1) \<and> distinct (aux_queue s2)\<close>
      using a1 a2 by fastforce
    ultimately have ln: \<open>sublist [h,i] (aux_queue s1)\<close>
      by (auto intro: queue_contract_preserves_sublist_pred)
    hence \<open>next_node (mynode s2 h) \<noteq> Null\<close>
      using a1 a2 ln by fastforce }
  thus \<open>s2 \<in> \<lbrace> \<acute>next_of_pred_not_none i \<rbrace>\<close>
    by blast
qed

(*------------------------------------------------------------------*)
subsubsection \<open>RG Theorems\<close>

theorem acq_init_1:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }
  \<acute>myptr@i\<rightarrow>\<acute>wait := True
  { \<lbrace> i \<notin> set \<acute>aux_queue \<and> wait (\<acute>mynode i) \<rbrace> }\<close>
proof method_basic_inv
  case stab_post
  thus ?case
    by (method_mcs2_stable, clarsimp)
qed (fastforce simp: inj_eq intro!: mcs2_stable_in_queue(2) dest: injD)+

theorem acq_init_2:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { \<lbrace> i \<notin> set \<acute>aux_queue \<and> wait (\<acute>mynode i) \<rbrace> }
  \<acute>myptr@i\<rightarrow>\<acute>next_node := Null
  { pre_swap i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case by (method_mcs2_stable, clarsimp)
next
  case stab_post
  thus ?case by (method_mcs2_stable, clarsimp)
qed (fastforce simp: inj_eq)+

theorem acq_swap:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { pre_swap i }
  Basic (mcs2_swap i)
  { post_swap i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case by (method_mcs2_stable, clarsimp)
next
  case stab_post
  thus ?case using mcs2_stable_post_swap by blast
next
  case est_inv
  thus ?case
  proof (standard, standard, method_mcs2_invar)
    case (mcs2_inv_prev s)
    thus ?case
    proof-
      { fix j assume a0: \<open>j \<in> set (aux_queue (mcs2_swap i s))\<close>
                     (is \<open>j \<in> set (aux_queue ?s)\<close>)
        have \<open>prev ?s j = Null \<longrightarrow> at_head j (aux_queue ?s)\<close> (is ?A)
          using mcs2_inv_prev a0 by auto
        moreover
        have \<open>prev ?s j \<noteq> Null \<longrightarrow> wait (mynode ?s j) = (\<not> at_head j (aux_queue ?s))\<close>
          (is ?B)
          using mcs2_inv_prev a0 by auto
        moreover
        have \<open>pred_sat ?s j (\<lambda>h. prev ?s j = myptr ?s h)\<close> (is ?C)
          using mcs2_inv_prev a0 apply clarsimp
          apply (intro conjI impI allI)
             apply (drule (1) sublist_ij_opt_last)
             apply (simp add: opt_last_some_last)
            apply (drule (1) sublist_ij_not_last)
            apply blast
           apply (simp add: sublist_Cons_right)
          by simp
        ultimately have \<open>?A \<and> ?B \<and> ?C\<close> by blast }
      thus ?thesis by simp
    qed
  next
    case (mcs2_inv_next s)
    thus ?case
    proof-
      { fix j assume j: \<open>j \<in> set (aux_queue (mcs2_swap i s))\<close> (is \<open>j \<in> set (aux_queue ?s)\<close>)
        have \<open>next_node (mynode ?s j) = Null \<or>
          (\<exists> k. next_node (mynode ?s j) = myptr ?s k \<and> sublist [j,k] (aux_queue ?s))\<close>
        proof (cases \<open>i = j\<close>)
          case True
          thus ?thesis
            using mcs2_inv_next by fastforce
        next
          case False
          thus ?thesis
            apply (cases \<open>j \<in> set (aux_queue s)\<close>)
             using mcs2_inv_next sublist_append apply (simp, blast)
            using j by fastforce
        qed }
      thus ?thesis by fastforce
    qed
  qed (use assms in fastforce)+
next
  case est_guar
  thus ?case
    by (auto simp add: sublist_append)
next
qed (fastforce simp: opt_last_some_last sublist_Cons_right dest: sublist_ij_opt_last)+

theorem acq_if_1:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { post_swap i \<inter> \<lbrace> \<acute>prev i \<noteq> Null \<rbrace> }
  \<acute>prev@i\<rightarrow>\<acute>next_node := \<acute>myptr i
  { pre_acq_loop i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case
    by (fastforce intro!: mcs2_stable_prev_null mcs2_stable_post_swap
                          mcs2_stable_decompose_intersection)
next
  case stab_post
  thus ?case
    by (fastforce intro!: mcs2_stable_decompose_conjunction' mcs2_stable_prev_null
                          mcs2_stable_next_of_pred_not_none mcs2_stable_in_queue)+
next
  case est_inv
  thus ?case
  proof (standard, standard, method_mcs2_invar)
    case (mcs2_inv_prev s)
    thus ?case apply simp
      by (intro allI impI, elim conjE allE) auto
  next
    case (mcs2_inv_next s)
    thus ?case apply simp
      apply (intro allI impI exI)
      apply (elim conjE)
      apply (subgoal_tac \<open>i \<noteq> hd (aux_queue s)\<close>)
       apply (frule (1) in_queue_not_hd_pred)
       apply (fastforce simp: inj_eq)
      apply blast
    done
  next
    case (mcs2_inv_last s)
    thus ?case
      apply simp
      apply (intro impI)
      apply (elim conjE)
      apply (subgoal_tac \<open>i \<noteq> hd (aux_queue s)\<close>)
       apply (frule (1) in_queue_not_hd_pred)
      by (elim exE allE; fastforce simp: inj_eq dest: in_queue_not_hd_pred sublist_ij_i_not_last)+
  qed simp_all
next
  case est_guar
  thus ?case
  proof (standard, standard, method_mcs2_guar)
    case (knows_succ s)
    thus ?case
      using est_guar apply clarsimp
      by (auto simp: inj_eq dest: in_queue_not_hd_pred_distinct)
  qed auto
qed auto

theorem acq_if_2:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { pre_acq_loop i }
  WHILE wait (\<acute>heap (\<acute>myptr i)) DO SKIP OD
  { \<lbrace> at_head i \<acute>aux_queue \<rbrace> }\<close>
proof method_spinloop
  case stable_pre
  thus ?case
    using mcs2_stable_in_queue(1)
          mcs2_stable_next_of_pred_not_none
          mcs2_stable_prev_null
          mcs2_stable_decompose_conjunction'
    by presburger
next
  case stable_post
  thus ?case
    apply method_mcs2_stable
    using stable_at_head by auto
qed auto

(*==================================================================*)
subsection \<open>Release\<close>

text \<open>Overview of the instructions and assertions of Release.\<close>

abbreviation mcs2_cas :: \<open>thread_id \<Rightarrow> mcs2_state \<Rightarrow> mcs2_state\<close> where
  \<open>mcs2_cas i s \<equiv> (if tail s = myptr s i
    then ((\<acute>tail \<leftarrow> Null) \<circ>>
          (\<acute>aux_cas_result[i] \<leftarrow> True) \<circ>>
          (\<acute>aux_queue \<leftarrow> [])) s
    else (\<acute>aux_cas_result[i] \<leftarrow> False) s)\<close>

abbreviation mcs2_update_flag :: \<open>thread_id \<Rightarrow> mcs2_state \<Rightarrow> mcs2_state\<close> where
  \<open>mcs2_update_flag i s \<equiv> s\<lparr>
    heap := fun_upd (heap s)
                    (succ s i)
                    ((heap s (succ s i))\<lparr>wait := False \<rparr>),
    aux_queue := tl (aux_queue s) \<rparr>\<close>

abbreviation mcs2_rel :: \<open>thread_id \<Rightarrow> mcs2_state com\<close> where
  \<open>mcs2_rel i \<equiv>
    \<acute>succ[i] := next_node (\<acute>heap (\<acute>myptr i)) ;;
    \<acute>aux_cas_result[i] := False ;;
    (IF \<acute>succ i = Null THEN
      Basic (mcs2_cas i) ;;
      (IF \<not> \<acute>aux_cas_result i THEN
        \<acute>succ[i] := next_node (\<acute>heap (\<acute>myptr i)) ;;
        WHILE \<acute>succ i = Null DO
          \<acute>succ[i] := next_node (\<acute>heap (\<acute>myptr i))
        OD
      FI)
    FI) ;;
    (IF \<not> \<acute>aux_cas_result i THEN
      Basic (mcs2_update_flag i)
    FI)\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>Constituents of the Midpoints\<close>

abbreviation succ_null_or_some :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>succ_null_or_some s i \<equiv> succ s i = Null \<or>
    (\<forall> j. succ s i = myptr s j \<longrightarrow> sublist [i,j] (aux_queue s))\<close>

lemma mcs2_stable_succ_null_or_some:
  \<open>mcs2_stable i \<lbrace> \<acute>succ_null_or_some i \<rbrace>\<close>
proof method_mcs2_stable
  fix s1 s2
  assume ap: \<open>s1 \<in> \<lbrace> \<acute>succ_null_or_some i \<rbrace> \<inter> mcs2_invar\<close>
  assume ar: \<open>(s1, s2) \<in> lift_rely mcs2_invar (mcs2_rely i)\<close>
  show \<open>s2 \<in> \<lbrace> \<acute>succ_null_or_some i \<rbrace>\<close>
  proof-
    { fix j assume aa: \<open>succ s2 i \<noteq> Null \<and> succ s2 i = myptr s2 j\<close>
      hence \<open>succ s1 i \<noteq> Null\<close>
        using ar mcs2_contract_locals_id_def by (simp, argo)
      hence \<open>succ s1 i = myptr s1 j \<longrightarrow> sublist [i,j] (aux_queue s1)\<close>
        using ap by blast
      moreover have \<open>succ s1 i = myptr s1 j\<close>
        using aa ar by simp
      ultimately have \<open>sublist [i,j] (aux_queue s1)\<close>
        by blast
      moreover have \<open>queue_contract i (aux_queue s1) (aux_queue s2)\<close>
        using ar by simp
      moreover have \<open>distinct (aux_queue s1) \<and> distinct (aux_queue s2)\<close>
        using ap ar by simp
      ultimately have \<open>sublist [i,j] (aux_queue s2)\<close>
        using queue_contract_preserves_sublist_succ by fast }
  thus ?thesis by blast
  qed
qed

(*------------------------------------------------------------------*)
abbreviation succ_next_link :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>succ_next_link s i \<equiv> succ s i \<noteq> Null \<longrightarrow> succ s i = next_node (mynode s i)\<close>

lemma mcs2_stable_succ_next_link:
  \<open>mcs2_stable i \<lbrace> \<acute>succ_next_link i \<rbrace>\<close>
proof method_mcs2_stable
  fix s1 s2
  assume ap: \<open>s1 \<in> \<lbrace> \<acute>succ_next_link i \<rbrace> \<inter> mcs2_invar\<close>
  assume ar: \<open>(s1, s2) \<in> lift_rely mcs2_invar (mcs2_rely i)\<close>
  show \<open>s2 \<in> \<lbrace> \<acute>succ_next_link i \<rbrace>\<close>
  proof-
    { assume aa: \<open>succ s2 i \<noteq> Null\<close>
      hence \<open>succ s2 i = next_node (mynode s2 i)\<close>
        using ap ar by simp argo }
    thus ?thesis by fastforce
  qed
qed

(*------------------------------------------------------------------*)
abbreviation has_succ :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>has_succ s i \<equiv> \<exists> j. sublist [i,j] (aux_queue s)\<close>

lemma mcs2_stable_has_succ:
  \<open>mcs2_stable i \<lbrace> \<acute>has_succ i \<rbrace>\<close>
proof method_mcs2_stable
  fix s1 s2
  assume a1: \<open>s1 \<in> \<lbrace> \<acute>has_succ i \<rbrace> \<inter> mcs2_invar\<close>
     and a2: \<open>(s1, s2) \<in> lift_rely mcs2_invar (mcs2_rely i)\<close>
  from a1 obtain j where \<open>sublist [i,j] (aux_queue s1)\<close>
    by blast
  moreover have \<open>queue_contract i (aux_queue s1) (aux_queue s2)\<close>
    using a2 by simp
  moreover have \<open>distinct (aux_queue s1) \<and> distinct (aux_queue s2)\<close>
    using a1 a2 by simp
  ultimately show \<open>s2 \<in> \<lbrace> \<acute>has_succ i \<rbrace>\<close>
    using queue_contract_preserves_sublist_succ by fast
qed

(*------------------------------------------------------------------*)
abbreviation cas_if_then_else :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>cas_if_then_else s i \<equiv> (if aux_cas_result s i
    then i \<notin> set (aux_queue s)
    else at_head i (aux_queue s) \<and> has_succ s i)\<close>

lemma mcs2_stable_cas_if:
  \<open>mcs2_stable i \<lbrace> \<acute>cas_if_then_else i \<rbrace>\<close>
  by (rule stable_if_then_else[OF mcs2_stable_cas_result mcs2_stable_in_queue(2)
        mcs2_stable_decompose_conjunction'[OF mcs2_stable_at_head mcs2_stable_has_succ]])

(*------------------------------------------------------------------*)
abbreviation knows_succ :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>knows_succ s i \<equiv> succ s i \<noteq> Null \<and>
                    succ s i = next_node (mynode s i)\<close>

lemma mcs2_stable_knows_succ:
  \<open>mcs2_stable i \<lbrace> \<acute>knows_succ i \<rbrace>\<close>
proof-
  have \<open>\<lbrace> \<acute>knows_succ i \<rbrace> = \<lbrace> \<acute>succ i \<noteq> Null \<and> \<acute>succ_next_link i \<rbrace>\<close>
    by auto
  thus ?thesis
    using mcs2_stable_decompose_conjunction'[OF mcs2_stable_succ_null(2) mcs2_stable_succ_next_link]
    by presburger
qed

(*------------------------------------------------------------------*)
abbreviation pre_last_block :: \<open>mcs2_state \<Rightarrow> thread_id \<Rightarrow> bool\<close> where
  \<open>pre_last_block s i \<equiv> (if aux_cas_result s i
    then i \<notin> set (aux_queue s)
    else at_head i (aux_queue s) \<and> knows_succ s i)\<close>

lemma mcs2_stable_pre_last:
  \<open>mcs2_stable i \<lbrace> \<acute>pre_last_block i \<rbrace>\<close>
  by (rule stable_if_then_else[OF mcs2_stable_cas_result mcs2_stable_in_queue(2)
        mcs2_stable_decompose_conjunction'[OF mcs2_stable_at_head mcs2_stable_knows_succ]])

(*==================================================================*)
subsubsection \<open>Actual Midpoints\<close>

text \<open>Below, each midpoint is identified by its preceding instruction.\<close>

abbreviation midpoint_rel_1 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_1 i \<equiv> \<lbrace>
    at_head i \<acute>aux_queue \<and> \<acute>succ_null_or_some i \<and> \<acute>succ_next_link i \<rbrace>\<close>

abbreviation midpoint_rel_2 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_2 i \<equiv> \<lbrace>
    at_head i \<acute>aux_queue \<and> \<acute>succ_null_or_some i \<and> \<acute>succ_next_link i \<and>
    \<not> \<acute>aux_cas_result i \<rbrace>\<close>

abbreviation midpoint_rel_3 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_3 i \<equiv> \<lbrace>
    at_head i \<acute>aux_queue \<and> \<acute>succ_null_or_some i \<and> \<acute>succ_next_link i \<and>
    \<not> \<acute>aux_cas_result i \<and> \<acute>succ i = Null \<rbrace>\<close>

abbreviation midpoint_rel_4 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_4 i \<equiv> \<lbrace> \<acute>cas_if_then_else i \<and>
    \<acute>succ_null_or_some i \<and> \<acute>succ_next_link i \<and> \<acute>succ i = Null \<rbrace>\<close>

abbreviation midpoint_rel_5 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_5 i \<equiv> \<lbrace> \<not> \<acute>aux_cas_result i \<and>
    at_head i \<acute>aux_queue \<and> \<acute>has_succ i \<and> \<acute>succ_next_link i \<and> \<acute>succ i = Null \<rbrace>\<close>

abbreviation midpoint_rel_6 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_6 i \<equiv> \<lbrace> \<not> \<acute>aux_cas_result i \<and>
    at_head i \<acute>aux_queue \<and> \<acute>has_succ i \<and> \<acute>succ_next_link i \<and> \<acute>succ_null_or_some i \<rbrace>\<close>

abbreviation midpoint_rel_9 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_9 i \<equiv> \<lbrace> \<not> \<acute>aux_cas_result i \<and>
    at_head i \<acute>aux_queue \<and> \<acute>knows_succ i \<rbrace>\<close>

abbreviation midpoint_rel_11 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_11 i \<equiv> \<lbrace> \<acute>pre_last_block i \<rbrace>\<close>

abbreviation midpoint_rel_12 :: \<open>thread_id \<Rightarrow> mcs2_state set\<close> where
  \<open>midpoint_rel_12 i \<equiv> midpoint_rel_9 i\<close>

(*==================================================================*)
subsubsection \<open>RG Theorems\<close>

theorem rel_init_1:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { \<lbrace> at_head i \<acute>aux_queue \<rbrace> }
  \<acute>succ[i] := next_node (\<acute>heap (\<acute>myptr i))
  { midpoint_rel_1 i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case using mcs2_stable_at_head by blast
next
  case stab_post
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_at_head
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link)
next
  case est_post
  thus ?case
    apply (simp, intro allI impI, elim conjE)
    apply (drule spec[where x = i], drule spec[where x = i])
    by (auto dest: injD)
qed auto

theorem rel_init_2:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { midpoint_rel_1 i }
  \<acute>aux_cas_result[i] := False
  { midpoint_rel_2 i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_at_head
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link)
next
  case stab_post
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_at_head
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link
               mcs2_stable_cas_result(2))
qed auto

theorem rel_cas:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { midpoint_rel_3 i }
  Basic (mcs2_cas i)
  { midpoint_rel_4 i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_at_head
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link
               mcs2_stable_cas_result(2)
               mcs2_stable_succ_null(1))
next
  case stab_post
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_if
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link
               mcs2_stable_succ_null(1))
next
  case est_post
  show ?case
  proof (intro allI impI)
    fix s
    assume cas_if: \<open>s \<in> midpoint_rel_3 i \<inter> mcs2_invar\<close>
    have \<open>cas_if_then_else (mcs2_cas i s) i\<close>
    proof (cases \<open>aux_cas_result (mcs2_cas i s) i\<close>)
      case True
      thus ?thesis by (fastforce simp: mcs2_state.surjective)
    next
      case False
      hence guard: \<open>tail s \<noteq> myptr s i\<close>
        by force
      hence \<open>at_head i (aux_queue (mcs2_cas i s))\<close>
        using cas_if by auto
      moreover
      have \<open>i \<noteq> last (aux_queue s)\<close>
      proof-
        have \<open>s \<in> mcs2_inv_tail\<close>
          using cas_if by simp
        moreover have \<open>aux_queue s \<noteq> []\<close>
          using cas_if by force
        ultimately have \<open>tail s = myptr s (last (aux_queue s))\<close>
          by simp
        hence \<open>myptr s i \<noteq> myptr s (last (aux_queue s))\<close>
          using guard by presburger
        thus ?thesis using inj_eq by blast
      qed
      hence \<open>has_succ s i\<close>
        by (rule at_head_not_last_has_succ) (use cas_if in simp)
      hence \<open>has_succ (mcs2_cas i s) i\<close>
        using guard by simp
      ultimately show ?thesis using False by fastforce
    qed
    moreover have \<open>s \<in> midpoint_rel_3 i\<close>
      using cas_if by blast
    ultimately show \<open>mcs2_cas i s \<in> midpoint_rel_4 i\<close>
      by auto
  qed
next
  case est_guar
  thus ?case
  proof (standard, standard, method_mcs2_guar)
    case (queue s)
    thus ?case
    proof (cases \<open>tail s = myptr s i\<close>)
      case True
      have \<open>tail s = myptr s (last (aux_queue s))\<close>
        using queue by auto
      moreover have \<open>inj (myptr s)\<close>
        using queue by simp
      ultimately have \<open>i = last (aux_queue s)\<close>
        using True by (simp add: inj_eq)
      moreover have \<open>at_head i (aux_queue s)\<close>
        using queue by fast
      moreover have \<open>distinct (aux_queue s)\<close>
        using queue by simp
      ultimately have \<open>aux_queue s = [i]\<close>
        using opt_last_at_head[of \<open>aux_queue s\<close> i] last_and_opt_last[of \<open>aux_queue s\<close>]
        by force
      thus ?thesis by simp
    next
      case False
      thus ?thesis by force
    qed
  next
    case (head_nod s)
    thus ?case
      apply clarsimp
      apply (frule (1) injD, frule (1) sublist_ij_i_not_last)
      by simp
  qed auto
qed auto

theorem rel_loop_body:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { midpoint_rel_5 i }
  \<acute>succ[i] := next_node (\<acute>heap (\<acute>myptr i))
  { midpoint_rel_6 i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_result(2)
               mcs2_stable_at_head
               mcs2_stable_has_succ
               mcs2_stable_succ_next_link
               mcs2_stable_succ_null(1))
next
  case stab_post
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_result(2)
               mcs2_stable_at_head
               mcs2_stable_has_succ
               mcs2_stable_succ_next_link
               mcs2_stable_succ_null_or_some)
next
  case est_post
  show ?case
  proof (intro allI impI)
    fix s
    assume s: \<open>s \<in> midpoint_rel_5 i \<inter> mcs2_invar\<close>
    let ?s = \<open>s\<lparr>succ := (succ s)(i := next_node (mynode s i))\<rparr>\<close>
    have \<open>i \<in> set (aux_queue s) \<and> s \<in> mcs2_inv_next\<close>
      using s by simp
    hence \<open>next_node (mynode s i) = Null \<or>
      (\<exists> j. next_node (mynode s i) = myptr s j \<and> sublist [i,j] (aux_queue s))\<close>
      by simp
    moreover
    have \<open>succ ?s i = next_node (mynode s i)\<close>
      by simp
    ultimately
    have \<open>succ ?s i = Null \<or>
      (\<exists> j. succ ?s i = myptr s j \<and> sublist [i,j] (aux_queue s))\<close>
      by presburger
    hence \<open>succ_null_or_some ?s i\<close>
      using s apply simp
      apply (elim conjE)
      apply (drule spec[where x = i])
      apply (drule spec[where x = i])
      by (auto dest: injD spec[where x = i])
    moreover have \<open>s \<in> midpoint_rel_5 i\<close>
      using s by blast
    ultimately show \<open>?s \<in> midpoint_rel_6 i\<close>
      by auto
  qed
qed auto

theorem rel_loop:
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { midpoint_rel_6 i }
  WHILE \<acute>succ i = Null DO
    \<acute>succ[i] := next_node (\<acute>heap (\<acute>myptr i))
  OD
  { midpoint_rel_9 i }\<close>
proof method_loop
  case stable_pre show ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_result(2)
               mcs2_stable_at_head
               mcs2_stable_has_succ
               mcs2_stable_succ_next_link
               mcs2_stable_succ_null_or_some)
next
  case stable_post
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_result(2)
               mcs2_stable_at_head
               mcs2_stable_knows_succ)
next
  case id_guar
  thus ?case using lift_guar_def by blast
next
  case loop_exit
  thus ?case by blast
next
  case loop_body
  have \<open>\<lbrace> \<not> \<acute>aux_cas_result i \<and> at_head i \<acute>aux_queue \<and> \<acute>has_succ i \<and>
          \<acute>succ_next_link i \<and> \<acute>succ_null_or_some i\<rbrace> \<inter> mcs2_invar \<inter> \<lbrace>\<acute>succ i = Null\<rbrace>
      \<subseteq> \<lbrace> \<not> \<acute>aux_cas_result i \<and> at_head i \<acute>aux_queue \<and> \<acute>has_succ i \<and>
          \<acute>succ_next_link i \<and> \<acute>succ i = Null \<rbrace> \<inter> mcs2_invar\<close>
    by blast
  thus ?case using rel_loop_body strengthen_pre by fast
qed

lemma rel_final_succ:
  assumes \<open>s \<in> midpoint_rel_12 i \<inter> mcs2_invar\<close>
  obtains j where \<open>succ s i = myptr s j\<close> \<open>j = hd (tl (aux_queue s))\<close>
                  \<open>tl (aux_queue s) \<noteq> []\<close> \<open>j \<in> set (aux_queue s)\<close>
proof-
  have m: \<open>s \<in> midpoint_rel_12 i\<close> and iq: \<open>s \<in> mcs2_inv_queue\<close>
    using assms unfolding mcs2_invar_def by blast+
  hence i: \<open>i \<in> set (aux_queue s)\<close> \<open>hd (aux_queue s) = i\<close> \<open>distinct (aux_queue s)\<close>
    by (simp_all)
  have sn: \<open>next_node (mynode s i) \<noteq> Null\<close> \<open>succ s i = next_node (mynode s i)\<close>
    using m by auto
  have n: \<open>s \<in> mcs2_inv_next\<close>
    using assms unfolding mcs2_invar_def by blast
  obtain j where \<open>next_node (mynode s i) = myptr s j\<close> \<open>sublist [i,j] (aux_queue s)\<close>
    using n i(1) sn(1) unfolding mcs2_inv_next_def by blast
  hence j: \<open>succ s i = myptr s j\<close> \<open>sublist [i,j] (aux_queue s)\<close>
    using sn(2) by simp_all
  moreover have \<open>j = hd (tl (aux_queue s))\<close>
    using sublist_ij_hd_tl[of \<open>aux_queue s\<close> i j] i j by simp
  moreover have js: \<open>j \<in> set (aux_queue s)\<close>
    using j set_mono_sublist by force
  moreover have \<open>tl (aux_queue s) \<noteq> []\<close>
    using i js sublist_ij_j_not_hd[of \<open>aux_queue s\<close> i j] j
    by (cases \<open>aux_queue s\<close>; fastforce)
  ultimately show thesis
    using that by fastforce
qed

theorem rel_final:
  assumes \<open>i < NumThreads\<close>
  shows
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { midpoint_rel_12 i }
  Basic (mcs2_update_flag i)
  { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case
    by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_result(2)
               mcs2_stable_at_head
               mcs2_stable_knows_succ)
next
  case stab_post
  thus ?case using mcs2_stable_in_queue(2) by fast
next
  case id_guar
  thus ?case by auto
next
  case est_inv
  thus ?case
  proof (standard, standard, method_mcs2_invar)
    case (mcs2_inv_prev s)
    then obtain j where j: \<open>succ s i = myptr s j\<close> \<open>j = hd (tl (aux_queue s))\<close>
                         \<open>tl (aux_queue s) \<noteq> []\<close> \<open>j \<in> set (aux_queue s)\<close>
      by (rule rel_final_succ)
    have m: \<open>s \<in> midpoint_rel_12 i\<close> and iq: \<open>s \<in> mcs2_inv_queue\<close>
      and ip: \<open>s \<in> mcs2_inv_ptr\<close> and pi: \<open>s \<in> mcs2_inv_prev\<close>
      using mcs2_inv_prev unfolding mcs2_invar_def by blast+
    hence p: \<open>hd (aux_queue s) = i\<close> \<open>distinct (aux_queue s)\<close> \<open>inj (myptr s)\<close>
      by simp_all
    have t: \<open>\<forall> k \<in> set (tl (aux_queue s)). k \<in> set (aux_queue s) \<and> k \<noteq> i\<close>
      using p by (cases \<open>aux_queue s\<close>) auto
    show ?case
      using j p t pi
      by (fastforce simp: inj_def dest: tl_preserves_sublist intro!: mcs2_inv_prev_def)
  next
    case (mcs2_inv_next s)
    have iq: \<open>s \<in> mcs2_inv_queue\<close> and ni: \<open>s \<in> mcs2_inv_next\<close>
      using mcs2_inv_next unfolding mcs2_invar_def by blast+
    have p: \<open>distinct (aux_queue s)\<close>
      using iq by simp
    have t: \<open>\<forall> k \<in> set (tl (aux_queue s)). k \<in> set (aux_queue s)\<close>
      using p by (cases \<open>aux_queue s\<close>) auto
    show ?case
      using p t ni unfolding mcs2_inv_next_def
      by (auto intro: sublist_ij_holds_on_tl)
         (drule_tac x = ia in spec, force dest: sublist_ij_holds_on_tl)
  next
    case (mcs2_inv_tail s)
    then obtain j where j: \<open>succ s i = myptr s j\<close> \<open>j = hd (tl (aux_queue s))\<close>
                         \<open>tl (aux_queue s) \<noteq> []\<close> \<open>j \<in> set (aux_queue s)\<close>
      by (rule rel_final_succ)
    have \<open>s \<in> mcs2_inv_tail\<close>
      using mcs2_inv_tail unfolding mcs2_invar_def by blast
    thus ?case
      using j unfolding mcs2_inv_tail_def by (auto simp: last_tl)
  next
    case (mcs2_inv_last s)
    then obtain j where j: \<open>succ s i = myptr s j\<close> \<open>j = hd (tl (aux_queue s))\<close>
                         \<open>tl (aux_queue s) \<noteq> []\<close> \<open>j \<in> set (aux_queue s)\<close>
      by (rule rel_final_succ)
    have \<open>s \<in> mcs2_inv_last\<close>
      using mcs2_inv_last unfolding mcs2_invar_def by blast
    thus ?case
      using j unfolding mcs2_inv_last_def by (auto simp: last_tl)
  next
    case (mcs2_inv_ptr s)
    thus ?case by simp
  next
    case (mcs2_inv_queue s)
    have \<open>s \<in> mcs2_inv_queue\<close>
      using mcs2_inv_queue unfolding mcs2_invar_def by blast
    thus ?case
      unfolding mcs2_inv_queue_def by (cases \<open>aux_queue s\<close>) auto
  qed
next
  case est_post
  thus ?case by (simp add: at_head_tl)
next
  case est_guar
  thus ?case
  proof (standard, standard, method_mcs2_guar)
    case (locals s)
    thus ?case by simp
  next
    case (queue s)
    have m: \<open>s \<in> midpoint_rel_12 i\<close> and iq: \<open>s \<in> mcs2_inv_queue\<close>
      using queue unfolding mcs2_invar_def by blast+
    hence \<open>hd (aux_queue s) = i\<close> \<open>distinct (aux_queue s)\<close> \<open>i \<in> set (aux_queue s)\<close>
      by simp_all
    thus ?case
      by (cases \<open>aux_queue s\<close>) (auto simp: tl_prefix_before tl_suffix_after intro: suffix_ConsI)
  next
    case (wait s)
    then obtain j where j: \<open>succ s i = myptr s j\<close> \<open>j = hd (tl (aux_queue s))\<close>
                         \<open>tl (aux_queue s) \<noteq> []\<close> \<open>j \<in> set (aux_queue s)\<close>
      by (rule rel_final_succ)
    hence \<open>inj (myptr s)\<close> \<open>hd (aux_queue s) = i\<close>
      using wait by simp_all
    thus ?case
      using j by (auto dest: injD)
  next
    case (head_nod s)
    thus ?case
      using head_nod by auto
  qed auto
qed

(*==================================================================*)
subsection \<open>Combined RG Theorems\<close>

method method_seq for m :: \<open>mcs2_state set\<close> =
  rule Seq[where mid = \<open>m \<inter> mcs2_invar\<close>], goal_cases

theorem mcs2_acq_overall:
  assumes \<open>i < NumThreads\<close>
  shows
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }
  mcs2_acq i
  { \<lbrace> at_head i \<acute>aux_queue \<rbrace> }\<close>
proof (method_seq \<open>post_swap i\<close>)
  case 1 show ?case
    apply (method_seq \<open>pre_swap i\<close>)
     apply (method_seq \<open>\<lbrace> i \<notin> set \<acute>aux_queue \<and> wait (\<acute>mynode i) \<rbrace>\<close>; use acq_init_1 acq_init_2 in \<open>fastforce\<close>)
    using assms by (fastforce intro!: acq_swap)
  case 2 show ?case
    apply method_cond
        apply (blast intro: mcs2_stable_post_swap)
       apply (blast intro: mcs2_stable_at_head)
      apply fastforce
     apply (method_seq \<open>pre_acq_loop i\<close>; use acq_if_1 acq_if_2 in \<open>fastforce simp: Int_assoc Int_commute\<close>)
    by fastforce
qed

theorem mcs2_rel_overall:
  assumes \<open>i < NumThreads\<close>
  shows
  \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
  { \<lbrace> at_head i \<acute>aux_queue \<rbrace> }
  mcs2_rel i
  { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }\<close>
proof (method_seq \<open>midpoint_rel_11 i\<close>)
  case 1 show ?case
  proof (method_seq \<open>midpoint_rel_2 i\<close>)
    case 1 show ?case
    proof (method_seq \<open>midpoint_rel_1 i\<close>)
      case 1 show ?case using rel_init_1 by presburger
      case 2 show ?case using rel_init_2 by presburger
    qed
  next
    case 2 show ?case
    proof method_cond
      case stab_pre show ?case
        by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_at_head
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link
               mcs2_stable_cas_result(2))
    next
      case stab_post show ?case using mcs2_stable_pre_last by blast
      case guar_id   show ?case using lift_guar_def by fast
      case else_br   show ?case by auto
    next
      case then_br show ?case
      proof (method_seq \<open>midpoint_rel_4 i\<close>)
        case 1
        have \<open>midpoint_rel_2 i \<inter> mcs2_invar \<inter> \<lbrace> \<acute>succ i = Null \<rbrace>
            = midpoint_rel_3 i \<inter> mcs2_invar\<close>
          by fast
        thus ?case using rel_cas by presburger
      next
        case 2 show ?case
        proof method_cond
          case stab_pre show ?case
            by (intro mcs2_stable_decompose_conjunction'
               mcs2_stable_cas_if
               mcs2_stable_succ_null_or_some
               mcs2_stable_succ_next_link
               mcs2_stable_succ_null(1))
        next
          case then_br show ?case
          proof (method_seq \<open>midpoint_rel_6 i\<close>)
            case 1
            have \<open>midpoint_rel_4 i \<inter> mcs2_invar \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>
                \<subseteq> midpoint_rel_5 i \<inter> mcs2_invar\<close>
              by force
            thus ?case using rel_loop_body strengthen_pre by fast
          next
            case 2
            have \<open>midpoint_rel_9 i \<inter> mcs2_invar
               \<subseteq> midpoint_rel_11 i \<inter> mcs2_invar\<close>
              by auto
            thus ?case
              using rel_loop weaken_post by blast
          qed
        qed (fastforce intro!: mcs2_stable_pre_last)+
      qed
    qed
  qed
next
  case 2 show ?case
  proof method_cond
    case stab_pre  show ?case using mcs2_stable_pre_last by blast
    case stab_post show ?case using mcs2_stable_in_queue(2) by presburger
    case then_br
    have \<open>midpoint_rel_11 i \<inter> mcs2_invar \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>
        = midpoint_rel_12 i \<inter> mcs2_invar\<close>
      by force
    thus ?case
      using rel_final assms by presburger
  qed fastforce+
qed

theorem mcs2_local_loop:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs2_rely i  guar: mcs2_guar i  inv: mcs2_invar  code:
      { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }
    WHILE True DO (mcs2_acq i ;; mcs2_rel i) OD
      { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }\<close>
proof method_loop
  case loop_body
  thus ?case
    apply (method_seq \<open>\<lbrace> at_head i \<acute>aux_queue \<rbrace>\<close>)
    using assms mcs2_acq_overall mcs2_rel_overall by fastforce+
qed (fastforce intro!: mcs2_stable_in_queue(2))+

(*==================================================================*)
subsection \<open>Global RG Theorems\<close>

lemma guar_implies_rely_lma':
  assumes assm_i_j:  \<open>i \<noteq> j\<close>
      and assm_guar: \<open>(s1, s2) \<in> mcs2_guar i\<close>
      and assm_pre: \<open>s1 \<in> mcs2_invar \<and> s2 \<in> mcs2_invar\<close>
    shows \<open>(s1, s2) \<in> mcs2_rely j\<close>
unfolding mcs2_rely_def
proof (intro IntI)
  from assm_guar assm_pre
  have ln_s2: \<open>s2 \<in> mcs2_invar \<and> (s1,s2) \<in> mcs2_guar i\<close>
    by fastforce
  hence g_nod: \<open>(s1,s2) \<in> mcs2_guar_knows_succ i\<close>
    by simp
  show \<open>(s1,s2) \<in> mcs2_contract_locals_id j\<close>
   and \<open>(s1,s2) \<in> mcs2_contract_queue j\<close>
   and \<open>(s1,s2) \<in> mcs2_contract_wait j\<close>
    using ln_s2 assm_i_j unfolding mcs2_guar_def by fast+
  show \<open>(s1,s2) \<in> mcs2_rely_knows_succ j\<close>
  proof-
    { assume \<open>next_node (mynode s1 j) \<noteq> next_node (mynode s2 j)\<close>
      hence ln1: \<open>next_node (mynode s1 j) = Null
                    \<and> next_node (mynode s2 j) \<noteq> Null
                    \<and> prev s1 i = myptr s1 j
                    \<and> sublist [j,i] (aux_queue s1)\<close>
        using g_nod assm_i_j by simp
      have ln2: \<open>sublist [j,i] (aux_queue s2)\<close>
        apply (rule queue_contract_preserves_sublist_succ[where ?xs = \<open>aux_queue s1\<close>], goal_cases)
        using assms assm_pre by (fastforce simp: ln1 intro!: ln_s2)+
      hence \<open>j \<in> set (aux_queue s2)\<close>
        by (force dest: set_mono_sublist)
      moreover have \<open>j \<noteq> last (aux_queue s2)\<close>
        apply (rule sublist_ij_i_not_last[where ?j = i])
        using assm_pre by (fastforce intro!: ln2)+
      ultimately have ?thesis
        using ln1 by fastforce }
    thus ?thesis by fastforce
  qed
  show \<open>(s1,s2) \<in> mcs2_rely_prev j\<close>
  proof-
    { fix h assume a: \<open>sublist [h,j] (aux_queue s1)\<close>
      have \<open>next_node (mynode s1 h) = next_node (mynode s2 h)\<close>
      proof (cases \<open>h = i\<close>)
        case True
        thus ?thesis
          using a ln_s2
          by (fastforce dest: set_mono_sublist)
      next
        case False
        thus ?thesis
          using a g_nod assm_i_j assm_pre
                sublist_ij_suffix_hd_j[of \<open>aux_queue s1\<close> h i]
                sublist_ij_suffix_hd_j[of \<open>aux_queue s1\<close> h j]
          apply clarsimp
          apply (rule ccontr)
          apply (drule_tac x = h in spec)
          by auto
      qed }
    thus ?thesis by simp
  qed
  show \<open>(s1,s2) \<in> mcs2_rely_head j\<close>
  proof-
    { fix h assume a: \<open>sublist [h,j] (aux_queue s1) \<and> next_node (mynode s1 h) = Null\<close>
      have \<open>sublist [h,j] (aux_queue s2)\<close>
      proof (cases \<open>h = i\<close>)
        case True
        thus ?thesis
          using a ln_s2 mcs2_guar_head_def by fastforce
      next
        case False
        hence \<open>queue_contract h (aux_queue s1) (aux_queue s2)\<close>
          using ln_s2 by simp
        moreover have \<open>distinct (aux_queue s1) \<and> distinct (aux_queue s2)\<close>
          using assm_pre ln_s2 by simp
        ultimately show ?thesis
          by (rule queue_contract_preserves_sublist_succ) (use a in simp)
      qed }
    thus ?thesis by simp
  qed
qed

lemma guar_implies_rely_lma:
  assumes assm_i_j:  \<open>i \<noteq> j\<close>
      and assm_guar: \<open>(s1, s2) \<in> lift_guar mcs2_invar (mcs2_guar i)\<close>
    shows \<open>(s1, s2) \<in> lift_rely mcs2_invar (mcs2_rely j)\<close>
proof-
  have ln1: \<open>s1 = s2 \<or> (s1 \<in> mcs2_invar \<and> s2 \<in> mcs2_invar \<and> (s1, s2) \<in> mcs2_guar i)\<close>
    using assm_guar lift_guar_def by blast
  moreover
  { assume a: \<open>s1 \<noteq> s2\<close>
    hence \<open>(s1, s2) \<in> mcs2_rely j\<close>
      using assms guar_implies_rely_lma' ln1 by blast
    moreover have \<open>s1 \<in> mcs2_invar \<longrightarrow> s2 \<in> mcs2_invar\<close>
      using ln1 a by auto
    ultimately have ?thesis using lift_rely_def by blast }
  ultimately show ?thesis by fastforce
qed

theorem mcs2_global:
  assumes \<open>0 < NumThreads\<close> shows
  \<open>global_init: mcs2_init  global_rely: Id
    \<parallel> i < NumThreads @
      { \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace>, mcs2_rely i }
    WHILE True DO (mcs2_acq i ;; mcs2_rel i) OD
      \<sslash> mcs2_invar
      { mcs2_guar i, \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> }
  global_guar: UNIV global_post: \<lbrace> \<acute>aux_queue = [] \<rbrace>\<close>
proof method_multi_parallel
  case guar_rely
  thus ?case
    by (fastforce intro!: guar_implies_rely_lma[rotated])
next
  case post
  show ?case
  proof
    fix x
    assume x: \<open>x \<in> (\<Inter> i \<in> {i. i < NumThreads}. \<lbrace> i \<notin> set \<acute>aux_queue \<rbrace> \<inter> mcs2_invar)\<close>
    have q: \<open>i \<notin> set (aux_queue x)\<close> if \<open>i < NumThreads\<close> for i
      using x that by fastforce
    have \<open>x \<in> mcs2_inv_queue\<close>
      using x assms by fastforce
    thus \<open>x \<in> \<lbrace> \<acute>aux_queue = [] \<rbrace>\<close>
      using assms by (auto simp: x intro: hd_in_set dest: q)
  qed
qed (fastforce simp: mcs2_init_def inj_def intro!: init_invar mcs2_local_loop)+

(*==================================================================*)
end
