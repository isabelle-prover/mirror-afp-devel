(*
Title:         Rely-Guarantee Verification of the CLH Lock
Author(s):     Robert Colvin, Scott Heiner, Peter Hoefner, Roger Su
Year:          2026
License:       BSD 2-Clause
Maintainer(s): Robert Colvin <r.colvin@uq.edu.au>
               Peter Hoefner <peter@hoefner-online.de>
               Roger Su <roger.c.su@proton.me>
*)

section \<open>CLH\label{sec:CLH}\<close>

theory CLH

imports
  "RG_Locks.Concurrent_Queue_Contract"
  "RG_Locks.RG_Syntax_Extensions"
  Pointers

begin

type_synonym thread_id = nat

consts NumThreads :: nat

abbreviation \<open>AllThreads \<equiv> {0 ..< NumThreads}\<close>

record node = wait :: bool

record clhs_state = \<open>node heap\<close> +
  tail  ::  pointer
  prev  :: \<open>thread_id \<Rightarrow> pointer\<close>
  myptr :: \<open>thread_id \<Rightarrow> pointer\<close> (* "procs[i].node" in the paper *)
  tmp   :: \<open>thread_id \<Rightarrow> pointer\<close> (* "procs[i].tmp"  in the paper *)
  aux_queue    :: \<open>thread_id list\<close>
  aux_lone     ::  pointer
  aux_reserved :: \<open>thread_id \<Rightarrow> pointer\<close>

definition clhs_init :: \<open>clhs_state set\<close> where
  \<open>clhs_init \<equiv> \<lbrace> \<acute>aux_queue = []
    \<and> \<acute>tail = \<acute>aux_lone \<and> \<acute>tail = Ptr NumThreads \<and> \<not> wait (\<acute>heap \<acute>tail)
    \<and> (\<forall> i < NumThreads. \<acute>myptr i = Ptr i \<and> \<acute>aux_reserved i = Ptr i) \<rbrace>\<close>

(*==================================================================*)
subsection \<open>Specification\<close>

definition clhs_inv_coupl :: \<open>clhs_state set\<close> where
  \<open>clhs_inv_coupl \<equiv> \<lbrace> \<acute>aux_lone # (map \<acute>aux_reserved \<acute>aux_queue)
                      = map \<acute>prev \<acute>aux_queue @ [\<acute>tail] \<rbrace>\<close>

definition clhs_inv_wait :: \<open>clhs_state set\<close> where
  \<open>clhs_inv_wait \<equiv> \<lbrace> \<not> wait (\<acute>heap \<acute>aux_lone)
    \<and> (\<forall> i \<in> set \<acute>aux_queue. wait (\<acute>heap (\<acute>aux_reserved i))) \<rbrace>\<close>

definition clhs_invar :: \<open>clhs_state set\<close> where
  \<open>clhs_invar \<equiv> clhs_inv_coupl \<inter> clhs_inv_wait \<inter>
    \<lbrace> distinct \<acute>aux_queue
    \<and> set \<acute>aux_queue \<subseteq> AllThreads
    \<and> inj_on \<acute>aux_reserved AllThreads
    \<and> (\<forall> i < NumThreads. \<acute>aux_reserved i \<noteq> \<acute>aux_lone) \<rbrace>\<close>
(*------------------------------------------------------------------*)
definition clhs_contract_locals :: \<open>thread_id \<Rightarrow> clhs_state rel\<close> where
  \<open>clhs_contract_locals i \<equiv> ids({myptr, prev, tmp, aux_reserved} @ i)\<close>

definition clhs_contract_queue :: \<open>thread_id \<Rightarrow> clhs_state rel\<close> where
  \<open>clhs_contract_queue i \<equiv> \<lbrace> queue_contract i \<ordmasculine>aux_queue \<ordfeminine>aux_queue \<rbrace>\<close>

definition clhs_contract_flag :: \<open>thread_id \<Rightarrow> clhs_state rel\<close> where
  \<open>clhs_contract_flag i \<equiv>
    \<lbrace> wait (\<ordfeminine>heap (\<ordfeminine>aux_reserved i)) = wait (\<ordmasculine>heap (\<ordmasculine>aux_reserved i)) \<rbrace>\<close>

definition clhs_contract :: \<open>thread_id \<Rightarrow> clhs_state rel\<close> where
  \<open>clhs_contract i \<equiv> clhs_contract_locals i
                   \<inter> clhs_contract_queue i
                   \<inter> clhs_contract_flag i\<close>
(*------------------------------------------------------------------*)
lemmas defs [simp] =
  clhs_inv_coupl_def
  clhs_inv_wait_def
  clhs_invar_def
  clhs_contract_locals_def
  clhs_contract_queue_def
  clhs_contract_flag_def
  clhs_contract_def

lemma init_invar:
  \<open>0 < NumThreads \<Longrightarrow> clhs_init \<subseteq> clhs_invar\<close>
  unfolding clhs_init_def
  by (fastforce simp: inj_on_def dest: sym)

abbreviation \<open>stable_clhs i S \<equiv>
  stable (S \<inter> clhs_invar)
         (lift_rely clhs_invar (clhs_contract i))\<close>

text \<open>Although the extended library~\cite{AFP-VSTTE} already defined a
@{text for_others} construct, here we override it because of the use of
@{text AllThreads}.\<close>

abbreviation for_others :: \<open>(thread_id \<Rightarrow> 'a rel) \<Rightarrow> thread_id \<Rightarrow> 'a rel\<close> where
  \<open>for_others R i \<equiv> \<Inter> j \<in> (AllThreads - {i}). R j\<close>

method method_seq for m :: \<open>clhs_state set\<close> =
  rule Seq[where mid = \<open>m \<inter> clhs_invar\<close>], goal_cases
(*------------------------------------------------------------------*)
lemma prev_hd_is_lone:
  assumes \<open>s \<in> clhs_inv_coupl\<close>
      and \<open>aux_queue s \<noteq> []\<close>
    shows \<open>prev s (hd (aux_queue s)) = aux_lone s\<close>
  using assms by (cases \<open>aux_queue s\<close>; fastforce)

lemma map_helper:
  \<open>\<lbrakk> map f xs = (map g ys) @ [b] ; y \<in> set ys \<rbrakk>
  \<Longrightarrow> \<exists> x \<in> set xs. f x = g y\<close>
  by (induction ys arbitrary: xs; fastforce)

lemma in_queue_not_wait_is_head:
  assumes \<open>s \<in> clhs_invar\<close>
      and \<open>i \<in> set (aux_queue s)\<close>
      and \<open>\<not> wait (heap s (prev s i))\<close>
    shows \<open>i = hd (aux_queue s)\<close>
proof-
  { assume \<open>i \<noteq> hd (aux_queue s)\<close>
    then obtain j ts where a_ts: \<open>i \<noteq> j \<and> aux_queue s = j # ts \<and> i \<in> set ts\<close>
      using assms(2) by (fastforce elim: list.set_cases)
    hence \<open>map (aux_reserved s) (aux_queue s) = map (prev s) ts @ [tail s]\<close>
      using assms(1) by force
    hence \<open>\<exists> k. k \<in> set (aux_queue s) \<and> prev s i = aux_reserved s k\<close>
      using a_ts by (fastforce dest: map_helper)
    hence \<open>wait (heap s (prev s i))\<close>
      using assms(1) by fastforce
    hence False
      using assms(3) by fastforce }
  thus ?thesis by fast
qed

(*==================================================================*)
subsection \<open>Acquire\<close>

abbreviation acq_code :: \<open>thread_id \<Rightarrow> clhs_state com\<close> where
  \<open>acq_code i \<equiv>
    (\<acute>myptr@i\<rightarrow>\<acute>wait := True) ;;
    Basic ((\<acute>prev[i] \<leftarrow> \<acute>tail) \<circ>>
           (\<acute>tail \<leftarrow> \<acute>myptr i) \<circ>>
           (\<acute>aux_queue \<leftarrow> \<acute>aux_queue @ [i])) ;;
    (\<acute>tmp[i] := \<acute>prev i) ;;
    (WHILE wait (\<acute>heap (\<acute>prev i)) DO SKIP OD)\<close>

abbreviation \<open>acq_mid_0 i \<equiv>
  \<lbrace> i \<notin> set \<acute>aux_queue \<and> \<acute>myptr i = \<acute>aux_reserved i \<rbrace>\<close>

abbreviation \<open>acq_mid_1 i \<equiv>
  \<lbrace> i \<notin> set \<acute>aux_queue \<and> \<acute>myptr i = \<acute>aux_reserved i
    \<and> wait (\<acute>heap (\<acute>myptr i)) \<rbrace>\<close>

abbreviation \<open>acq_mid_2 i \<equiv>
  \<lbrace> i \<in> set \<acute>aux_queue \<and> \<acute>myptr i = \<acute>aux_reserved i \<rbrace>\<close>

abbreviation \<open>acq_mid_3 i \<equiv>
  \<lbrace> i \<in> set \<acute>aux_queue \<and> \<acute>myptr i = \<acute>aux_reserved i
    \<and> \<acute>tmp i = \<acute>prev i \<rbrace>\<close>

abbreviation \<open>acq_mid_4 i \<equiv>
  \<lbrace> at_head i \<acute>aux_queue \<and> \<acute>myptr i = \<acute>aux_reserved i
    \<and> \<acute>tmp i = \<acute>aux_lone \<rbrace>\<close>

lemma stable_clhs_conjI:
  \<open>\<lbrakk> stable_clhs i \<lbrace> \<acute>P i \<rbrace> ; stable_clhs i \<lbrace> \<acute>Q i \<rbrace> \<rbrakk>
  \<Longrightarrow> stable_clhs i \<lbrace> \<acute>P i \<and> \<acute>Q i \<rbrace>\<close>
  unfolding stable_def by blast

lemma stable_clhs_acq_mid_4:
  \<open>stable_clhs i (acq_mid_4 i)\<close>
proof-
  have \<open>stable_clhs i \<lbrace> \<acute>myptr i = \<acute>aux_reserved i \<rbrace>\<close>
    by fastforce
  moreover
  have \<open>stable_clhs i \<lbrace> at_head i \<acute>aux_queue \<and> \<acute>tmp i = \<acute>aux_lone \<rbrace>\<close>
    unfolding stable_def apply clarsimp
    apply (subgoal_tac \<open>hd (aux_queue y) = hd (aux_queue x)\<close>)
     apply (auto dest!: arg_cong[where f = hd] simp: hd_append hd_map split: if_split_asm)[1]
    by (subgoal_tac \<open>prefix_before (aux_queue x) (hd (aux_queue x)) = []\<close>;
        simp add: prefix_before_empty_is_head)
  ultimately have \<open>stable_clhs i \<lbrace> \<acute>myptr i = \<acute>aux_reserved i \<and>
                     at_head i \<acute>aux_queue \<and> \<acute>tmp i = \<acute>aux_lone \<rbrace>\<close>
    by (fast intro: stable_clhs_conjI)
  moreover
  have \<open>acq_mid_4 i = \<lbrace> \<acute>myptr i = \<acute>aux_reserved i \<and>
                        at_head i \<acute>aux_queue \<and> \<acute>tmp i = \<acute>aux_lone \<rbrace>\<close>
    by fast
  ultimately show ?thesis
    by (simp only: conj_ac)
qed

lemma acq_1:
  assumes \<open>i < NumThreads\<close> shows
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_0 i }
  \<acute>myptr@i\<rightarrow>\<acute>wait := True
    { acq_mid_1 i }\<close>
proof method_basic_inv
  case est_guar
  thus ?case
    by (clarsimp simp add: assms inj_onD)
qed (use assms in fastforce)+

lemma acq_2:
  assumes \<open>i < NumThreads\<close> shows
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_1 i }
  Basic ((\<acute>prev[i] \<leftarrow> \<acute>tail) \<circ>>
           (\<acute>tail \<leftarrow> \<acute>myptr i) \<circ>>
           (\<acute>aux_queue \<leftarrow> \<acute>aux_queue @ [i]))
    { acq_mid_2 i }\<close>
  by (method_basic_inv; use assms in auto)

lemma acq_3:
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_2 i }
  \<acute>tmp[i] := \<acute>prev i
    { acq_mid_3 i }\<close>
  by (method_basic_inv; auto)

lemma acq_4:
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_3 i }
  WHILE wait (\<acute>heap (\<acute>prev i)) DO SKIP OD
    { acq_mid_4 i }\<close>
proof method_spinloop
  case est_post
  thus ?case
  proof-
    { fix x
      assume a: \<open>x \<in> acq_mid_3 i \<inter> clhs_invar \<inter> - \<lbrace> wait (\<acute>heap (\<acute>prev i)) \<rbrace>\<close>
      hence \<open>x \<in> \<lbrace> \<acute>tmp i = \<acute>aux_lone \<rbrace>\<close>
        using in_queue_not_wait_is_head[of x i] prev_hd_is_lone[of x] by force
      hence \<open>x \<in> acq_mid_4 i \<inter> clhs_invar\<close>
        using a in_queue_not_wait_is_head by fastforce }
    thus ?thesis by fastforce
  qed
qed (fastforce intro!: stable_clhs_acq_mid_4)+

theorem acq_combined:
  assumes \<open>i < NumThreads\<close> shows
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_0 i }
  acq_code i
    { acq_mid_4 i }\<close>
  by (method_seq \<open>acq_mid_3 i\<close>; blast intro: assms Seq acq_1 acq_2 acq_3 acq_4)

(*==================================================================*)
subsection \<open>Release\<close>

text \<open>The following sets the @{text wait} flag to False.\<close>

abbreviation set_flag :: \<open>thread_id \<Rightarrow> clhs_state \<Rightarrow> clhs_state\<close> where
  \<open>set_flag i s \<equiv> s\<lparr>
    heap := (heap s)(myptr s i := \<lparr> wait = False \<rparr>) \<rparr>\<close>

text \<open>The following
exchanges the values of @{text aux_lone} and @{text \<open>aux_reserved i\<close>}.\<close>

abbreviation exchange :: \<open>thread_id \<Rightarrow> clhs_state \<Rightarrow> clhs_state\<close> where
  \<open>exchange i s \<equiv> s\<lparr>
    aux_lone := aux_reserved s i,
    aux_reserved := (aux_reserved s)(i := aux_lone s) \<rparr>\<close>

abbreviation rel_code :: \<open>thread_id \<Rightarrow> clhs_state com\<close> where
  \<open>rel_code i \<equiv>
    Basic ((set_flag i) \<circ>>
           (exchange i) \<circ>>
           (\<acute>aux_queue \<leftarrow> tl \<acute>aux_queue)) ;;
    (\<acute>myptr[i] := \<acute>tmp i)\<close>

abbreviation rel_ln1 :: \<open>thread_id \<Rightarrow> clhs_state \<Rightarrow> clhs_state\<close> where
  \<open>rel_ln1 i \<equiv>
    (set_flag i) \<circ>>
    (exchange i) \<circ>>
    (\<acute>aux_queue \<leftarrow> tl \<acute>aux_queue)\<close>

abbreviation \<open>rel_mid_1 i \<equiv>
  \<lbrace> i \<notin> set \<acute>aux_queue \<and> \<acute>tmp i = \<acute>aux_reserved i \<rbrace>\<close>

lemma rel_1_est_inv:
  assumes \<open>s \<in> acq_mid_4 i \<inter> clhs_invar\<close>
      and \<open>i < NumThreads\<close>
    shows \<open>rel_ln1 i s \<in> clhs_invar\<close>
  unfolding clhs_invar_def
proof (intro IntI, goal_cases coupl wait others)
  case others
  thus ?case
  proof (standard, intro conjI, goal_cases)
    case 3
    have \<open>inj_on (aux_reserved s) AllThreads\<close>
      using assms(1) by fastforce
    thus ?case
      using assms unfolding inj_on_def
      by auto
  next
    case 4
    show ?case
      using assms apply simp
      by (elim conjE, drule spec[where x = i]; (fastforce simp: atLeast0LessThan inj_on_def))
  qed (cases \<open>aux_queue s\<close>; use assms in \<open>auto simp: distinct_tl\<close>)+
qed (cases \<open>aux_queue s\<close>; use assms in \<open>auto simp: inj_on_def\<close>)+

lemma rel_1_est_guar:
  assumes \<open>s \<in> acq_mid_4 i \<inter> clhs_invar\<close>
      and \<open>i < NumThreads\<close>
    shows \<open>(s, rel_ln1 i s) \<in> for_others clhs_contract i\<close>
  unfolding clhs_contract_def
proof (standard, intro IntI, goal_cases locals queue flag)
  case (queue j)
  thus ?case
    using assms queue_contract_tl[of j \<open>aux_queue s\<close>] by fastforce
qed (use assms in \<open>clarsimp simp: inj_on_contraD\<close>)+

lemma rel_1:
  assumes \<open>i < NumThreads\<close> shows
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_4 i }
    Basic ((set_flag i) \<circ>>
           (exchange i) \<circ>>
           (\<acute>aux_queue \<leftarrow> tl \<acute>aux_queue))
    { rel_mid_1 i }\<close>
proof method_basic_inv
  case est_guar
  thus ?case using assms rel_1_est_guar by blast
qed (use assms in \<open>fastforce simp: at_head_tl intro!: stable_clhs_acq_mid_4 rel_1_est_inv\<close>)+

lemma rel_2:
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { rel_mid_1 i }
  \<acute>myptr[i] := \<acute>tmp i
    { acq_mid_0 i }\<close>
  by (method_basic_inv; (clarsimp | fastforce))

theorem rel_combined:
  assumes \<open>i < NumThreads\<close> shows
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_4 i }
  rel_code i
    { acq_mid_0 i }\<close>
  by (method_seq \<open>rel_mid_1 i\<close>; fastforce simp: assms intro!: rel_1 rel_2)

(*==================================================================*)
subsection \<open>Combined\<close>

lemma clhs_local_loop:
  assumes \<open>i < NumThreads\<close> shows
  \<open>rely: clhs_contract i  guar: for_others clhs_contract i
    inv: clhs_invar       code:
    { acq_mid_0 i }
  WHILE True DO (acq_code i ;; rel_code i) OD
    { {} }\<close>
proof method_loop
  case loop_body show ?case
    apply (method_seq \<open>acq_mid_4 i\<close>)
    using assms by (fastforce dest: acq_combined rel_combined)+
qed (force+)

theorem clhs__global:
  assumes \<open>0 < NumThreads\<close> shows
  \<open>global_init: clhs_init  global_rely: Id
    \<parallel> i < NumThreads @
      { acq_mid_0 i, clhs_contract i }
    WHILE True DO (acq_code i ;; rel_code i) OD
      \<sslash> clhs_invar
      { for_others clhs_contract i, {} }
  global_guar: UNIV global_post: {}\<close>
proof method_multi_parallel
  case pre
  thus ?case
    apply (standard)+
      apply (fastforce simp: clhs_init_def)
     apply (fastforce simp: clhs_init_def)
    using init_invar by fastforce
qed (fastforce intro!: clhs_local_loop assms)+ (* takes a few seconds *)

end
