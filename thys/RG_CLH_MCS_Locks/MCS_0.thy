(*
Title:         RG Verification of the MCS Lock -- the Intermediate Version
Author(s):     Robert Colvin, Scott Heiner, Peter Hoefner, Roger Su
Year:          2026
License:       BSD 2-Clause
Maintainer(s): Robert Colvin <r.colvin@uq.edu.au>
               Peter Hoefner <peter@hoefner-online.de>
               Roger Su <roger.c.su@proton.me>
*)

section \<open>MCS: Intermediate Version\label{sec:MCS-0}\<close>

text \<open>This is an \emph{intermediate} version of the MCS Lock that
abstracts most details away, and retains only the MCS Lock's most
characteristic aspect, which is the loop in \emph{release}.

This loop is necessary due to the potential situation where a releasing
thread knows that it is not at the tail of the queue (after the CAS
returns False) but does not yet know the identity of its successor.
The purpose of the loop is to load the information about the successor.

In this abstraction, a thread can access the abstract queue directly to
check whether it is at the tail of the queue. Whether or not a thread
knows the identity of its successor, we model this with a local
variable @{text knows_succ} per thread; @{text \<open>knows_succ i\<close>} is True
if and only if Thread @{text i} knows the identity of its successor in
the queue.\<close>

theory MCS_0

imports
  "RG_Locks.Concurrent_Queue_Contract"
  "RG_Locks.RG_Syntax_Extensions"

begin

type_synonym thread_id = nat

consts NumThreads :: nat

record mcs0_state =
  knows_succ :: \<open>thread_id \<Rightarrow> bool\<close>
  wait :: \<open>thread_id \<Rightarrow> bool\<close>
  prev :: \<open>thread_id \<Rightarrow> thread_id option\<close>
  queue :: \<open>thread_id list\<close>
  aux_cas_result :: \<open>thread_id \<Rightarrow> bool\<close>

text \<open>Below is the pseudocode:

\begin{minipage}[t]{7cm}
\begin{verbatim}
  Acquire:
 1  nod[i] := False
 2  wait[i] := True
 3  < prev[i] := opt_last queue ;
 4    queue := queue @ [i] >
 5  IF prev[i] != None THEN
 6    nod[ prev[i] ] := True
 7    WHILE wait[i] DO SKIP OD
 8  FI
\end{verbatim}
\end{minipage}
\begin{minipage}[t]{7cm}
\begin{verbatim}
  Release:
 1  aux_cas_result := False
 2  < IF opt_last queue = Some i THEN
 3     aux_cas_result := True
 4      queue := []
 5  FI >
 6  IF ! aux_cas_result THEN
 7    WHILE ! nod[i] DO SKIP DO
 8    < queue := tl queue ;
 9      wait[ hd queue ] := False >
10  FI
\end{verbatim}
\end{minipage}\<close>
(*
  Acquire:
 1  nod[i] := False
 2  wait[i] := True
 3  \<langle> prev[i] := opt_last queue ;
 4    queue := queue @ [i] \<rangle>
 5  IF prev[i] \<noteq> None THEN
 6    nod[ prev[i] ] := True
 7    WHILE wait[i] DO SKIP OD
 8  FI

  Release:
 1  aux_cas_result := False
 2  \<langle> IF opt_last queue = Some i THEN
 3     aux_cas_result := True
 4      queue := []
 5  FI \<rangle>
 6  IF \<not> aux_cas_result THEN
 7    WHILE \<not> nod[i] DO SKIP DO
 8    \<langle> queue := tl queue ;
 9      wait[ hd queue ] := False \<rangle>
10  FI
*)

text \<open>All other variables are initialised in the code, so they do not
need to be explicitly mentioned in the definition of the initial state.\<close>

definition mcs0_init :: \<open>mcs0_state set\<close> where
  \<open>mcs0_init \<equiv> \<lbrace> \<acute>queue = [] \<and> \<acute>prev = (\<lambda>i. None) \<rbrace>\<close>

text \<open>A useful notion that will be used multiple times later.\<close>

abbreviation pred_sat
  :: \<open>mcs0_state \<Rightarrow> thread_id \<Rightarrow> (thread_id \<Rightarrow> bool) \<Rightarrow> bool\<close> where
  \<open>pred_sat s i p \<equiv> \<forall> h. sublist [h,i] (queue s) \<longrightarrow> p h\<close>

(*==================================================================*)
subsection \<open>Invariant\<close>

text \<open>The main part of the invariant is @{text mcs0_inv_prev}.\<close>

definition mcs0_inv_prev :: \<open>mcs0_state set\<close> where
  \<open>mcs0_inv_prev \<equiv> \<lbrace> \<forall> i. \<acute>prev i \<noteq> Some i \<and>
    (i \<in> set \<acute>queue \<longrightarrow>
        (\<acute>prev i = None \<longrightarrow> at_head i \<acute>queue)
      \<and> (\<acute>prev i \<noteq> None \<longleftrightarrow> \<acute>wait i = (\<not> at_head i \<acute>queue))
      \<and> (\<acute>pred_sat i (\<lambda> h. \<acute>prev i = Some h))) \<rbrace>\<close>

text \<open>This definition contains three implication-clauses, which are
detailed below.

\begin{itemize}

\item
For every Thread @{text i} in the queue, if @{term \<open>prev i\<close>} is None,
then it must be the case that @{term i} joined the empty queue and was
already at the head.

In this case, the flag @{term \<open>wait i\<close>} is set to True on Line 2, but
the flag is not used later, as the body of the IF-block is not entered.

\item
For every Thread @{text i} in the queue, if @{term \<open>prev i\<close>} is
\emph{not} None, then whether @{term i} is at the head is inversely
equivalent to the value of the flag @{term \<open>wait i\<close>}.

\item
For every Thread @{text i} in the queue, if @{term i} is preceded by
another thread @{term j}, then @{term \<open>prev i\<close>} must be @{term \<open>Some j\<close>}.

\end{itemize}

Note that the value stored as @{term \<open>prev i\<close>} can become outdated.
Suppose the queue starts with @{term j} followed by @{term i}.
When the predecessor @{term j} leaves the queue and makes @{term i}
the head, the value @{term \<open>prev i\<close>} remains the former predecessor
@{term j}.

Hence, @{term i} being at the head does not imply that @{term \<open>prev i\<close>}
is None, and @{term \<open>prev i\<close>} being @{term \<open>Some j\<close>} does not imply that
@{term j} is predecessor of @{term i}. These mean that the converses of
the first and third implications do not hold.\<close>

text \<open>Furthermore, the clause @{text mcs0_inv_prev} implies the
following condition.\<close>

lemma mcs0_inv_wait_1:
  \<open>mcs0_inv_prev \<subseteq> \<lbrace> \<forall> i. i \<in> set \<acute>queue \<longrightarrow> \<not> \<acute>wait i \<longrightarrow> at_head i \<acute>queue \<rbrace>\<close>
  unfolding mcs0_inv_prev_def by fast

text \<open>We need another clause in the invariant that regulates the
variable @{text knows_succ}. Namely, the @{text knows_succ} of the
last thread in the queue should always be False, as the last thread
has no successor.\<close>

definition mcs0_inv_last :: \<open>mcs0_state set\<close> where
  \<open>mcs0_inv_last \<equiv> \<lbrace> \<acute>queue \<noteq> [] \<longrightarrow> \<not> \<acute>knows_succ (last \<acute>queue) \<rbrace>\<close>

text \<open>The queue itself should satisfy the invariant of the Abstract
Queue Lock.\<close>

definition mcs0_inv_queue :: \<open>mcs0_state set\<close> where
  \<open>mcs0_inv_queue \<equiv> \<lbrace> distinct \<acute>queue \<and> set \<acute>queue \<subseteq> {..< NumThreads } \<rbrace>\<close>

text \<open>Finally, the overall invariant is the intersection of the three
clauses above.\<close>

definition \<open>mcs0_invar \<equiv> mcs0_inv_prev \<inter> mcs0_inv_last \<inter> mcs0_inv_queue\<close>

(*==================================================================*)
subsection \<open>Rely and Guarantee\<close>

definition mcs0_contract_locals_id :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_contract_locals_id i \<equiv> id(prev @ i) \<inter> id(aux_cas_result @ i)\<close>

definition mcs0_contract_queue :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_contract_queue i \<equiv> \<lbrace> queue_contract i \<ordmasculine>queue \<ordfeminine>queue \<rbrace>\<close>

text \<open>We specify a contract for the wait variable that ensures it cannot
transition from being True in the pre-state to being False in the
post-state. Under certain conditions, we have a stronger requirement that
wait does not change at all.\<close>

definition mcs0_contract_wait :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_contract_wait i \<equiv> \<lbrace> \<ordmasculine>wait i \<noteq> \<ordfeminine>wait i \<longrightarrow> i \<in> set \<ordmasculine>queue
    \<and> i \<noteq> hd \<ordmasculine>queue \<and> i = hd \<ordfeminine>queue
    \<and> \<ordmasculine>wait i \<and> \<not> \<ordfeminine>wait i \<rbrace>\<close>

(*------------------------------------------------------------------*)
text \<open>Meanwhile, the rely and guarantee related to @{text knows_succ}
are defined separately, as the specific interference on this variable
cannot be captured by the notions of contracts and @{text for_others}.

Recall that @{term \<open>knows_succ i\<close>} is True when Thread @{text i} knows
the identity of its successor in the queue. Thus the rely-relation
states that @{term \<open>knows_succ i\<close>} should not be changed unless Thread
@{text i} is in the queue and is not the last element, and that when
@{term \<open>knows_succ i\<close>} is changed, it can only be changed from False
to True, though not necessarily immediately.\<close>

definition mcs0_rely_knows_succ :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_rely_knows_succ i \<equiv> \<lbrace> \<ordmasculine>knows_succ i \<noteq> \<ordfeminine>knows_succ i \<longrightarrow>
     i \<in> set \<ordfeminine>queue \<and> last \<ordfeminine>queue \<noteq> i \<and> \<not> \<ordmasculine>knows_succ i \<rbrace>\<close>

text \<open>We also need a rely-relation that forbids the head from
leaving the queue when its @{text knows_succ} is not yet set to True.\<close>

definition mcs0_rely_head :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_rely_head i \<equiv> \<lbrace> \<ordmasculine>pred_sat i (\<lambda> h.
    \<not> \<ordmasculine>knows_succ h \<longrightarrow> sublist [h,i] \<ordfeminine>queue) \<rbrace>\<close>

text \<open>Furthermore, the @{text knows_succ} of a thread's predecessor
cannot be changed by other threads.\<close>

definition mcs0_rely_prev :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_rely_prev i \<equiv> \<lbrace> \<forall> h. sublist [h,i] \<ordmasculine>queue \<longrightarrow> \<ordmasculine>knows_succ h = \<ordfeminine>knows_succ h \<rbrace>\<close>

(*------------------------------------------------------------------*)
text \<open>Note that we cannot state that @{term \<open>knows_succ i\<close>} is changed
by the successor of Thread @{text i}, because the essence of the
rely-relation is to abstract the identities of the other threads into
the notion of the \emph{environment}. Nevertheless, the precise
identities related to predecessors and successors can be captured in
the guarantee-relation, defined below.\<close>

definition mcs0_guar_knows_succ :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_guar_knows_succ i \<equiv> \<lbrace>
    (\<ordmasculine>knows_succ i \<noteq> \<ordfeminine>knows_succ i \<longrightarrow> i \<notin> set \<ordmasculine>queue \<and> \<not> \<ordfeminine>knows_succ i) \<and>
    (\<forall> h. h \<noteq> i \<longrightarrow> \<ordfeminine>knows_succ h \<noteq> \<ordmasculine>knows_succ h \<longrightarrow>
      \<not> \<ordmasculine>knows_succ h \<and> \<ordfeminine>knows_succ h \<and>
      \<ordmasculine>prev i = Some h \<and> sublist [h,i] \<ordmasculine>queue) \<rbrace>\<close>

text \<open>The clauses of the guarantee above are as follows:

\begin{itemize}

\item
Thread @{text i} can change its own @{term \<open>nod i\<close>} to False when it
executes its first line of @{text acquire}.

\item
As for a different thread @{text h}, Thread @{text i} can only change
@{term \<open>nod h\<close>} to True when executing Line 6 of @{text acquire},
provided that:

  \begin{enumerate}
    \item @{text i} and @{text h} are different,
    \item @{text i} is in the queue, and
    \item @{text i} is the successor of @{text h}.
  \end{enumerate}

\end{itemize}\<close>

text \<open>We also need a guarantee-relation that restrict the head from
leaving the queue when its @{text knows_succ} is not yet set to True,
which mirrors @{text mcs0_rely_head}.\<close>

definition mcs0_guar_head :: \<open>thread_id \<Rightarrow> mcs0_state rel\<close> where
  \<open>mcs0_guar_head i \<equiv> \<lbrace> \<forall> j. sublist [i,j] \<ordmasculine>queue
    \<longrightarrow> \<not> \<ordmasculine>knows_succ i \<longrightarrow> sublist [i,j] \<ordfeminine>queue \<rbrace>\<close>

(*------------------------------------------------------------------*)
text \<open>Finally, the combined rely and guarantee are defined below.\<close>

definition \<open>mcs0_rely i \<equiv>
  mcs0_contract_locals_id i \<inter>
  mcs0_contract_queue i \<inter>
  mcs0_contract_wait i \<inter>
  mcs0_rely_knows_succ i \<inter>
  mcs0_rely_prev i \<inter>
  mcs0_rely_head i\<close>

definition \<open>mcs0_guar i \<equiv>
  for_others mcs0_contract_locals_id i \<inter>
  for_others mcs0_contract_queue i \<inter>
  for_others mcs0_contract_wait i \<inter>
  mcs0_guar_knows_succ i \<inter>
  mcs0_guar_head i\<close>

lemmas defs[simp] =
  mcs0_inv_prev_def
  mcs0_inv_last_def
  mcs0_inv_queue_def
  mcs0_invar_def
  mcs0_contract_locals_id_def
  mcs0_contract_queue_def
  mcs0_contract_wait_def
  mcs0_rely_head_def
  mcs0_rely_knows_succ_def
  mcs0_rely_prev_def
  mcs0_guar_head_def
  mcs0_guar_knows_succ_def
  mcs0_rely_def
  mcs0_guar_def

lemma mcs0_invar_subgoals:
  assumes \<open>s \<in> mcs0_inv_prev\<close>
      and \<open>s \<in> mcs0_inv_last\<close>
      and \<open>s \<in> mcs0_inv_queue\<close>
    shows \<open>s \<in> mcs0_invar\<close>
  using assms by fastforce

method method_mcs0_invar =
  rule mcs0_invar_subgoals,
  goal_cases inv_prev inv_knows_succ inv_queue

lemma mcs0_guar_subgoals:
  assumes \<open>ss \<in> for_others mcs0_contract_locals_id i\<close>
      and \<open>ss \<in> for_others mcs0_contract_queue i\<close>
      and \<open>ss \<in> for_others mcs0_contract_wait i\<close>
      and \<open>ss \<in> mcs0_guar_knows_succ i\<close>
      and \<open>ss \<in> mcs0_guar_head i\<close>
    shows \<open>ss \<in> mcs0_guar i\<close>
  using assms by auto

method method_mcs0_estguar =
  rule mcs0_guar_subgoals,
  goal_cases locals queue wait knows_succ hd_knows_succ

(*==================================================================*)
subsection \<open>Stability Lemmas\<close>

subsubsection \<open>General Utilities\<close>

lemma stable_sub_rel:
  \<open>\<lbrakk> stable S R2 ; R1 \<subseteq> R2 \<rbrakk> \<Longrightarrow> stable S R1\<close>
  by fastforce

text \<open>The lemma above assures us that the stability lemmas will not be
affected if we add new clauses to the rely-relation.\<close>

lemma stable_intersection:
  \<open>\<lbrakk> stable S1 R1 ; stable S1 R2 ; stable S2 R1 ; stable S2 R2 \<rbrakk>
  \<Longrightarrow> stable (S1 \<inter> S2) (R1 \<inter> R2)\<close>
  unfolding stable_def
  by blast

lemma stable_intersection_set:
  \<open>\<lbrakk> stable S1 R ; stable S2 R \<rbrakk> \<Longrightarrow> stable (S1 \<inter> S2) R\<close>
  by fastforce

lemma intersection_distrib:
  \<open>S1 \<inter> S2 \<inter> I = (S1 \<inter> I) \<inter> (S2 \<inter> I)\<close>
  by fastforce

lemma stable_intersection_set_invar:
  \<open>\<lbrakk> stable (S1 \<inter> I) R ; stable (S2 \<inter> I) R \<rbrakk> \<Longrightarrow> stable (S1 \<inter> S2 \<inter> I) R\<close>
  apply (subst intersection_distrib)
  by (simp only: stable_intersection_set)

lemma stable_pred_rel:
  \<open>stable I {(s,s'). s \<in> I \<longrightarrow> s' \<in> I}\<close>
  by simp

(*------------------------------------------------------------------*)
subsubsection \<open>MCS Utilities\<close>

abbreviation mcs0_stable :: \<open>thread_id \<Rightarrow> mcs0_state set \<Rightarrow> bool\<close> where
  \<open>mcs0_stable i S \<equiv> stable (S \<inter> mcs0_invar)
                            (lift_rely mcs0_invar (mcs0_rely i))\<close>

lemma stable_mcs0_intersection:
  \<open>\<lbrakk> mcs0_stable i S1 ; mcs0_stable i S2 \<rbrakk> \<Longrightarrow> mcs0_stable i (S1 \<inter> S2)\<close>
  by (rule stable_intersection_set_invar)

lemma stable_mcs0_add_invar:
  \<open>stable S (lift_rely mcs0_invar (mcs0_rely i)) \<Longrightarrow> mcs0_stable i S\<close>
  unfolding stable_def lift_rely_def by blast

lemma local_var_stable:
  assumes \<open>stable S (mcs0_contract_locals_id i)\<close>
  shows \<open>mcs0_stable i S\<close>
  using assms
  by (clarsimp simp: stable_mcs0_add_invar stable_intersection_set)

method method_mcs0_local_stable = rule local_var_stable, auto

(*------------------------------------------------------------------*)
subsubsection \<open>MCS Stability Lemmas\<close>

lemma in_queue_stable:
  \<open>stable \<lbrace> i \<in> set \<acute>queue \<rbrace> (lift_rely mcs0_invar (mcs0_rely i))\<close>
  by force

lemma not_in_queue_stable:
  \<open>stable \<lbrace> i \<notin> set \<acute>queue \<rbrace> (lift_rely mcs0_invar (mcs0_rely i))\<close>
  by force

lemma at_head_stable':
  assumes \<open>s1 \<in> \<lbrace> at_head i \<acute>queue \<rbrace>\<close>
      and \<open>(s1, s2) \<in> lift_rely mcs0_invar (mcs0_rely i)\<close>
    shows \<open>s2 \<in> \<lbrace> at_head i \<acute>queue \<rbrace>\<close>
  using assms stable_at_head
  by auto

lemma at_head_stable:
  \<open>mcs0_stable i \<lbrace> at_head i \<acute>queue \<rbrace>\<close>
proof-
  have \<open>stable \<lbrace> at_head i \<acute>queue \<rbrace> (lift_rely mcs0_invar (mcs0_rely i))\<close>
    unfolding stable_def using at_head_stable' by blast
  thus ?thesis
    using lift_rely_def stable_mcs0_add_invar by presburger
qed

lemma prev_not_none_stable:
  \<open>mcs0_stable i \<lbrace> \<acute>prev i \<noteq> None \<rbrace>\<close>
  by method_mcs0_local_stable

lemma prev_is_none_stable:
  \<open>mcs0_stable i \<lbrace> \<acute>prev i = None \<rbrace>\<close>
  by method_mcs0_local_stable

lemma in_queue_prev_not_none_stable:
  \<open>mcs0_stable i \<lbrace> i \<in> set \<acute>queue \<and> \<acute>prev i \<noteq> None \<rbrace>\<close>
proof-
  from in_queue_stable prev_not_none_stable
  have \<open>stable (\<lbrace> i \<in> set \<acute>queue \<rbrace> \<inter> (\<lbrace>\<acute>prev i \<noteq> None \<rbrace> \<inter> mcs0_invar))
               (lift_rely mcs0_invar (mcs0_rely i))\<close>
    using stable_intersection_set by blast
  thus ?thesis
    by auto
qed

lemma in_queue_prev_is_none_stable:
  \<open>mcs0_stable i \<lbrace> i \<in> set \<acute>queue \<and> \<acute>prev i = None \<rbrace>\<close>
proof-
  from in_queue_stable prev_is_none_stable
  have \<open>stable (\<lbrace> i \<in> set \<acute>queue \<rbrace> \<inter> (\<lbrace>\<acute>prev i = None \<rbrace> \<inter> mcs0_invar))
               (lift_rely mcs0_invar (mcs0_rely i))\<close>
    using stable_intersection_set by blast
  thus ?thesis by auto
qed

lemma not_cas_stable:
  \<open>mcs0_stable i \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>\<close>
  by method_mcs0_local_stable

lemma at_head_not_cas_stable:
  \<open>mcs0_stable i \<lbrace> at_head i \<acute>queue \<and> \<not> \<acute>aux_cas_result i \<rbrace>\<close>
proof-
  from at_head_stable not_cas_stable
  have \<open>mcs0_stable i (\<lbrace> at_head i \<acute>queue \<rbrace> \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>)\<close>
    using stable_mcs0_intersection by blast
  thus ?thesis by (simp only: Collect_conj_eq)
qed

lemma knows_succ_stable:
  \<open>stable \<lbrace> \<acute>knows_succ i \<rbrace> (lift_rely mcs0_invar (mcs0_rely i))\<close>
  by (simp add: inf_commute)

(*==================================================================*)
subsection \<open>Acquire\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>Initialisation\<close>

theorem mcs0_acq_ln1:
  \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }
    \<acute>knows_succ[i] := False
    { \<lbrace> i \<notin> set \<acute>queue \<and> \<not> \<acute>knows_succ i \<rbrace> }\<close>
  by (method_basic_inv; force)

abbreviation acq_post_init :: \<open>thread_id \<Rightarrow> mcs0_state set\<close> where
  \<open>acq_post_init i \<equiv> \<lbrace> i \<notin> set \<acute>queue \<and> \<not> \<acute>knows_succ i \<and> \<acute>wait i \<rbrace>\<close>

theorem mcs0_acq_ln2:
 \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { \<lbrace> i \<notin> set \<acute>queue \<and> \<not> \<acute>knows_succ i \<rbrace> }
    \<acute>wait[i] := True
    { acq_post_init i }\<close>
  by (method_basic_inv; force)

(*------------------------------------------------------------------*)
subsubsection \<open>Swap\<close>

abbreviation acq_post_swap :: \<open>thread_id \<Rightarrow> mcs0_state set\<close> where
  \<open>acq_post_swap i \<equiv> \<lbrace> i \<in> set \<acute>queue \<and> \<acute>wait i
    \<and> (\<acute>pred_sat i (\<lambda>h. \<not> \<acute>knows_succ h)) \<rbrace>\<close>

lemma acq_post_swap_stable:
  \<open>mcs0_stable i (acq_post_swap i)\<close>
proof-
  { fix s  assume assm_s:   \<open>s \<in> acq_post_swap i \<inter> mcs0_invar\<close>
    fix s' assume assm_rel: \<open>(s,s') \<in> lift_rely mcs0_invar (mcs0_rely i)\<close>
    have \<open>s' \<in> acq_post_swap i \<inter> mcs0_invar\<close>
    proof (standard, standard, intro conjI)
      show \<open>i \<in> set (queue s')\<close> using assm_s assm_rel by simp
    next
      show \<open>wait s' i\<close>
      \<comment> \<open>We now show that we always enter the else-clause
      of the conditional definition @{text mcs0_contract_wait}.\<close>
      proof (cases \<open>i = hd (queue s)\<close>)
        case True
        thus ?thesis using assm_s assm_rel by simp
      next
        case False
        \<comment> \<open>If there is another thread @{term j} ahead of @{term i},
        we shall show that @{term j} does not have the @{text knows_succ}.
        Then @{term i} cannot be the head of the queue in the post-state,
        which brings us into the else-clause of the contract.\<close>
        moreover have \<open>i \<in> set (queue s)\<close>
          using assm_s by blast
        ultimately have \<open>\<exists> h. sublist [h,i] (queue s)\<close>
          using in_queue_not_hd_pred_distinct assm_s
          unfolding mcs0_invar_def by fastforce
        then obtain h where \<open>sublist [h,i] (queue s)\<close>
          by blast
        hence \<open>sublist [h,i] (queue s')\<close>
          using assm_s assm_rel by simp
        moreover have \<open>distinct (queue s')\<close>
          using assm_s assm_rel by simp
        ultimately have \<open>i \<noteq> hd (queue s')\<close>
          using sublist_ij_j_not_hd by fast
        thus ?thesis using assm_s assm_rel by simp
      qed
    next
      { fix h assume ln0: \<open>sublist [h,i] (queue s')\<close>
        moreover have \<open>distinct (queue s) \<and> distinct (queue s')\<close>
          using assm_s assm_rel by simp
        moreover have \<open>queue_contract i (queue s) (queue s')\<close>
          using assm_rel by simp
        ultimately have ln1: \<open>sublist [h,i] (queue s)\<close>
          by (blast intro: queue_contract_preserves_sublist_pred)
        hence \<open>\<not> knows_succ s h\<close>
          using assm_s assm_rel by blast
        hence \<open>\<not> knows_succ s' h\<close>
          using ln1 assm_rel by simp }
      thus \<open>\<forall> h. sublist [h,i] (queue s') \<longrightarrow> \<not> knows_succ s' h\<close> by blast
    next
      show \<open>s' \<in> mcs0_invar\<close> using assm_s assm_rel by simp
    qed }
  thus ?thesis unfolding stable_def by blast
qed

lemma acq3_estinv:
  assumes assm_i: \<open>t < NumThreads\<close>
      and assm_pre: \<open>s \<in> acq_post_init t \<inter> mcs0_invar\<close>
      and assm_new: \<open>s' =
            ((\<lambda>s. s\<lparr>prev := (prev s)(t := opt_last (queue s))\<rparr>) \<circ>>
             (\<lambda>s. s\<lparr>queue := queue s @ [t]\<rparr>)) s\<close>
    shows \<open>s' \<in> mcs0_invar\<close>
proof method_mcs0_invar
  case inv_prev
  thus ?case unfolding mcs0_inv_prev_def
  proof (standard, standard, standard, goal_cases)
    case (1 i)
    thus ?case
      using assm_pre assm_new apply simp
      by (blast dest: opt_last_some)
  next
    case (2 i)
    { fix i assume a0: \<open>i \<in> set (queue s')\<close>
      hence \<open>i \<in> set (queue s) \<or> i = t\<close> (is \<open>?P \<or> ?Q\<close>)
        using assm_new by force
      hence \<open>(prev s' i = None \<longrightarrow> at_head i (queue s'))
          \<and> (prev s' i \<noteq> None \<longleftrightarrow> (wait s' i = (\<not> at_head i (queue s'))))
          \<and> (\<forall> j. sublist [j, i] (queue s') \<longrightarrow> prev s' i = Some j)\<close>
      proof (rule disjE[where P = ?P and Q = ?Q], goal_cases)
        case 1
        thus ?case
          using assm_pre assm_new apply simp
          by (auto simp: hd_append dest: sublist_ij_not_last)
      next
        case 2
        thus ?case
          using assm_pre assm_new apply simp
          by (auto simp: hd_append last_and_opt_last sublist_ij_opt_last)
      qed }
    thus ?case by presburger
  qed
next
  case inv_knows_succ
  thus ?case using assm_pre assm_new by simp
next
  case inv_queue
  thus ?case using assm_pre assm_new assm_i by simp
qed

lemma acq3_estpost:
  assumes \<open>s \<in> acq_post_init i \<inter> mcs0_invar\<close>
    shows \<open>((\<lambda>s. s\<lparr>prev := (prev s)(i := opt_last (queue s))\<rparr>) \<circ>>
            (\<lambda>s. s\<lparr>queue := queue s @ [i]\<rparr>)) s \<in> acq_post_swap i\<close>
      (is \<open>?s \<in> acq_post_swap i\<close>)
proof (standard, intro conjI)
  show \<open>\<forall> h. sublist [h,i] (queue ?s) \<longrightarrow> \<not> knows_succ ?s h\<close>
    using assms
    by (fastforce simp: opt_last_some_last dest: sublist_ij_opt_last)
qed (use assms in simp_all)

theorem mcs0_acq_ln3:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { acq_post_init i }
    Basic ((\<acute>prev[i] \<leftarrow> opt_last \<acute>queue) \<circ>>
           (\<acute>queue \<leftarrow> \<acute>queue @ [i]))
    { acq_post_swap i }\<close>
proof method_basic_inv
  case stab_post
  thus ?case using acq_post_swap_stable by blast
next
  case est_inv
  thus ?case using acq3_estinv assms by blast
next
  case est_post
  thus ?case using acq3_estpost by blast
next
  case est_guar
  thus ?case by (simp add: sublist_snoc)
qed fastforce+

(*------------------------------------------------------------------*)
subsubsection \<open>If-Block\<close>

abbreviation knows_succ_prev_assigned_true :: \<open>thread_id \<Rightarrow> mcs0_state \<Rightarrow> mcs0_state\<close> where
  \<open>knows_succ_prev_assigned_true i s
    \<equiv> s\<lparr> knows_succ := fun_upd_opt (knows_succ s) (prev s i) True \<rparr>\<close>

abbreviation acq_post_set_knows_succ :: \<open>thread_id \<Rightarrow> mcs0_state set\<close> where
  \<open>acq_post_set_knows_succ i \<equiv> \<lbrace> i \<in> set \<acute>queue \<and> \<acute>prev i \<noteq> None
    \<and> (\<forall> h. sublist [h,i] \<acute>queue \<longrightarrow> \<acute>knows_succ h) \<rbrace>\<close>

lemma acq_post_set_knows_succ_stable:
  assumes \<open>s \<in> acq_post_set_knows_succ i \<inter> mcs0_invar\<close>
      and \<open>(s,s') \<in> lift_rely mcs0_invar (mcs0_rely i)\<close>
    shows \<open>s' \<in> acq_post_set_knows_succ i \<inter> mcs0_invar\<close>
proof-
  have \<open>mcs0_stable i \<lbrace> i \<in> set \<acute>queue \<rbrace>\<close>
    using in_queue_stable stable_mcs0_add_invar by blast
  moreover have \<open>mcs0_stable i \<lbrace> \<acute>prev i \<noteq> None \<rbrace>\<close>
    using prev_not_none_stable stable_mcs0_add_invar by blast
  moreover have \<open>mcs0_stable i \<lbrace> \<forall> h. sublist [h,i] \<acute>queue \<longrightarrow> \<acute>knows_succ h \<rbrace>\<close>
  proof-
    { fix s s'
      assume a1: \<open>s \<in> \<lbrace> \<forall> h. sublist [h,i] \<acute>queue \<longrightarrow> \<acute>knows_succ h \<rbrace> \<inter> mcs0_invar\<close>
      assume a2: \<open>(s,s') \<in> lift_rely mcs0_invar (mcs0_rely i)\<close>
      have \<open>s' \<in> \<lbrace> \<forall> h. sublist [h,i] \<acute>queue \<longrightarrow> \<acute>knows_succ h \<rbrace> \<inter> mcs0_invar\<close>
      proof-
        { fix h assume a_new: \<open>sublist [h,i] (queue s')\<close>
          moreover have \<open>distinct (queue s) \<and> distinct (queue s')\<close>
            using a1 a2 by simp
          moreover have \<open>queue_contract i (queue s) (queue s')\<close>
            using a2 by simp
          ultimately have ln: \<open>sublist [h,i] (queue s)\<close>
            using queue_contract_preserves_sublist_pred by fast
          hence \<open>knows_succ s h\<close>
            using a1 by blast
          hence \<open>knows_succ s' h\<close>
            using a2 ln mcs0_rely_prev_def by simp }
        thus ?thesis using a1 a2 by simp
      qed }
    thus ?thesis unfolding stable_def by blast
  qed
  ultimately show ?thesis unfolding stable_def using assms by blast
qed

theorem mcs0_acq_ln5:
 \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { acq_post_swap i \<inter> \<lbrace> \<acute>prev i \<noteq> None \<rbrace> }
  Basic (knows_succ_prev_assigned_true i)
    { acq_post_set_knows_succ i }\<close>
proof method_basic_inv
  case stab_pre
  thus ?case
    using acq_post_swap_stable prev_not_none_stable stable_mcs0_intersection
    by blast
next
  case stab_post
  thus ?case
    using acq_post_set_knows_succ_stable unfolding stable_def
    by blast
next
  case id_guar
  thus ?case by force
next
  case est_inv
  thus ?case
    apply clarsimp
    apply (subgoal_tac \<open>i \<noteq> hd (queue s)\<close> \<open>last (queue s) = y\<close>)
      apply (frule (1) in_queue_not_hd_pred)
    by (auto simp: sublist_ij_i_not_last split: if_split_asm)
next
  case est_guar
  thus ?case
    apply clarsimp
    apply (subgoal_tac \<open>i \<noteq> hd (queue s)\<close>)
     apply (frule (1) in_queue_not_hd_pred)
    by auto
next
  case est_post
  show ?case
    using in_queue_not_hd_pred by force
qed

theorem mcs0_acq_ln6:
 \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { acq_post_set_knows_succ i }
  WHILE \<acute>wait i DO SKIP OD
    { \<lbrace> at_head i \<acute>queue \<rbrace> }\<close>
proof method_spinloop
  case stable_pre
  thus ?case
    using acq_post_set_knows_succ_stable unfolding stable_def by blast
next
  case stable_post
  thus ?case
    using at_head_stable by blast
qed auto

theorem mcs0_acq_ln7:
 \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { \<lbrace> i \<in> set \<acute>queue \<and> \<acute>prev i = None \<rbrace> }
  SKIP
    { \<lbrace> at_head i \<acute>queue \<rbrace> }\<close>
proof method_skip
  case stab_pre
  thus ?case
    using in_queue_prev_is_none_stable by blast
next
  case stab_post
  thus ?case
    using at_head_stable by blast
qed auto

(*==================================================================*)
subsection \<open>Release\<close>

(*------------------------------------------------------------------*)
subsubsection \<open>CAS\<close>

text \<open>At the start of Release, we can only be certain that the thread is
at the head of the queue. As for the other variables:

\begin{itemize}
  \item @{text knows_succ} can be either True or False,
        depending on the progress of the successor.
  \item @{text wait} can be either True or False,
        depending on whether the thread joined an empty queue or not.
  \item @{text prev} can be either None or Some,
        depending on whether the thread joined an empty queue or not.
\end{itemize}\<close>

theorem mcs0_rel_ln1:
 \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { \<lbrace> at_head i \<acute>queue \<rbrace> }
    \<acute>aux_cas_result[i] := False
    { \<lbrace> at_head i \<acute>queue \<and> \<acute>aux_cas_result i = False \<rbrace> }\<close>
proof method_basic
  case stable_pre
  thus ?case
    using at_head_stable by blast
next
  case stable_post
  thus ?case
    using at_head_not_cas_stable by presburger
qed auto

(*------------------------------------------------------------------*)
text \<open>We now move on to the CAS instruction, which is encoded as the
state-transformation function below.\<close>

abbreviation mcs0_cas :: \<open>thread_id \<Rightarrow> mcs0_state \<Rightarrow> mcs0_state\<close> where
  \<open>mcs0_cas i s \<equiv> (if opt_last (queue s) = Some i
    then ((\<acute>aux_cas_result[i] \<leftarrow> True) \<circ>> (\<acute>queue \<leftarrow> [])) s
    else s)\<close>

text \<open>Recall that the postcondition of @{text mcs0_rel_ln1} does not
involve @{text knows_succ}, @{text wait} or @{text prev}. There is not
sufficient information on the values of these variables.

Now, as the CAS instruction modifies none of these three variables,
its postcondition again cannot say anything about them.\<close>

abbreviation cas_post :: \<open>thread_id \<Rightarrow> mcs0_state set\<close> where
  \<open>cas_post i \<equiv> \<lbrace> (if \<acute>aux_cas_result i then i \<notin> set \<acute>queue
    else at_head i \<acute>queue \<and> (\<exists>j. sublist [i,j] \<acute>queue)) \<rbrace>\<close>

lemma cas_post_stable:
  \<open>stable (cas_post i \<inter> mcs0_invar) (lift_rely mcs0_invar (mcs0_rely i))\<close>
  (is \<open>stable ?Q ?R\<close>)
proof-
  { fix s1 assume a1: \<open>s1 \<in> ?Q\<close>
    fix s2 assume a2: \<open>(s1, s2) \<in> ?R\<close>
    from a2 have ln1: \<open>aux_cas_result s1 i = aux_cas_result s2 i\<close>
      by fastforce

    have \<open>s2 \<in> cas_post i\<close>
    proof (cases \<open>aux_cas_result s2 i\<close>)
      case True thus ?thesis using a1 a2 by auto
    next
      case False
      hence ln2: \<open>at_head i (queue s1) \<and> (\<exists>j. sublist [i,j] (queue s1))\<close>
        using a1 ln1 by auto
      from ln2 have ln3: \<open>at_head i (queue s2)\<close>
        using a2 stable_at_head by auto

      from ln2 obtain j where \<open>sublist [i,j] (queue s1)\<close>
        by blast
      hence \<open>\<exists> ps ss. queue s1 = ps @ i # j # ss\<close>
        by (auto simp: sublist_ij_explicit dest: sym)
      then obtain ps ss where \<open>queue s1 = ps @ i # j # ss\<close>
        by blast
      moreover have \<open>queue_contract i (queue s1) (queue s2)\<close>
        using a2 by simp
      moreover have \<open>distinct (queue s1) \<and> distinct (queue s2)\<close>
        using a1 a2 by simp
      ultimately have \<open>\<exists> xs ys. queue s2 = xs @ i # j # ys\<close>
        using sublist_ij_contract_explicit by fast
      hence \<open>sublist [i,j] (queue s2)\<close>
        using sublist_ij_explicit by force
      thus ?thesis using False ln2 ln3 by auto
    qed

    moreover have \<open>s2 \<in> mcs0_invar\<close>
      using a1 a2 by simp
    ultimately have \<open>s2 \<in> ?Q\<close>
      by blast }
  thus ?thesis unfolding stable_def by blast
qed

theorem mcs0_rel_cas:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { \<lbrace> at_head i \<acute>queue \<and> \<acute>aux_cas_result i = False \<rbrace> }
    Basic (mcs0_cas i)
    { cas_post i }\<close>
 (is \<open>rely: ?R  guar: ?G  inv: ?I  code: { ?P } ?C { ?Q }\<close>)
proof method_basic_inv
  case stab_pre
  thus ?case using at_head_not_cas_stable by presburger
next
  case stab_post
  thus ?case using cas_post_stable by blast
next
  case est_guar
  thus ?case
  proof (standard, standard, method_mcs0_estguar)
    case (queue s)
    thus ?case
    proof (cases \<open>opt_last (queue s) = Some i\<close>)
      case True
      hence \<open>queue s = [i]\<close>
        using assms queue opt_last_at_head[OF True]
        by fastforce
      thus ?thesis
        by fastforce
    next
      case False
      thus ?thesis by fastforce
    qed
  next
    case (hd_knows_succ s)
    thus ?case
      by (auto simp: opt_last_some_last dest: sublist_ij_i_not_last)
  qed (auto simp: opt_last_at_head_j)
next
  case est_post
  thus ?case
    by (simp add: opt_last_not_none)
qed auto

(*------------------------------------------------------------------*)
subsubsection \<open>Spin and Update\<close>

theorem mcs0_rel_while:
 \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { cas_post i \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace> }
    WHILE \<not> \<acute>knows_succ i DO SKIP OD
    { cas_post i \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace> \<inter> \<lbrace> \<acute>knows_succ i \<rbrace> }\<close>
proof method_spinloop
  case stable_pre
  thus ?case
    using cas_post_stable not_cas_stable stable_intersection_set_invar
    by blast
next
  case stable_post
  have \<open>mcs0_stable i (cas_post i)\<close>
    using cas_post_stable by blast
  moreover have \<open>mcs0_stable i \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>\<close>
    by simp
  moreover have \<open>mcs0_stable i \<lbrace> \<acute>knows_succ i \<rbrace>\<close>
    using knows_succ_stable stable_mcs0_add_invar by fast
  ultimately show ?case
    using stable_intersection_set_invar by blast
qed fastforce+

lemma update_flag_estinv:
  assumes \<open>i < NumThreads\<close>
      and \<open>s \<in> cas_post i \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace> \<inter> \<lbrace> \<acute>knows_succ i \<rbrace> \<inter> mcs0_invar\<close>
    shows \<open>((\<lambda>s. s\<lparr>queue := tl (queue s)\<rparr>) \<circ>>
            (\<lambda>s. s\<lparr>wait := (wait s)(hd (queue s) := False)\<rparr>)) s
          \<in> mcs0_invar\<close>
      (is \<open>?s \<in> mcs0_invar\<close>)
proof method_mcs0_invar
  case inv_queue
  thus ?case
    apply standard
     using assms apply (auto simp: distinct_tl)[1]
    using assms by (cases \<open>queue s\<close>) auto
next
  case inv_prev
  thus ?case
  proof-
    have ln1: \<open>at_head i (queue s) \<and> distinct (queue s)\<close>
      using assms by simp
    have ln2: \<open>queue ?s = tl (queue s)\<close>
      using assms by simp
    have ln3: \<open>i \<notin> set (queue ?s)\<close>
      using ln1 ln2 at_head_tl by fastforce
    have ln4: \<open>s \<in> mcs0_inv_prev\<close>
      using assms unfolding mcs0_invar_def by blast
    { fix i assume assm_i: \<open>i \<in> set (queue ?s)\<close>
      hence ln5: \<open>i \<in> set (queue s) \<and> \<not> at_head i (queue s)\<close>
        using ln1 ln2 by (cases \<open>queue s\<close>) auto
      hence ln6: \<open>prev s i \<noteq> None\<close>
        using ln4 by force
      hence ln7: \<open>prev ?s i \<noteq> None\<close>
        using assms by simp
      hence \<open>prev ?s i = None \<longrightarrow> at_head i (queue ?s)\<close>
        (is ?A) by blast
      moreover (*--------------------------------------*)
      have \<open>wait s i = (\<not> at_head i (queue s))\<close>
        using ln4 ln5 ln6 by simp
      hence ln8: \<open>wait s i\<close>
        using ln5 by fastforce
      have ln9: \<open>\<not> at_head i (queue ?s) \<longrightarrow> wait ?s i = wait s i\<close>
        using assms assm_i by auto
      have \<open>at_head i (queue ?s) \<longrightarrow> wait ?s i = False\<close>
        using assms by auto
      hence \<open>wait ?s i = (\<not> at_head i (queue ?s))\<close>
        using ln8 ln9 by blast
      hence \<open>prev ?s i \<noteq> None \<longleftrightarrow> wait ?s i = (\<not> at_head i (queue ?s))\<close>
        (is ?B) using ln7 by blast
      moreover (*--------------------------------------*)
      from ln2 have \<open>\<forall> h. sublist [h,i] (queue ?s) \<longrightarrow> sublist [h,i] (queue s)\<close>
        using sublist_order.order.trans by auto
      hence \<open>\<forall> h. sublist [h,i] (queue ?s) \<longrightarrow> prev ?s i = Some h\<close>
        (is ?C) using ln4 ln5 assms by force
      ultimately (*--------------------------------------*)
      have \<open>?A \<and> ?B \<and> ?C\<close> by blast }
    moreover have \<open>\<forall> i. prev ?s i \<noteq> Some i\<close>
      using assms ln4 by simp
    ultimately show ?thesis by simp
  qed
next
  case inv_knows_succ
  thus ?case
    apply clarsimp
    using assms by (simp add: last_tl)
qed

lemma update_flag_estguar:
  assumes \<open>i < NumThreads\<close>
      and \<open>s \<in> cas_post i \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace> \<inter> \<lbrace> \<acute>knows_succ i \<rbrace> \<inter> mcs0_invar\<close>
    shows \<open>(s, ((\<lambda>s. s\<lparr>queue := tl (queue s)\<rparr>) \<circ>>
                (\<lambda>s. s\<lparr>wait := (wait s)(hd (queue s) := False)\<rparr>)) s)
          \<in> mcs0_guar i\<close>
      (is \<open>(s, ?s) \<in> ?G\<close>)
proof method_mcs0_estguar
  case wait
  have ln_wait_changed: \<open>wait ?s (hd (tl (queue s))) = False\<close>
    by simp
  have ln_wait_unchanged: \<open>\<forall> j. j \<noteq> hd (tl (queue s)) \<longrightarrow> wait s j = wait ?s j\<close>
    by simp
  have queue_post: \<open>queue ?s = tl (queue s)\<close>
    by simp
  (*--------------------------------------------*)
  have ln_i: \<open>at_head i (queue s)\<close>
    using assms by simp
  have \<open>\<exists> j. sublist [i,j] (queue s)\<close>
    using assms by simp
  then obtain elem2 where elem2: \<open>sublist [i,elem2] (queue s)\<close>
    by blast
  hence elem2_1: \<open>elem2 \<in> set (queue s)\<close>
    by (force dest: set_mono_sublist)
  have elem2_2: \<open>elem2 = hd (tl (queue s))\<close>
    using sublist_ij_hd_tl[OF _ elem2 ln_i] assms by simp
  have elem2_3: \<open>elem2 \<noteq> hd (queue s)\<close>
    using sublist_ij_j_not_hd[OF _ elem2] assms by simp
  thus ?case
  proof-
    { fix j assume j_neq_i: \<open>j \<noteq> i\<close>
      have \<open>(s, ?s) \<in> mcs0_contract_wait j\<close>
      proof (cases \<open>j = elem2\<close>) \<comment> \<open>that is, @{text \<open>queue s = i # j # xs\<close>}\<close>
        case True \<comment> \<open>need to show that @{text \<open>wait j\<close>} is changed\<close>
        have ln0: \<open>j = hd (tl (queue s))\<close>
          using True elem2_2 by blast
        have ln1: \<open>j \<in> set (queue s)\<close>
          using True elem2_1 by blast
        have \<open>wait s j \<and> \<not> wait ?s j\<close> (is \<open>?A \<and> ?B\<close>)
          using ln0 ln1 assms ln_i j_neq_i mcs0_inv_wait_1 ln_wait_changed by auto
        moreover
        have \<open>j \<in> set (queue s) \<and> j \<noteq> hd (queue s) \<and> j = hd (queue ?s)\<close>
         (is \<open>?A \<and> ?B \<and> ?C\<close>)
        proof-
          have ?B using elem2_3 True by simp
          moreover
          have ?C using ln0 queue_post by presburger
          ultimately
          show ?thesis using ln1 by blast
        qed
        ultimately show ?thesis by force
      next
        case False \<comment> \<open>that is, @{text \<open>queue s = i # elem2 # xs \<and> j \<noteq> i \<noteq> elem2\<close>}\<close>
        thus ?thesis using elem2_2 by simp
      qed }
    thus ?thesis by blast
  qed
next (*-----------------------------------------*)
  case queue
  thus ?case
  proof-
    { fix j assume \<open>i \<noteq> j\<close>
      hence \<open>\<not> at_head j (queue s)\<close>
        using assms by simp
      hence \<open>(s, ?s) \<in> mcs0_contract_queue j\<close>
        using queue_contract_tl by force }
    thus ?thesis by fast
  qed
next (*-----------------------------------------*)
  case hd_knows_succ
  thus ?case using assms by simp
qed auto

lemma update_flag_estpost:
  assumes \<open>s1 \<in> cas_post i \<inter> \<lbrace>\<not> \<acute>aux_cas_result i\<rbrace> \<inter> \<lbrace>\<acute>knows_succ i\<rbrace> \<inter> mcs0_invar\<close>
      and \<open>s2 = ((\<lambda>s. s\<lparr>queue := tl (queue s)\<rparr>) \<circ>>
                 (\<lambda>s. s\<lparr>wait := (wait s)(hd (queue s) := False)\<rparr>)) s1\<close>
    shows \<open>s2 \<in> \<lbrace> i \<notin> set \<acute>queue \<rbrace>\<close>
proof-
  have \<open>at_head i (queue s1) \<and> distinct (queue s1)\<close>
    using assms(1) by simp
  moreover have \<open>queue s2 = tl (queue s1)\<close>
    using assms(2) by simp
  ultimately have \<open>i \<notin> set (queue s2)\<close>
    using at_head_tl by fastforce
  thus ?thesis by fastforce
qed

theorem mcs0_rel_update_flag:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { cas_post i \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace> \<inter> \<lbrace> \<acute>knows_succ i \<rbrace> }
  Basic ((\<acute>queue \<leftarrow> tl \<acute>queue) \<circ>>
         (\<acute>wait[hd \<acute>queue] \<leftarrow> False))
    { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }\<close>
proof method_basic_inv
  case stab_pre \<comment> \<open>copied from @{theory_text stable_post} of @{theory_text mcs0_rel_while}\<close>
  have \<open>mcs0_stable i (cas_post i)\<close>
    using cas_post_stable by blast
  moreover have \<open>mcs0_stable i \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace>\<close>
    by simp
  moreover have \<open>mcs0_stable i \<lbrace> \<acute>knows_succ i \<rbrace>\<close>
    using knows_succ_stable stable_mcs0_add_invar by fast
  ultimately show ?case
    using stable_intersection_set_invar by blast
next
  case est_inv show ?case using assms update_flag_estinv by blast
next
  case est_guar show ?case using assms update_flag_estguar by blast
next
  case est_post show ?case using update_flag_estpost by fastforce
qed fastforce+

theorem mcs0_rel_skip:
  \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
    { cas_post i \<inter> \<lbrace> \<acute>aux_cas_result i \<rbrace> }
  SKIP
    { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }\<close>
  by (method_skip; fastforce)

(*==================================================================*)
subsection \<open>Combined RG Theorems\<close>

method method_seq for m :: \<open>mcs0_state set\<close> =
  rule Seq[where mid = \<open>m \<inter> mcs0_invar\<close>], goal_cases

abbreviation \<open>code_acq i \<equiv>
  \<acute>knows_succ[i] := False ;;
  \<acute>wait[i] := True ;;
  Basic ((\<acute>prev[i] \<leftarrow> opt_last \<acute>queue) \<circ>>
         (\<acute>queue \<leftarrow> \<acute>queue @ [i])) ;;
  (IF \<acute>prev i \<noteq> None THEN
    Basic (knows_succ_prev_assigned_true i) ;;
    (WHILE \<acute>wait i DO SKIP OD)
  FI)\<close>

abbreviation \<open>code_rel i \<equiv>
  \<acute>aux_cas_result[i] := False ;;
  Basic (mcs0_cas i) ;;
  (IF \<not> \<acute>aux_cas_result i THEN
    (WHILE \<not> \<acute>knows_succ i DO SKIP OD) ;;
    Basic ((\<acute>queue \<leftarrow> tl \<acute>queue) \<circ>>
           (\<acute>wait[hd \<acute>queue] \<leftarrow> False))
  FI)\<close>

theorem mcs0_acq_overall:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
      { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }
    code_acq i
      { \<lbrace> at_head i \<acute>queue \<rbrace> }\<close>
proof (method_seq \<open>acq_post_swap i\<close>)
  case 1 show ?case
  proof (method_seq \<open>acq_post_init i\<close>)
    case 1 show ?case
      by (method_seq \<open>\<lbrace> i \<notin> set \<acute>queue \<and> \<not> \<acute>knows_succ i \<rbrace>\<close>; (fastforce intro!: mcs0_acq_ln1 mcs0_acq_ln2))
    case 2 show ?case using mcs0_acq_ln3 assms by fast
  qed
next
  case 2 show ?case
  proof method_cond
    case stab_pre show ?case using acq_post_swap_stable by fast
    case stab_post show ?case using at_head_stable by fast
    case then_br show ?case
    proof (method_seq \<open>acq_post_set_knows_succ i\<close>)
      case 1 show ?case using mcs0_acq_ln5 by (fastforce simp: Int_assoc inf_commute)
      case 2 show ?case using mcs0_acq_ln6 by fastforce
    qed
  qed auto
qed

theorem mcs0_rel_overall:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
      { \<lbrace> at_head i \<acute>queue \<rbrace> }
    code_rel i
      { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }\<close>
proof (method_seq \<open>cas_post i\<close>)
  case 1 show ?case
  proof (method_seq \<open>\<lbrace> at_head i \<acute>queue \<and> \<not> \<acute>aux_cas_result i \<rbrace>\<close>)
    case 1 show ?case using mcs0_rel_ln1 by fastforce
    case 2 show ?case using mcs0_rel_cas assms by fastforce
  qed
  case 2 show ?case
  proof method_cond
    case stab_pre show ?case using cas_post_stable by fast
    case then_br show ?case
    proof (method_seq \<open>cas_post i \<inter> \<lbrace> \<not> \<acute>aux_cas_result i \<rbrace> \<inter> \<lbrace> \<acute>knows_succ i \<rbrace>\<close>)
      case 1 show ?case using mcs0_rel_while by (simp add: Int_assoc inf_commute)
      case 2 show ?case using mcs0_rel_update_flag assms by fast
    qed
  qed auto
qed

theorem mcs0_local_loop:
  assumes \<open>i < NumThreads\<close>
  shows \<open>rely: mcs0_rely i  guar: mcs0_guar i  inv: mcs0_invar  code:
      { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }
    WHILE True DO (code_acq i ;; code_rel i) OD
      { \<lbrace> i \<notin> set \<acute>queue \<rbrace> }\<close>
proof method_loop
  case loop_body show ?case
  proof (method_seq \<open>\<lbrace> at_head i \<acute>queue \<rbrace>\<close>)
    case 1 show ?case using mcs0_acq_overall assms by force
    case 2 show ?case using mcs0_rel_overall assms by force
  qed
qed auto

(*==================================================================*)
subsection \<open>Global RG Theorems\<close>

lemma guar_implies_rely_inv_cond_lma_1:
  assumes assm_i_j:  \<open>i \<noteq> j\<close>
      and assm_guar: \<open>(s1, s2) \<in> mcs0_guar i\<close>
      and assm_inv:  \<open>s1 \<in> mcs0_invar \<and> s2 \<in> mcs0_invar\<close>
    shows \<open>(s1, s2) \<in> mcs0_rely j\<close>
  unfolding mcs0_rely_def
proof (intro IntI)
  show \<open>(s1, s2) \<in> mcs0_contract_wait j\<close>
    using assms by auto
next
  have g_knows_succ: \<open>(s1, s2) \<in> mcs0_guar_knows_succ i\<close>
    using assm_guar mcs0_guar_def by fast
  show \<open>(s1, s2) \<in> mcs0_rely_knows_succ j\<close>
  proof-
    { assume a: \<open>knows_succ s2 j \<noteq> knows_succ s1 j\<close>
      from a g_knows_succ have ln1: \<open>\<not> knows_succ s1 j \<and> knows_succ s2 j\<close>
        using assm_i_j mcs0_guar_knows_succ_def by force
      from a g_knows_succ have ln2: \<open>sublist [j,i] (queue s1)\<close>
        using assm_i_j mcs0_guar_knows_succ_def by force
      have \<open>sublist [j,i] (queue s2)\<close>
        apply (rule queue_contract_preserves_sublist_succ[where ?xs = \<open>queue s1\<close>])
          using assm_guar mcs0_guar_def assm_i_j mcs0_contract_queue_def apply simp
         using assm_inv mcs0_invar_def apply simp
        using ln2 by simp
      moreover have \<open>distinct (queue s2)\<close>
        using assm_inv assm_guar by force
      ultimately have \<open>j \<in> set (queue s2) \<and> last (queue s2) \<noteq> j\<close>
        using set_mono_sublist sublist_ij_i_not_last by fastforce
      hence \<open>j \<in> set (queue s2) \<and> last (queue s2) \<noteq> j \<and> \<not> knows_succ s1 j\<close>
        using ln1 by blast
    }
    thus ?thesis using mcs0_rely_knows_succ_def by auto
  qed
next
  show \<open>(s1, s2) \<in> mcs0_rely_prev j\<close>
  proof-
    { fix h assume a: \<open>sublist [h,j] (queue s1)\<close>
      have \<open>knows_succ s1 h = knows_succ s2 h\<close>
      proof (cases \<open>h = i\<close>)
        case True
        thus ?thesis
          using a assm_guar assm_inv
          by (force dest: set_mono_sublist)
      next
        case False
        have dist: \<open>distinct (queue s1)\<close>
          using assm_inv by simp
        have \<open>\<not> sublist [h,i] (queue s1)\<close>
          using sublist_ij_suffix_hd_j[OF dist a] sublist_ij_suffix_hd_j[OF dist, of h i]
                assm_i_j
          by auto
        moreover have \<open>(s1, s2) \<in> mcs0_guar_knows_succ i\<close>
          using assm_inv assm_guar mcs0_guar_def by fast
        ultimately show ?thesis
          using False by fastforce
      qed }
    thus ?thesis using mcs0_rely_prev_def by simp
  qed
next
  show \<open>(s1, s2) \<in> mcs0_rely_head j\<close>
  proof-
    { fix h assume a: \<open>sublist [h,j] (queue s1) \<and> \<not> knows_succ s1 h\<close>
      have \<open>sublist [h,j] (queue s2)\<close>
      proof (cases \<open>h = i\<close>)
        case True
        thus ?thesis
          using a assm_guar mcs0_guar_def mcs0_guar_head_def by auto
      next
        case False
        show ?thesis
          apply (rule queue_contract_preserves_sublist_succ[where ?xs = \<open>queue s1\<close>])
            using False assm_guar mcs0_guar_def mcs0_contract_queue_def apply force
           using assm_inv assm_guar mcs0_invar_def apply simp
          using a by simp
      qed }
    thus ?thesis using mcs0_rely_head_def by simp
  qed
qed (use assms in fastforce)+

lemma guar_implies_rely_inv_cond_lma:
  assumes assm_i_j:  \<open>i \<noteq> j\<close>
      and assm_guar: \<open>(s1, s2) \<in> lift_guar mcs0_invar (mcs0_guar i)\<close>
    shows \<open>(s1, s2) \<in> lift_rely mcs0_invar (mcs0_rely j)\<close>
proof-
  have ln1: \<open>s1 = s2 \<or> (s1 \<in> mcs0_invar \<and> s2 \<in> mcs0_invar \<and> (s1, s2) \<in> mcs0_guar i)\<close>
    using assm_guar lift_guar_def by blast
  moreover
  { assume a: \<open>s1 \<noteq> s2\<close>
    hence \<open>(s1, s2) \<in> mcs0_rely j\<close>
      using assms guar_implies_rely_inv_cond_lma_1 lift_guar_def by blast
    moreover have \<open>s1 \<in> mcs0_invar \<longrightarrow> s2 \<in> mcs0_invar\<close>
      using ln1 a by auto
    ultimately have ?thesis using lift_rely_def by blast }
  ultimately show ?thesis by force
qed

theorem mcs0_global:
  assumes \<open>0 < NumThreads\<close> shows
  \<open>global_init: mcs0_init  global_rely: Id
    \<parallel> i < NumThreads @
      { \<lbrace> i \<notin> set \<acute>queue \<rbrace>, mcs0_rely i }
    WHILE True DO (code_acq i ;; code_rel i) OD
      \<sslash> mcs0_invar
      { mcs0_guar i, \<lbrace> i \<notin> set \<acute>queue \<rbrace> }
  global_guar: UNIV global_post: \<lbrace> \<acute>queue = [] \<rbrace>\<close>
proof method_multi_parallel
  case post
  show ?case
  proof
    fix x
    assume x: \<open>x \<in> (\<Inter> i \<in> {i. i < NumThreads}. \<lbrace> i \<notin> set \<acute>queue \<rbrace> \<inter> mcs0_invar)\<close>
    have q: \<open>i \<notin> set (queue x)\<close> if \<open>i < NumThreads\<close> for i
      using x that by fastforce
    have \<open>x \<in> mcs0_inv_queue\<close>
      using assms x by fastforce
    thus \<open>x \<in> \<lbrace> \<acute>queue = [] \<rbrace>\<close>
      using assms by (auto simp: x intro: hd_in_set dest: q)
  qed
qed (fastforce simp: mcs0_init_def
               intro!: guar_implies_rely_inv_cond_lma[rotated]
               intro: mcs0_local_loop
     | force)+

(*==================================================================*)
end
