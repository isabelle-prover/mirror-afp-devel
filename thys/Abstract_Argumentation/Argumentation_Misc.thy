(* D. Fuenmayor and A. Steen, August 2021 *)
(* This file contains miscellaneous basic definitions used throughout the work. *)
theory Argumentation_Misc
  imports Main 
begin

section \<open>Sets, Orders, and Fixed Points\<close>

text \<open>We develop predicate-based sets, domain-relative orders, fixed points, and auxiliary existence
results.\<close>

(* Technical detail: default settings to use for model finder Nitpick (inherited by all downstream theories) *)
nitpick_params[assms=true, user_axioms=true, show_all, expect=genuine, format=2, atoms= a b c d]

declare [[syntax_ambiguity_warning = false]] 

(************** Basic set- and order-theoretical notions ******************)

text \<open>Predicate-based set operations carry a subscript p to distinguish them from
Isabelle/HOL's standard set notation. We use @{text "\<subset>\<^sub>p"}, @{text "\<subseteq>\<^sub>p"},
@{text "\<union>\<^sub>p"}, and @{text "\<inter>\<^sub>p"} for proper inclusion, inclusion,
union, and intersection, respectively.\<close>

text \<open>Sets and relations are represented by polymorphic predicates, that is, by their characteristic
functions. The type variable 'a denotes an arbitrary type.\<close>
(*sets as functions into a 2-element codomain *)
type_synonym 'a Set = \<open>'a \<Rightarrow> bool\<close> 
(*relations as curried 2-ary functions into a 2-element codomain *)
type_synonym 'a Rel = \<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close>

text \<open>We introduce set operations and abbreviations using only higher-order terms. Infix notation
provides familiar syntax for these operations.\<close>
abbreviation union::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> 'a Set\<close> (infixl "\<union>\<^sub>p" 53) where \<open>A \<union>\<^sub>p B \<equiv> \<lambda>x. (A x \<or> B x)\<close>
abbreviation inter::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> 'a Set\<close> (infixl "\<inter>\<^sub>p" 54) where \<open>A \<inter>\<^sub>p B \<equiv> \<lambda>x. (A x \<and> B x)\<close>
abbreviation compl::\<open>'a Set \<Rightarrow> 'a Set\<close> ("\<midarrow>_") where \<open>\<midarrow>A \<equiv> \<lambda>x. \<not>A x\<close>
abbreviation inclusion::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> bool\<close> (infix "\<subseteq>\<^sub>p" 52) where \<open>A \<subseteq>\<^sub>p B \<equiv> \<forall>x. (A x \<longrightarrow> B x)\<close>
abbreviation inclusion_rel::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> 'a Set \<Rightarrow> bool\<close> ("_\<subseteq>\<^sub>p\<^sup>__") where \<open>A \<subseteq>\<^sub>p\<^sup>U B \<equiv> \<forall>x. U x \<longrightarrow> (A x \<longrightarrow> B x)\<close>
abbreviation equ::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> bool\<close> (infix "\<approx>" 55) where \<open>A \<approx> B \<equiv> \<forall>x. (A x \<longleftrightarrow> B x)\<close>
abbreviation equ_rel::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> 'a Set \<Rightarrow> bool\<close> ("_\<approx>\<^sup>__") where \<open>A \<approx>\<^sup>U B \<equiv> \<forall>x. U x \<longrightarrow> (A x \<longleftrightarrow> B x)\<close>
abbreviation proper_inclusion::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow>bool\<close> (infix "\<subset>\<^sub>p" 52) where \<open>A \<subset>\<^sub>p B \<equiv> (A \<subseteq>\<^sub>p B) \<and> \<not>(A\<approx>B)\<close>
abbreviation proper_inclusion_rel::\<open>'a Set \<Rightarrow> 'a Set \<Rightarrow> 'a Set \<Rightarrow>bool\<close> ("_\<subset>\<^sub>p\<^sup>__") where \<open>A \<subset>\<^sub>p\<^sup>U B \<equiv> (A \<subseteq>\<^sub>p\<^sup>U B) \<and> \<not>(A \<approx>\<^sup>U B)\<close>
abbreviation set_cnstr0::\<open>'a Set\<close> ("\<lbrace>-\<rbrace>") where \<open>\<lbrace>-\<rbrace> \<equiv> \<lambda>x. False\<close>
abbreviation set_cnstr1::\<open>'a\<Rightarrow>'a Set\<close> ("\<lbrace>_\<rbrace>") where \<open>\<lbrace>a\<rbrace> \<equiv> \<lambda>x. x = a\<close>
abbreviation set_cnstr2::\<open>'a\<Rightarrow>'a\<Rightarrow>'a Set\<close> ("\<lbrace>_,_\<rbrace>") where \<open>\<lbrace>a,b\<rbrace> \<equiv> \<lambda>x. x = a \<or> x = b\<close>
abbreviation set_cnstr3::\<open>'a\<Rightarrow>'a\<Rightarrow>'a\<Rightarrow>'a Set\<close> ("\<lbrace>_,_,_\<rbrace>") where \<open>\<lbrace>a,b,c\<rbrace> \<equiv> \<lambda>x. x = a \<or> x = b \<or> x = c\<close>

(*Restricted quantifiers that take a 'domain' as additional parameter (interpreted as the predicate 'exists')*)
abbreviation mforall_rel::"('a\<Rightarrow>bool)\<Rightarrow>('a\<Rightarrow>bool)\<Rightarrow>bool" ("\<forall>\<^sup>_ _") where \<open>\<forall>\<^sup>U P \<equiv> \<forall>x. U x \<longrightarrow> (P x)\<close> 
abbreviation mexists_rel::"('a\<Rightarrow>bool)\<Rightarrow>('a\<Rightarrow>bool)\<Rightarrow>bool" ("\<exists>\<^sup>_ _") where \<open>\<exists>\<^sup>U P \<equiv> \<exists>x. U x  \<and>  (P x)\<close>
lemma relQuantifierDual: \<open>\<forall>\<^sup>A P \<longleftrightarrow> \<not>(\<exists>\<^sup>A (\<lambda>x. \<not>(P x)))\<close> by simp

lemma \<open>A \<subset>\<^sub>p\<^sup>U B \<longrightarrow> A \<subset>\<^sub>p B\<close> nitpick[expect=genuine] oops
lemma \<open>A \<subset>\<^sub>p B \<longrightarrow> A \<subset>\<^sub>p\<^sup>U B\<close> nitpick[expect=genuine] oops
lemma \<open>A \<subseteq>\<^sub>p\<^sup>U B \<longrightarrow> A \<subseteq>\<^sub>p B\<close> nitpick[expect=genuine] oops
lemma subs_rel: \<open>A \<subseteq>\<^sub>p B \<Longrightarrow> A \<subseteq>\<^sub>p\<^sup>U B\<close> by simp

(* and some generic notions for representing minimal and maximal (resp.least and greatest) sets wrt. set inclusion: *)
definition  \<open>minimal Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<and>  E(X)  \<subseteq>\<^sub>p E(Obj) \<longrightarrow> E(X) \<approx> E(Obj))\<close>
definition  \<open>maximal Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<and> E(Obj) \<subseteq>\<^sub>p  E(X)  \<longrightarrow> E(X) \<approx> E(Obj))\<close>
definition    \<open>least Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<longrightarrow> E(Obj) \<subseteq>\<^sub>p E(X))\<close>
definition \<open>greatest Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<longrightarrow>  E(X)  \<subseteq>\<^sub>p E(Obj))\<close>

definition minimal_rel ("minimal\<^sup>_ _ _ _") 
  where \<open>minimal\<^sup>U Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<and> (E X) \<subseteq>\<^sub>p\<^sup>U (E Obj) \<longrightarrow> (E X) \<approx>\<^sup>U (E Obj))\<close>
definition maximal_rel ("maximal\<^sup>_ _ _ _") 
  where \<open>maximal\<^sup>U Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<and> (E Obj) \<subseteq>\<^sub>p\<^sup>U (E X) \<longrightarrow> (E X) \<approx>\<^sup>U (E Obj))\<close>
definition least_rel ("least\<^sup>_ _ _ _") 
  where \<open>least\<^sup>U Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<longrightarrow> (E Obj) \<subseteq>\<^sub>p\<^sup>U (E X))\<close>
definition greatest_rel ("greatest\<^sup>_ _ _ _")
  where \<open>greatest\<^sup>U Prop Obj E \<equiv> Prop Obj \<and> (\<forall>X. Prop X \<longrightarrow> (E X) \<subseteq>\<^sub>p\<^sup>U (E Obj))\<close>

text \<open>Least sets are minimal, and greatest sets are maximal. Neither converse holds in general.\<close>
lemma leastMin: \<open>least Prop Obj E \<longrightarrow>  minimal Prop Obj E\<close> unfolding least_def minimal_def by blast
lemma leastMin_rel: \<open>least\<^sup>U Prop Obj E \<longrightarrow>  minimal\<^sup>U Prop Obj E\<close> unfolding least_rel_def minimal_rel_def by blast
lemma greatestMax: \<open>greatest Prop Obj E \<longrightarrow>  maximal Prop Obj E\<close> unfolding greatest_def maximal_def by blast
lemma greatestMax_rel: \<open>greatest\<^sup>U Prop Obj E \<longrightarrow>  maximal\<^sup>U Prop Obj E\<close> unfolding greatest_rel_def maximal_rel_def by blast
lemma  \<open>minimal Prop Obj E \<longrightarrow>  least Prop Obj E\<close> nitpick[expect=genuine] oops (* countermodel found *)
lemma  \<open>minimal\<^sup>U Prop Obj E \<longrightarrow> least\<^sup>U Prop Obj E\<close> nitpick[expect=genuine] oops (* countermodel found *)
lemma  \<open>maximal Prop Obj E \<longrightarrow> greatest Prop Obj E\<close> nitpick[expect=genuine] oops (* countermodel found *)
lemma  \<open>maximal\<^sup>U Prop Obj E \<longrightarrow> greatest\<^sup>U Prop Obj E\<close> nitpick[expect=genuine] oops (* countermodel found *)

lemma \<open>minimal Prop Obj E \<longrightarrow> minimal\<^sup>U Prop Obj E\<close> nitpick[expect=genuine] oops
lemma \<open>minimal\<^sup>U Prop Obj E \<longrightarrow> minimal Prop Obj E\<close> nitpick[expect=genuine] oops
lemma \<open>maximal Prop Obj E \<longrightarrow> maximal\<^sup>U Prop Obj E\<close> nitpick[expect=genuine] oops
lemma \<open>maximal\<^sup>U Prop Obj E \<longrightarrow> maximal Prop Obj E\<close> nitpick[expect=genuine] oops
lemma least_rel_impl:    \<open>least Prop Obj E \<longrightarrow> least\<^sup>U Prop Obj E\<close> by (simp add: least_def least_rel_def)
lemma greatest_rel_impl: \<open>greatest Prop Obj E \<longrightarrow> greatest\<^sup>U Prop Obj E\<close> by (simp add: greatest_def greatest_rel_def)

text \<open>Least and greatest elements are unique with respect to their images under E.\<close>
lemma leastUnique:      \<open>least Prop A E \<and> least Prop B E \<longrightarrow> E(A) \<approx> E(B)\<close> by (metis least_def)
lemma leastUnique_rel: \<open>least\<^sup>U Prop A E \<and> least\<^sup>U Prop B E \<longrightarrow> E(A) \<approx>\<^sup>U E(B)\<close> by (metis least_rel_def)
lemma greatestUnique:      \<open>greatest Prop A E \<and> greatest Prop B E \<longrightarrow> E(A) \<approx> E(B)\<close> by (metis greatest_def)
lemma greatestUnique_rel: \<open>greatest\<^sup>U Prop A E \<and> greatest\<^sup>U Prop B E \<longrightarrow> E(A) \<approx>\<^sup>U E(B)\<close> by (metis greatest_rel_def)

text \<open>If a least element exists, every minimal element is least. Dually, if a greatest element
exists, every maximal element is greatest.\<close>
lemma minLeastCollapse:      \<open>\<exists>A. least Prop A E \<Longrightarrow> \<forall>B. minimal Prop B E \<longrightarrow>  least Prop B E\<close> 
  by (smt (verit, best) least_def minimal_def)
lemma minLeastCollapse_rel: \<open>\<exists>A. least\<^sup>U Prop A E \<Longrightarrow> \<forall>B. minimal\<^sup>U Prop B E \<longrightarrow>  least\<^sup>U Prop B E\<close> 
  by (smt (verit, best) least_rel_def minimal_rel_def)
lemma maxGreatestCollapse:      \<open>\<exists>A. greatest Prop A E \<Longrightarrow> \<forall>B. maximal Prop B E \<longrightarrow>  greatest Prop B E\<close> 
  by (smt (verit, best) greatest_def maximal_def)
lemma maxGreatestCollapse_rel: \<open>\<exists>A. greatest\<^sup>U Prop A E \<Longrightarrow> \<forall>B. maximal\<^sup>U Prop B E \<longrightarrow>  greatest\<^sup>U Prop B E\<close> 
  by (smt (verit, best) greatest_rel_def maximal_rel_def)


text \<open>We establish existence results for least and greatest fixed points of monotone functions. We
first define arbitrary meets (infima) and joins (suprema).\<close>
definition infimum::  \<open>'a Set Set \<Rightarrow> 'a Set\<close> ("\<^bold>\<And>_") where \<open>\<^bold>\<And>S \<equiv> \<lambda>w. \<forall>X. S X \<longrightarrow> X w\<close>
definition supremum:: \<open>'a Set Set \<Rightarrow> 'a Set\<close> ("\<^bold>\<Or>_") where \<open>\<^bold>\<Or>S \<equiv> \<lambda>w. \<exists>X. S X  \<and>  X w\<close>

definition upper_bound ("UB") where \<open>UB S \<equiv> \<lambda>A. \<forall>X. S X \<longrightarrow> X \<subseteq>\<^sub>p A\<close>
definition upper_bound_rel ("UB\<^sup>_") where \<open>UB\<^sup>U S \<equiv> \<lambda>A. \<forall>X. S X \<longrightarrow> (X \<subseteq>\<^sub>p\<^sup>U A)\<close>
lemma ub_rel_impl: \<open>UB S x \<Longrightarrow> UB\<^sup>U S x\<close> by (simp add: upper_bound_def upper_bound_rel_def)

definition lower_bound ("LB") where \<open>LB S \<equiv> \<lambda>A. \<forall>X. S X \<longrightarrow> A \<subseteq>\<^sub>p X\<close>
definition lower_bound_rel ("LB\<^sup>_") where \<open>LB\<^sup>U S \<equiv> \<lambda>A. \<forall>X. S X \<longrightarrow> (A \<subseteq>\<^sub>p\<^sup>U X)\<close>
abbreviation \<open>is_supremum S U \<equiv> least (UB S) U id\<close>
abbreviation \<open>is_infimum  S L \<equiv> greatest (LB S) L id\<close>

text \<open>The corresponding lattice is complete.\<close>
lemma sup_char: \<open>is_supremum S \<^bold>\<Or>S\<close> unfolding supremum_def least_def upper_bound_def by auto
lemma inf_char: \<open>is_infimum S \<^bold>\<And>S\<close> unfolding infimum_def greatest_def lower_bound_def by auto

lemma sup_char_rel: \<open>is_supremum (S \<inter>\<^sub>p U) (\<^bold>\<Or>S \<inter>\<^sub>p U) \<close> by (simp add: sup_char)
lemma inf_char_rel: \<open>is_infimum (S \<inter>\<^sub>p U) (\<^bold>\<And>S \<inter>\<^sub>p U) \<close> by (simp add: inf_char)

text \<open>We define monotone functions.\<close>
definition \<open>MONO F \<equiv> \<forall>A B. A \<subseteq>\<^sub>p B \<longrightarrow> F A \<subseteq>\<^sub>p F B\<close>
definition MONO_rel ("MONO\<^sup>_") where \<open>MONO\<^sup>U F \<equiv> \<forall>A B. (A \<subseteq>\<^sub>p\<^sup>U B \<longrightarrow> F A \<subseteq>\<^sub>p\<^sup>U F B)\<close>

text \<open>For functions mapping sets of arguments to sets of arguments, we define the usual fixed-point
predicate.\<close>
definition fixpoint :: \<open>('a Set \<Rightarrow> 'a Set) \<Rightarrow> 'a Set \<Rightarrow> bool\<close> 
  where \<open>fixpoint \<phi> \<equiv> \<lambda>S. \<phi>(S) \<approx>  S\<close>
definition fixpoint_rel:: \<open>'a Set \<Rightarrow> ('a Set \<Rightarrow> 'a Set) \<Rightarrow> 'a Set \<Rightarrow> bool\<close> ("fixpoint\<^sup>_")
  where \<open>fixpoint\<^sup>U \<phi> \<equiv> \<lambda>S. \<phi>(S) \<approx>\<^sup>U S\<close>

lemma fp_prop1: \<open>fixpoint \<phi> S \<Longrightarrow> fixpoint\<^sup>U \<phi> S\<close> by (simp add: fixpoint_rel_def fixpoint_def)
lemma fp_prop2: \<open>\<forall>U. least\<^sup>U (\<lambda>S. fixpoint\<^sup>U F S) S id \<Longrightarrow> least (fixpoint F) S id\<close> unfolding fixpoint_rel_def fixpoint_def least_def least_rel_def by metis

text \<open>Least and greatest fixed points satisfy the corresponding fixed-point and extremality
conditions.\<close>
lemma    \<open>(least (fixpoint F) S id) = (fixpoint F S \<and> (\<forall>X. fixpoint F X \<longrightarrow> S \<subseteq>\<^sub>p X))\<close> by (simp add: least_def)
lemma \<open>(greatest (fixpoint F) S id) = (fixpoint F S \<and> (\<forall>X. fixpoint F X \<longrightarrow> X \<subseteq>\<^sub>p S))\<close> by (simp add: greatest_def)

text \<open>A weak form of the Knaster-Tarski theorem: Every monotone function on a powerset lattice has a
least fixed point and a greatest fixed point.\<close>
lemma wKTl': \<open>MONO F \<Longrightarrow> let S = \<^bold>\<And>(\<lambda>X. F X \<subseteq>\<^sub>p X) in (least (fixpoint F) S id)\<close>
  unfolding least_def fixpoint_def MONO_def by (smt (z3) eq_id_iff infimum_def)
lemma wKTg': \<open>MONO F \<Longrightarrow> let S = \<^bold>\<Or>(\<lambda>X. X \<subseteq>\<^sub>p F X) in (greatest (fixpoint F) S id)\<close>
  unfolding greatest_def fixpoint_def MONO_def by (smt (z3) eq_id_iff supremum_def)
lemma wKTl:  \<open>MONO F \<Longrightarrow> \<exists>S. least (fixpoint F) S id\<close> using wKTl' by auto
lemma wKTg:  \<open>MONO F \<Longrightarrow> \<exists>S. greatest (fixpoint F) S id\<close> using wKTg' by auto

lemma wKTl_rel': \<open>MONO\<^sup>U F \<Longrightarrow> let S = \<^bold>\<And>(\<lambda>X. F X \<subseteq>\<^sub>p\<^sup>U X) in (least (fixpoint\<^sup>U F) S id)\<close> 
  unfolding MONO_rel_def fixpoint_rel_def least_def by (smt (z3) eq_id_iff infimum_def)
lemma wKTg_rel': \<open>MONO\<^sup>U F \<Longrightarrow> let S = \<^bold>\<Or>(\<lambda>X. X \<subseteq>\<^sub>p\<^sup>U F X) in (greatest (fixpoint\<^sup>U F) S id)\<close>
  unfolding MONO_rel_def fixpoint_rel_def greatest_def by (smt (z3) eq_id_iff supremum_def)

lemma wKTl_rel: \<open>MONO\<^sup>U F \<Longrightarrow> \<exists>S. least (fixpoint\<^sup>U F) S id\<close> using wKTl_rel' by auto
lemma wKTl_relw: \<open>MONO\<^sup>U F \<Longrightarrow> \<exists>S. least\<^sup>U (fixpoint\<^sup>U F) S id\<close> using wKTl_rel by (metis least_rel_impl)
lemma wKTg_rel: \<open>MONO\<^sup>U F \<Longrightarrow> \<exists>S. greatest (fixpoint\<^sup>U F) S id\<close> using wKTg_rel' by auto
lemma wKTg_relw: \<open>MONO\<^sup>U F \<Longrightarrow> \<exists>S. greatest\<^sup>U (fixpoint\<^sup>U F) S id\<close> using wKTg_rel by (metis greatest_rel_impl)


text \<open>A set is directed if every pair of its elements has an upper bound in the set.\<close>
definition directed :: "'a Set Set \<Rightarrow> bool" 
  where "directed S \<equiv> \<forall>A B. S A \<and> S B \<longrightarrow> (\<exists>C. S C \<and> A \<subseteq>\<^sub>p C \<and> B \<subseteq>\<^sub>p C)"
definition directed_rel :: "'a Set \<Rightarrow> 'a Set Set \<Rightarrow> bool" ("directed\<^sup>_")
  where "directed\<^sup>U S \<equiv> \<forall>A B. S A \<and> S B \<longrightarrow> (\<exists>C. S C \<and> A \<subseteq>\<^sub>p\<^sup>U C \<and> B \<subseteq>\<^sub>p\<^sup>U C)"

text \<open>Every maximal element of a directed set is a greatest element.\<close>
lemma directedMaxGreatest: "directed A \<Longrightarrow> \<forall>B. maximal A B id \<longrightarrow>  greatest A B id"
  by (smt (verit, del_insts) directed_def greatest_def id_apply maximal_def)

text \<open>Chains are a special case of directed sets.\<close>
definition chain :: "'a Set Set \<Rightarrow> bool"
  where "chain C \<equiv> \<forall>A. \<forall>B. C A \<longrightarrow> C B \<longrightarrow> (A \<subseteq>\<^sub>p B \<or> B \<subseteq>\<^sub>p A)"
definition chain_rel :: "'a Set \<Rightarrow> 'a Set Set \<Rightarrow> bool" ("chain\<^sup>_")
  where "chain\<^sup>U C \<equiv> \<forall>A. \<forall>B. C A \<longrightarrow> C B \<longrightarrow> (A \<subseteq>\<^sub>p\<^sup>U B \<or> B \<subseteq>\<^sub>p\<^sup>U A)"
lemma chain_rel_impl: \<open>chain C \<Longrightarrow> chain\<^sup>U C\<close> by (metis (full_types) chain_rel_def Argumentation_Misc.chain_def)

lemma chainDirected: "chain S \<longrightarrow> directed S" by (smt (verit, ccfv_SIG) directed_def chain_def)
lemma chainDirected_rel: "chain\<^sup>U S \<longrightarrow> directed\<^sup>U S" by (smt (verit, best) chain_rel_def directed_rel_def)
lemma "directed S \<longrightarrow> chain S"  oops (* counterexample found, as expected*)
lemma "directed\<^sup>U S \<longrightarrow> chain\<^sup>U S"  oops (* counterexample found, as expected*)

text \<open>A is directed-complete, or a dcpo, if every directed subset has a supremum in A.\<close>
definition omegacomplete ("\<omega>-cpo _")    where "\<omega>-cpo A \<equiv> \<forall>C. C \<subseteq>\<^sub>p A \<and>  chain C  \<longrightarrow>  A(\<^bold>\<Or>C)"
definition omegacomplete_rel ("\<omega>-cpo\<^sup>_ _")    where "\<omega>-cpo\<^sup>U A \<equiv> \<forall>C. C \<subseteq>\<^sub>p A \<and>  chain\<^sup>U C  \<longrightarrow>  A(\<^bold>\<Or>C \<inter>\<^sub>p U)"
(* A is called \<omega>-complete (aka. \<omega>-cpo) if every subset that is a chain has a supremum in A*)
definition directedcomplete ("dcpo _") where "dcpo A \<equiv> \<forall>D. D \<subseteq>\<^sub>p A \<and> directed D \<longrightarrow> A(\<^bold>\<Or>D)"
definition directedcomplete_rel ("dcpo\<^sup>_ _") where "dcpo\<^sup>U A \<equiv> \<forall>D. D \<subseteq>\<^sub>p A \<and> directed\<^sup>U D \<longrightarrow> A(\<^bold>\<Or>D \<inter>\<^sub>p U)"

text \<open>Every dcpo is an @{text "\<omega>"}-cpo, but the converse does not hold.\<close>
lemma dcpo_\<omega>: "dcpo A \<longrightarrow> \<omega>-cpo A" by (simp add: chainDirected directedcomplete_def omegacomplete_def)
lemma dcpo_\<omega>_rel: "dcpo\<^sup>U A \<longrightarrow> \<omega>-cpo\<^sup>U A" by (simp add: chainDirected_rel directedcomplete_rel_def omegacomplete_rel_def)
lemma "\<omega>-cpo A \<longrightarrow> dcpo A" (*nitpick[expect=genuine]*) oops (* counterexamples are infinite*)
lemma "\<omega>-cpo\<^sup>U A \<longrightarrow> dcpo\<^sup>U A" (*nitpick[expect=genuine]*) oops (* counterexamples are infinite*)

definition allChainsHaveUB 
  where "allChainsHaveUB A \<equiv> \<forall>C. C \<subseteq>\<^sub>p A \<longrightarrow> chain C \<longrightarrow> (\<exists>X. A X \<and> UB C X)"
definition allChainsHaveUB_rel ("allChainsHaveUB\<^sup>_")
  where "allChainsHaveUB\<^sup>U A \<equiv> \<forall>C. C \<subseteq>\<^sub>p A \<and> chain\<^sup>U C \<longrightarrow> (\<exists>X. A X \<and> UB\<^sup>U C X)"

lemma omegaCompleteUB: "\<omega>-cpo A \<Longrightarrow> allChainsHaveUB A" by (smt (verit, best) chains_def allChainsHaveUB_def least_def omegacomplete_def sup_char)
lemma omegaCompleteUB_rel: "\<omega>-cpo\<^sup>U A \<Longrightarrow> allChainsHaveUB\<^sup>U A" by (smt (verit, best) allChainsHaveUB_rel_def omegacomplete_rel_def supremum_def upper_bound_rel_def)

lemma finite_minimal_rel:
  assumes fin: "finite {x. U x}" and nonempty: "\<exists>X. P X"
  shows "\<exists>X. minimal\<^sup>U P X E"
proof -
  let ?F = "{S. \<exists>X. P X \<and> S = {x. U x \<and> E X x}}"
  have "Set.subset_eq ?F (Pow {x. U x})" by auto
  hence "finite ?F" using fin finite_subset by blast
  moreover have "?F \<noteq> {}" using nonempty by blast
  ultimately obtain S where s: "S \<in> ?F" "\<forall>T\<in>?F. T \<le> S \<longrightarrow> S = T"
    using finite_has_minimal[of "?F"] by blast
  then obtain X where x: "P X" "S = {x. U x \<and> E X x}" by blast
  have "minimal\<^sup>U P X E"
    using s(2) x unfolding minimal_rel_def by auto
  thus ?thesis by blast
qed

lemma finite_minimal:
  "finite (UNIV :: 'a set) \<Longrightarrow> (\<exists>X. P X) \<Longrightarrow>
   \<exists>X. minimal P X (E :: 'b \<Rightarrow> 'a Set)"
  using finite_minimal_rel[of "\<lambda>_. True" P E]
  unfolding minimal_def minimal_rel_def by simp

end
