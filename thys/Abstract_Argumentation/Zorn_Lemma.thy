theory Zorn_Lemma
  imports Argumentation_Misc HOL.Zorn
begin

section \<open>Zorn's Lemma for Predicate-Based Sets\<close>

text \<open>We transfer Zorn's lemma to predicate-based sets and derive maximality results for restricted
argument domains.\<close>

text \<open>We introduce auxiliary definitions for translating between Isabelle/HOL sets and predicates.\<close>
definition set2pred1::"'a set \<Rightarrow> 'a Set" ("\<lbrakk>_\<rbrakk>\<^sup>1") where "\<lbrakk>S\<rbrakk>\<^sup>1 \<equiv> \<lambda>x. x \<in> S"
definition pred2set1::"'a Set \<Rightarrow> 'a set" ("\<lbrace>_\<rbrace>\<^sup>1") where "\<lbrace>P\<rbrace>\<^sup>1 \<equiv> {x. P x}"
definition set2pred2::"'a set set \<Rightarrow> 'a Set Set" ("\<lbrakk>_\<rbrakk>\<^sup>2") where "\<lbrakk>S\<rbrakk>\<^sup>2 \<equiv> \<lambda>X. \<lbrace>X\<rbrace>\<^sup>1 \<in> S"
definition pred2set2::"'a Set Set \<Rightarrow> 'a set set" ("\<lbrace>_\<rbrace>\<^sup>2") where "\<lbrace>P\<rbrace>\<^sup>2 \<equiv> {X. P \<lbrakk>X\<rbrakk>\<^sup>1}"

text \<open>The following lemmas show that the translations between sets and predicates are mutual
inverses.\<close>
lemma trans1a: "A = \<lbrakk>\<lbrace>A\<rbrace>\<^sup>1\<rbrakk>\<^sup>1" unfolding set2pred1_def pred2set1_def by simp
lemma trans1b: "A = \<lbrace>\<lbrakk>A\<rbrakk>\<^sup>1\<rbrace>\<^sup>1" unfolding set2pred1_def pred2set1_def by simp
lemma trans2a: "A = \<lbrakk>\<lbrace>A\<rbrace>\<^sup>2\<rbrakk>\<^sup>2" unfolding set2pred2_def pred2set2_def using trans1a by (metis mem_Collect_eq)
lemma trans2b: "A = \<lbrace>\<lbrakk>A\<rbrakk>\<^sup>2\<rbrace>\<^sup>2" unfolding set2pred2_def pred2set2_def using trans1b by (metis (mono_tags, lifting) Collect_cong Collect_mem_eq)

(*Introduces technical definition to facilitate substitutions in subsequent proofs*)
definition chains :: "'a Set Set \<Rightarrow> 'a Set Set Set"
  where "chains A \<equiv> \<lambda>C. C \<subseteq>\<^sub>p A \<and> chain C"

text \<open>The following lemmas relate the two representations of chains.\<close>
lemma chainEq: "chain A \<longleftrightarrow> chain\<^sub>\<subseteq> \<lbrace>A\<rbrace>\<^sup>2" unfolding chain_subset_def chain_def
  by (smt (verit, ccfv_SIG) Collect_mono_iff pred2set1_def pred2set2_def set2pred1_def subsetI trans1a)
lemma chainsEq: "(X::'a set set) \<in> Zorn.chains \<lbrace>A\<rbrace>\<^sup>2 \<longleftrightarrow> chains (A::'a Set Set) \<lbrakk>X\<rbrakk>\<^sup>2" 
  using chainEq by (smt (verit, del_insts) chains_def Collect_mono_iff Zorn.chains_def mem_Collect_eq pred2set2_def set2pred2_def trans2a trans2b)

lemma ZornLemma: "allChainsHaveUB A \<Longrightarrow> \<exists>M. maximal A M id"
proof -
  fix A::"'a Set Set"
  let ?A = "\<lbrace>A\<rbrace>\<^sup>2"
  assume "allChainsHaveUB A"
  hence "\<forall>C\<in>Zorn.chains ?A. \<exists>U\<in>?A. \<forall>X\<in>C. Set.subset_eq X U" (* uses subset relation from the library *)
    using allChainsHaveUB_def upper_bound_def chainsEq by (smt (z3) chains_def mem_Collect_eq pred2set1_def pred2set2_def subsetI trans1a trans1b trans2b)
  hence "\<exists>M\<in>?A. \<forall>X\<in>?A. Set.subset_eq M X \<longrightarrow> X = M" 
    by (simp add: Zorn.Zorn_Lemma2) (* uses Zorn's lemma from the library*)
  thus "\<exists>M. maximal A M id"
    unfolding maximal_def id_apply by (metis Collect_mono_iff pred2set1_def set2pred2_def trans1a trans1b trans2a)
qed

lemma ZornLemma2: "allChainsHaveUB A \<Longrightarrow> \<forall>X. A X \<longrightarrow> (\<exists>M. maximal A M id \<and> X \<subseteq>\<^sub>p M)"
proof -
  fix A::"'a Set Set"
  assume "allChainsHaveUB A"
  {
    fix X assume *: "A X"
    let ?F= "\<lambda>Y. A Y \<and> X \<subseteq>\<^sub>p Y"
    have "allChainsHaveUB ?F" 
      by (smt (verit, del_insts) "*" \<open>allChainsHaveUB A\<close> allChainsHaveUB_def upper_bound_def)
    hence "\<exists>M. maximal ?F M id" by (simp add: ZornLemma)
    then obtain M where max: "maximal ?F M id" by (rule exE)
    hence gtX: "X \<subseteq>\<^sub>p M" by (simp add: maximal_def)
    moreover from max have "maximal A M id"  
      by (smt (verit) id_apply maximal_def)
    ultimately have "\<exists>M. maximal A M id \<and> X \<subseteq>\<^sub>p M" by blast
  }
  thus "\<forall>X. A X \<longrightarrow> (\<exists>M. maximal A M id \<and> X \<subseteq>\<^sub>p M)" by blast
qed

lemma ZornLemma_\<omega>: "\<omega>-cpo A \<Longrightarrow> \<exists>M. maximal A M id" by (simp add: ZornLemma omegaCompleteUB)
lemma ZornLemma2_\<omega>: "\<omega>-cpo A \<Longrightarrow> \<forall>X. A X \<longrightarrow> (\<exists>M. maximal A M id \<and> X \<subseteq>\<^sub>p M)" by (simp add: ZornLemma2 omegaCompleteUB)


(* Restrict predicates to U before applying ordinary Zorn. *)
lemma ZornLemma_rel: "allChainsHaveUB\<^sup>U A \<Longrightarrow> \<exists>M. maximal\<^sup>U A M id"
proof -
  assume bounds: "allChainsHaveUB\<^sup>U A"
  let ?B = "\<lambda>Y. \<exists>X. A X \<and> Y = (U \<inter>\<^sub>p X)"
  have "allChainsHaveUB ?B"
  proof (unfold allChainsHaveUB_def, intro allI impI)
    fix C assume sub: "C \<subseteq>\<^sub>p ?B" and ch: "chain C"
    let ?D = "\<lambda>X. A X \<and> C (U \<inter>\<^sub>p X)"
    have "?D \<subseteq>\<^sub>p A \<and> chain\<^sup>U ?D"
      using ch unfolding chain_def chain_rel_def by blast
    then obtain X where ax: "A X" and ub: "UB\<^sup>U ?D X"
      using bounds[unfolded allChainsHaveUB_rel_def, rule_format, of "?D"] by blast
    have "UB C (U \<inter>\<^sub>p X)"
      using sub ub unfolding upper_bound_def upper_bound_rel_def by blast
    then show "\<exists>X. ?B X \<and> UB C X" using ax by blast
  qed
  then obtain Y where y: "maximal ?B Y id" using ZornLemma by blast
  then obtain X where ax: "A X" and yx: "Y = (U \<inter>\<^sub>p X)"
    unfolding maximal_def by auto
  have "maximal\<^sup>U A X id"
    using y ax yx unfolding maximal_def maximal_rel_def id_def by (smt (verit))
  then show ?thesis by blast
qed

lemma ZornLemma2_rel: "allChainsHaveUB\<^sup>U A \<Longrightarrow> \<forall>X. A X \<longrightarrow> (\<exists>M. maximal\<^sup>U A M id \<and> X \<subseteq>\<^sub>p\<^sup>U M)"
proof -
  assume bounds: "allChainsHaveUB\<^sup>U A"
  show ?thesis
  proof (intro allI impI)
    fix X assume ax: "A X"
    let ?B = "\<lambda>Y. A Y \<and> X \<subseteq>\<^sub>p\<^sup>U Y"
    have "allChainsHaveUB\<^sup>U ?B"
      using bounds ax unfolding allChainsHaveUB_rel_def upper_bound_rel_def
      by (smt (verit))
    then obtain M where m: "maximal\<^sup>U ?B M id"
      using ZornLemma_rel by blast
    then show "\<exists>M. maximal\<^sup>U A M id \<and> X \<subseteq>\<^sub>p\<^sup>U M"
      unfolding maximal_rel_def id_def by (smt (verit))
  qed
qed

lemma ZornLemma_\<omega>_rel: "\<omega>-cpo\<^sup>U A \<Longrightarrow> \<exists>M. maximal\<^sup>U A M id" by (simp add: ZornLemma_rel omegaCompleteUB_rel)
lemma ZornLemma2_\<omega>_rel: "\<omega>-cpo\<^sup>U A \<Longrightarrow> \<forall>X. A X \<longrightarrow> (\<exists>M. maximal\<^sup>U A M id \<and> X \<subseteq>\<^sub>p\<^sup>U M)" by (simp add: ZornLemma2_rel omegaCompleteUB_rel)

end
