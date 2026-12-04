theory Nonground_Critical_Pairs
  imports Nonground_Context
begin

text\<open>Adapted from First\_Order\_Rewriting.Critical\_Pairs\<close>

locale nonground_term_rewrite_system =
  context_substitution where subst = subst and apply_context = apply_context +
  "term": base_substitution where subst = subst +
  context_rewriting where apply_context = apply_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't"
begin

definition rewrite :: "'t rel \<Rightarrow> 't rel" where
  "rewrite R = rewrite_in_context {(l \<cdot>t \<sigma>, r \<cdot>t \<sigma>) | l r \<sigma>. (l, r) \<in> R}"

definition critical_pairs :: "'t rel \<Rightarrow> 't rel \<Rightarrow> (bool \<times> 't \<times> 't) set" where
  "critical_pairs P R =
    {(c = \<box>, (c \<cdot>t\<^sub>c \<mu>)\<langle>r' \<cdot>t \<rho> \<cdot>t \<mu>\<rangle>, r \<cdot>t \<mu>) | l r l' r' c u \<rho> \<mu>.
      (l, r) \<in> P \<and> (l', r') \<in> R \<and> l = c\<langle>u\<rangle> \<and> \<not> term.is_Var u \<and>
      term.renames_apart \<rho> (vars l \<union> vars r) (vars l' \<union> vars r') \<and>
      term.is_imgu \<mu> {{u, l' \<cdot>t \<rho>}}}"

abbreviation critical_pair_theorem where
  "critical_pair_theorem R \<equiv>
    WCR (rewrite R) \<longleftrightarrow> (\<forall>(b, s, t) \<in> critical_pairs R R. (s, t) \<in> (rewrite R)\<^sup>\<down>)"

lemma rewriteI:
  assumes "(l, r) \<in> R"
  shows "(c\<langle>l \<cdot>t \<sigma>\<rangle>, c\<langle>r \<cdot>t \<sigma>\<rangle>) \<in> rewrite R"
  unfolding rewrite_def
proof (rule context_mem_rewrite_in_context_if_mem_rewrite_rules)

  show "(l \<cdot>t \<sigma>, r \<cdot>t \<sigma>) \<in> {(l \<cdot>t \<sigma>, r \<cdot>t \<sigma>) | l r \<sigma>. (l, r) \<in> R}"
    unfolding mem_Collect_eq
    by (rule exI, rule exI, rule exI, rule conjI, rule refl, rule assms)
qed

text \<open>A critical pair is a peak: its overlapped term rewrites to both of its components.\<close>

lemma critical_pairs_fork:
  assumes "(b, s, t) \<in> critical_pairs R R"
  shows "(s, t) \<in> (rewrite R)\<inverse> O rewrite R"
proof -

  obtain l r l' r' c u \<rho> \<mu> where
    s: "s = (c \<cdot>t\<^sub>c \<mu>)\<langle>r' \<cdot>t \<rho> \<cdot>t \<mu>\<rangle>" and
    t: "t = r \<cdot>t \<mu>" and
    rule: "(l, r) \<in> R" and
    rule': "(l', r') \<in> R" and
    l: "l = c\<langle>u\<rangle>" and
    imgu: "term.is_imgu \<mu> {{u, l' \<cdot>t \<rho>}}"
    using assms
    unfolding critical_pairs_def
    by blast

  have unifier: "u \<cdot>t \<mu> = l' \<cdot>t \<rho> \<cdot>t \<mu>"
    using imgu
    by (rule term.is_imgu_unifies_pair)

  have "(c\<langle>u\<rangle> \<cdot>t \<mu>, s) \<in> rewrite R"
    unfolding s apply_context.subst_operation unifier term.subst_comp_subst[symmetric]
    using rule'
    by (rule rewriteI)

  moreover have "(\<box>\<langle>l \<cdot>t \<mu>\<rangle>, \<box>\<langle>r \<cdot>t \<mu>\<rangle>) \<in> rewrite R"
    using rule
    by (rule rewriteI)

  ultimately show ?thesis
    unfolding apply_hole l t
    by (rule relcompI[OF converseI])
qed

lemma critical_pairs_complete:
  assumes "WCR (rewrite R)" "(b, s, t) \<in> critical_pairs R R"
  shows "(s, t) \<in> (rewrite R)\<^sup>\<down>"
  using assms(1) critical_pairs_fork[OF assms(2)]
  by blast

end

text \<open>The critical-pair property: rewriting with a nonground rewrite system is locally confluent
  exactly when the critical pairs of the system are joinable.\<close>

locale nonground_critical_pairs =
  nonground_term_rewrite_system +
  assumes critical_pair_theorem: "\<And>R. critical_pair_theorem R"

end
