theory Ground_Critical_Pairs
  imports Context_Rewriting
begin

text\<open>Adapted from First\_Order\_Rewriting.Critical\_Pairs\<close>

context context_rewriting
begin

definition ground_critical_pairs :: "'t rel \<Rightarrow> 't rel" where
  "ground_critical_pairs R = {(c\<langle>r\<^sub>2\<rangle>, r\<^sub>1) | c l r\<^sub>1 r\<^sub>2. (c\<langle>l\<rangle>, r\<^sub>1) \<in> R \<and> (l, r\<^sub>2) \<in> R}"

abbreviation ground_critical_pair_theorem where
  "ground_critical_pair_theorem R \<equiv>
    WCR (rewrite_in_context R) \<longleftrightarrow> ground_critical_pairs R \<subseteq> (rewrite_in_context R)\<^sup>\<down>"

lemma ground_critical_pairs_fork:
  fixes R :: "'t rel"
  assumes ground_critical_pairs: "(l, r) \<in> ground_critical_pairs R"
  shows "(r, l) \<in> (rewrite_in_context R)\<inverse> O rewrite_in_context R"
proof -

  obtain c t t' where "l = c\<langle>t'\<rangle>" and "(c\<langle>t\<rangle>, r) \<in> R" and "(t, t') \<in> R"
    using ground_critical_pairs
    unfolding ground_critical_pairs_def
    by auto

  have "(r, c\<langle>t\<rangle>) \<in> (rewrite_in_context R)\<inverse>"
    using \<open>(c\<langle>t\<rangle>, r) \<in> R\<close> subset_rewrite_in_context
    by blast

  moreover have "(c\<langle>t\<rangle>, l) \<in> rewrite_in_context R"
    using \<open>(t, t') \<in> R\<close> \<open>l = c\<langle>t'\<rangle>\<close> rewrite_in_context_def
    by fast

  ultimately show ?thesis
    by auto
qed

lemma ground_critical_pairs_complete:
  fixes R :: "'t rel"
  assumes
    ground_critical_pairs: "(l, r) \<in> ground_critical_pairs R" and
    no_join: "(l, r) \<notin> (rewrite_in_context R)\<^sup>\<down>"
  shows "\<not> WCR (rewrite_in_context R)"
  using ground_critical_pairs_fork[OF ground_critical_pairs] no_join
  by auto

definition ground_critical_peaks :: "'t rel \<Rightarrow> ('t \<times> 't \<times> 't) set" where
  "ground_critical_peaks R = { (c\<langle>r'\<rangle>, c\<langle>l\<rangle>, r) | l r r' c. (c\<langle>l\<rangle>, r) \<in> R \<and> (l, r') \<in> R }"

lemma ground_critical_peak_to_pair:
  assumes "(l, m, r) \<in> ground_critical_peaks R"
  shows "(l, r) \<in> ground_critical_pairs R"
  using assms
  unfolding ground_critical_peaks_def ground_critical_pairs_def
  by blast

end

text \<open>The ground critical-pair property: rewriting with a ground rewrite system is locally confluent
  exactly when the ground critical pairs of the system are joinable.\<close>

locale ground_critical_pairs =
  context_rewriting +
  assumes ground_critical_pair_theorem: "\<And>R. ground_critical_pair_theorem R"

end
