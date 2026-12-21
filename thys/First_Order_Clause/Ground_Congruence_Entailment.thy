theory Ground_Congruence_Entailment
  imports Ground_Congruence
begin


section \<open>Entailment by congruences on ground terms\<close>

text \<open>A set of ground clauses entails another if every congruence on the ground terms that entails
  the first set entails the second. The congruences are the interpretations of this entailment.\<close>

locale ground_congruence_entailment =
  context_rewriting where apply_context = apply_context
  for apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't"
begin

definition congruence_interpretations :: "'t atom set set" where
  "congruence_interpretations =
    {upair ` I | I. refl I \<and> trans I \<and> sym I \<and> compatible_with_context I}"

definition G_entails :: "'t clause set \<Rightarrow> 't clause set \<Rightarrow> bool" where
  "G_entails N\<^sub>1 N\<^sub>2 \<longleftrightarrow> (\<forall>(I :: 't rel). refl I \<longrightarrow> trans I \<longrightarrow> sym I \<longrightarrow>
    compatible_with_context I \<longrightarrow> upair ` I \<TTurnstile>s N\<^sub>1 \<longrightarrow> upair ` I \<TTurnstile>s N\<^sub>2)"

lemma G_entails_iff_congruence_interpretations:
  "G_entails N\<^sub>1 N\<^sub>2 \<longleftrightarrow> (\<forall>J \<in> congruence_interpretations. J \<TTurnstile>s N\<^sub>1 \<longrightarrow> J \<TTurnstile>s N\<^sub>2)"
  unfolding G_entails_def congruence_interpretations_def
  by blast

text \<open>The empty set entails a clause with a reflexive literal, or with an atom that occurs both
  positive and negative: every congruence makes it true.\<close>

lemma valid_if_reflexive:
  assumes "t \<approx> t \<in># C"
  shows "G_entails {} {C}"
  using assms
  unfolding G_entails_def
  by (auto simp: true_cls_def refl_on_def)

lemma valid_if_complementary:
  assumes "s \<approx> t \<in># C" "s !\<approx> t \<in># C"
  shows "G_entails {} {C}"
  using assms true_cls_def
  unfolding G_entails_def
  by blast

text \<open>Two clauses that contain one atom with opposite polarities entail the rest of the second
  clause if it contains the rest of the first.\<close>

lemma subsumption_resolution_entails:
  assumes "{\<P>, \<P>'} = {Pos, Neg}" "D' \<subseteq># C'"
  shows "G_entails {add_mset (\<P> a) D', add_mset (\<P>' a) C'} {C'}"
  using assms
  unfolding G_entails_def
  by (auto simp: true_cls_def doubleton_eq_iff)

text \<open>A clause entails the clause without a duplicate of a literal, and the clause without a
  literal \<open>t !\<approx> t\<close>, which no congruence makes true.\<close>

lemma duplicate_literal_deletion_entails: "G_entails {add_mset l (add_mset l C)} {add_mset l C}"
  unfolding G_entails_def
  by blast

lemma reflexive_literal_deletion_entails: "G_entails {add_mset (t !\<approx> t) C} {C}"
  unfolding G_entails_def
  by (simp add: true_cls_def refl_on_def)

end

end
