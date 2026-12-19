theory Clause_Calculus_Models
  imports
    Congruence_Structure
    First_Order_Clause.Grounded_Typed_Clause_Calculus
begin


section \<open>Models of calculi on typed clauses\<close>

text \<open>A calculus on typed clauses, lifted from ground calculi that refute exactly the sets of
  ground clauses true in no interpretation of a class \<^term>\<open>\<I>\<close>, refutes exactly the sets of typed
  clauses whose ground instances are true in no interpretation of the class. Only refutations are
  assumed to agree with the class, not the entailment in general: the class may be smaller than
  that of the entailment, as long as it has a model of every set that the entailment does not
  refute.\<close>

locale interpretation_class_calculus =
  complete_typed_clause_calculus_lifting +
  fixes \<I>
  assumes G_entails_bot_iff:
    "\<And>N B. B \<in> \<bottom>\<^sub>F \<Longrightarrow> G_entails N (ground_instances B) \<longleftrightarrow> \<not> (\<exists>J \<in> \<I>. J \<TTurnstile>s N)"
begin

theorem interpretation_refutation_sound:
  assumes
    J: "J \<in> \<I>" "J \<TTurnstile>s \<Union> (ground_instances ` N)" and
    B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> entails_\<G> N {B}"
proof (rule notI)
  assume entails: "entails_\<G> N {B}"

  have "G_entails (\<Union> (ground_instances ` N)) (ground_instances B)"
    using entails Q_nonempty
    unfolding entails_\<G>_def
    by auto

  then show False
    using J
    unfolding G_entails_bot_iff[OF B]
    by blast
qed

theorem interpretation_if_not_refuted:
  assumes
    B: "B \<in> \<bottom>\<^sub>F" and
    not_entails: "\<not> entails_\<G> N {B}"
  shows "\<exists>J \<in> \<I>. J \<TTurnstile>s \<Union> (ground_instances ` N)"
proof -

  have "\<not> G_entails (\<Union> (ground_instances ` N)) (ground_instances B)"
    using not_entails
    unfolding entails_\<G>_def
    by simp

  then show ?thesis
    unfolding G_entails_bot_iff[OF B]
    by blast
qed

theorem saturated_interpretation_iff:
  assumes saturated: "saturated N"
  shows "(\<exists>J \<in> \<I>. J \<TTurnstile>s \<Union> (ground_instances ` N)) \<longleftrightarrow> \<bottom>\<^sub>F \<inter> N = {}"
proof (rule iffI)
  assume "\<exists>J \<in> \<I>. J \<TTurnstile>s \<Union> (ground_instances ` N)"

  then obtain J where J: "J \<in> \<I>" "J \<TTurnstile>s \<Union> (ground_instances ` N)"
    by blast

  show "\<bottom>\<^sub>F \<inter> N = {}"
  proof (rule ccontr)
    assume "\<bottom>\<^sub>F \<inter> N \<noteq> {}"

    then obtain B where B: "B \<in> \<bottom>\<^sub>F" "B \<in> N"
      by blast

    then have "entails_\<G> N {B}"
      using subset_entailed
      by auto

    then show False
      using interpretation_refutation_sound[OF J B(1)]
      by blast
  qed
next
  assume no_bottom: "\<bottom>\<^sub>F \<inter> N = {}"

  obtain B where B: "B \<in> \<bottom>\<^sub>F"
    by blast

  have "\<not> entails_\<G> N {B}"
    using statically_complete[OF B saturated] no_bottom
    by blast

  then show "\<exists>J \<in> \<I>. J \<TTurnstile>s \<Union> (ground_instances ` N)"
    by (rule interpretation_if_not_refuted[OF B])
qed

theorem fair_derivation_interpretation:
  assumes
    chain: "chain derive Ns" and
    fair: "fair Ns" and
    no_bottom: "\<forall>i. enat i < llength Ns \<longrightarrow> \<bottom>\<^sub>F \<inter> lnth Ns i = {}"
  shows "\<exists>J \<in> \<I>. J \<TTurnstile>s \<Union> (ground_instances ` lhd Ns)"
proof -

  obtain B where B: "B \<in> \<bottom>\<^sub>F"
    by blast

  have "\<not> entails_\<G> (lhd Ns) {B}"
    using dynamically_complete[OF B chain fair] no_bottom
    by blast

  then show ?thesis
    by (rule interpretation_if_not_refuted[OF B])
qed

end

text \<open>A calculus on typed clauses, lifted from ground calculi whose entailment is the entailment by
  congruences on the ground terms. It refutes exactly the sets of typed clauses whose ground
  instances no congruence entails. Over terms whose congruences have classes
  (\<^locale>\<open>congruence_class_terms\<close>), a congruence that entails the ground instances of a set
  gives a model of the set: the structure of its classes (\<^locale>\<open>congruence_structure\<close>).\<close>

locale_ext clause_calculus_structures =
  clause_structures where subst = subst +
  complete_typed_clause_calculus_lifting where
    G_entails = "ground_congruence_entailment.G_entails apply_ground_context"
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
  via groundable_typed_clause
begin

text \<open>The empty clause is a ground instance of every typed empty clause, and no congruence
  entails it, so a set of ground clauses entails the ground instances of a typed empty clause
  exactly if no congruence entails the set.\<close>

sublocale_ext interpretation_class_calculus where \<I> = congruence_interpretations
  via complete_typed_clause_calculus_lifting
proof unfold_locales
  fix N B
  assume "B \<in> \<bottom>\<^sub>F"

  then have "{#} \<in> ground_instances B"
    unfolding ground_instances_def
    by fastforce

  then show
    "G_entails N (ground_instances B) \<longleftrightarrow> \<not> (\<exists>J \<in> congruence_interpretations. J \<TTurnstile>s N)"
    unfolding G_entails_iff_congruence_interpretations
    using true_clss_def
    by blast
qed

text \<open>A saturated set without the empty clause is not refuted, and neither is the first set of a
  fair derivation that never reaches the empty clause.\<close>

lemma not_refuted_if_saturated:
  assumes
    saturated: "saturated N" and
    no_bottom: "\<bottom>\<^sub>F \<inter> N = {}" and
    B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> entails_\<G> N {B}"
  using statically_complete[OF B saturated] no_bottom
  by blast

lemma not_refuted_if_fair_derivation:
  assumes
    chain: "chain derive Ns" and
    fair: "fair Ns" and
    no_bottom: "\<forall>i. enat i < llength Ns \<longrightarrow> \<bottom>\<^sub>F \<inter> lnth Ns i = {}" and
    B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> entails_\<G> (lhd Ns) {B}"
  using dynamically_complete[OF B chain fair] no_bottom
  by blast

end

text \<open>Such a calculus with a structure. The calculus refutes no set of typed clauses that the
  structure models, for every carrier type: the kernel of the structure is a congruence that
  entails the ground instances of the set, and no congruence entails the empty clause.\<close>

locale clause_calculus_structure_congruence =
  clause_calculus_structures where subst = subst +
  structure_congruence where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

theorem refutation_sound:
  assumes
    models: "models N" and
    B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> entails_\<G> N {B}"
proof -

  have "upair ` kernel \<in> congruence_interpretations"
    using kernel_is_congruence
    unfolding congruence_interpretations_def
    by blast

  then show ?thesis
    using kernel_models_ground_instances[OF models] B
    by (rule interpretation_refutation_sound)
qed

end

text \<open>A set of typed clauses that the calculus does not refute. Some congruence on the ground terms
  entails its ground instances; the model congruence of the set is one of them, chosen by
  \<open>SOME\<close>.\<close>

locale_ext unrefuted_clause_set =
  clause_calculus_structures +
  fixes N
  assumes not_refuted: "\<And>B. B \<in> \<bottom>\<^sub>F \<Longrightarrow> \<not> entails_\<G> N {B}"
begin

definition model_congruence where
  "model_congruence =
    (SOME I. refl I \<and> trans I \<and> sym I \<and> compatible_with_context I \<and>
      upair ` I \<TTurnstile>s \<Union> (ground_instances ` N))"

lemma model_congruence:
  "refl model_congruence" "trans model_congruence" "sym model_congruence"
  "compatible_with_context model_congruence"
  "upair ` model_congruence \<TTurnstile>s \<Union> (ground_instances ` N)"
proof -

  obtain B where B: "B \<in> \<bottom>\<^sub>F"
    by blast

  have
    "\<exists>I. refl I \<and> trans I \<and> sym I \<and> compatible_with_context I \<and>
      upair ` I \<TTurnstile>s \<Union> (ground_instances ` N)"
    using interpretation_if_not_refuted[OF B not_refuted[OF B]]
    unfolding congruence_interpretations_def
    by blast

  then have
    "refl model_congruence \<and> trans model_congruence \<and> sym model_congruence \<and>
      compatible_with_context model_congruence \<and>
      upair ` model_congruence \<TTurnstile>s \<Union> (ground_instances ` N)"
    unfolding model_congruence_def
    by (rule someI_ex)

  then show
    "refl model_congruence" "trans model_congruence" "sym model_congruence"
    "compatible_with_context model_congruence"
    "upair ` model_congruence \<TTurnstile>s \<Union> (ground_instances ` N)"
    by simp_all
qed

sublocale_ext model: ground_congruence where I = model_congruence
  via context_rewriting
  by unfold_locales (fact model_congruence)+

end

end
