theory Ground_Superposition_Soundness
  imports Ground_Superposition
begin


section \<open>Soundness\<close>

context ground_congruence_entailment
begin

text \<open>The conclusions of the rules of superposition follow from their premises independently of
  the side conditions. An interpretation is a congruence on the ground terms. Replacing the
  left-hand side of a true equation by its right-hand side in a context keeps the truth of a
  literal.\<close>

lemma superposition_entails:
  assumes "\<P> \<in> {Pos, Neg}"
  shows
    "G_entails
      {add_mset (t \<approx> t') D, add_mset (\<P> (Upair c\<langle>t\<rangle> t\<^sub>1)) E}
      {add_mset (\<P> (Upair c\<langle>t'\<rangle> t\<^sub>1)) (E + D)}"
  unfolding G_entails_def true_clss_singleton
  unfolding true_clss_insert
proof (intro allI impI, elim conjE)
  fix I :: "'t rel"
  assume
    "trans I" "sym I" "compatible_with_context I" and
    D_is_true: "upair ` I \<TTurnstile> add_mset (t \<approx> t') D" and
    E_is_true: "upair ` I \<TTurnstile> add_mset (\<P> (Upair c\<langle>t\<rangle> t\<^sub>1)) E"

  interpret ground_congruence where I = I
    by unfold_locales fact+

  show "upair ` I \<TTurnstile> add_mset (\<P> (Upair c\<langle>t'\<rangle> t\<^sub>1)) (E + D)"
  proof (cases "upair ` I \<TTurnstile> D \<or> upair ` I \<TTurnstile> E")
    case True

    then show ?thesis
      by auto
  next
    case False

    then have "Upair t t' \<in> upair ` I" and "upair ` I \<TTurnstile>l \<P> (Upair c\<langle>t\<rangle> t\<^sub>1)"
      using D_is_true E_is_true
      by auto

    then have "upair ` I \<TTurnstile>l \<P> (Upair c\<langle>t'\<rangle> t\<^sub>1)"
      using symmetric_literal_context_congruence assms
      by (metis insertE singletonD)

    then show ?thesis
      by simp
  qed
qed

text \<open>A literal \<open>t !\<approx> t\<close> is false in every reflexive interpretation.\<close>

lemma eq_resolution_entails: "G_entails {add_mset (t !\<approx> t) D} {D}"
  unfolding G_entails_def true_clss_singleton
  by (auto dest: reflD)

text \<open>If \<open>t \<approx> t'\<close> is true in a transitive interpretation, then \<open>t' !\<approx> t''\<close> or \<open>t \<approx> t''\<close> is
  true.\<close>

lemma eq_factoring_entails:
  "G_entails
    {add_mset (t \<approx> t') (add_mset (t \<approx> t'') D)}
    {add_mset (t' !\<approx> t'') (add_mset (t \<approx> t'') D)}"
  unfolding G_entails_def true_clss_singleton
  by (auto dest: transD)

end

context ground_superposition_calculus
begin

text \<open>The conclusions of the rules follow from their premises
  (\<^locale>\<open>ground_congruence_entailment\<close>).\<close>

lemma soundness_ground_superposition:
  assumes "superposition D E C"
  shows "G_entails {D, E} {C}"
  using assms
  by cases (simp add: superposition_entails)

lemma soundness_ground_eq_resolution:
  assumes "eq_resolution D C"
  shows "G_entails {D} {C}"
  using assms
  by cases (simp add: eq_resolution_entails)

lemma soundness_ground_eq_factoring:
  assumes "eq_factoring D C"
  shows "G_entails {D} {C}"
  using assms
  by cases (simp add: eq_factoring_entails)

sublocale sound_inference_system where
  Inf = G_Inf and Bot = G_Bot and entails = G_entails
proof unfold_locales

  show "G_entails (set (prems_of \<iota>)) {concl_of \<iota>}" if "\<iota> \<in> G_Inf" for \<iota>
    using that soundness_ground_superposition soundness_ground_eq_resolution
      soundness_ground_eq_factoring
    unfolding G_Inf_def
    by auto
qed

end

end
