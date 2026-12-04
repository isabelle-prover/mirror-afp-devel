theory Ground_Congruence
  imports
    Abstract_Critical_Pairs.Context_Rewriting
    Uprod_Literal_Functor
begin


section \<open>Congruences on ground terms\<close>

lemma not_literal_entails [simp]:
  "\<not> upair ` I \<TTurnstile>l Neg a \<longleftrightarrow> upair ` I \<TTurnstile>l Pos a"
  "\<not> upair ` I \<TTurnstile>l Pos a \<longleftrightarrow> upair ` I \<TTurnstile>l Neg a"
  by auto

text \<open>A congruence on the ground terms: a symmetric and transitive relation that is compatible with
  the contexts. Replacing a term in a context by a congruent one keeps the entailment of
  equations.\<close>

locale ground_congruence =
  context_rewriting +
  fixes I
  assumes
    trans: "trans I" and
    sym: "sym I" and
    compatible_with_ground_context: "compatible_with_context I"
begin

lemma symmetric_context_congruence:
  assumes "(t, t') \<in> I"
  shows "(c\<langle>t\<rangle>, t'') \<in> I \<longleftrightarrow> (c\<langle>t'\<rangle>, t'') \<in> I"
  by (meson assms compatible_with_ground_context compatible_with_contextD sym trans symD transE)

lemma symmetric_upair_context_congruence:
  assumes "Upair t t' \<in> upair ` I"
  shows "Upair c\<langle>t\<rangle> t'' \<in> upair ` I \<longleftrightarrow> Upair c\<langle>t'\<rangle> t'' \<in> upair ` I"
  using assms uprod_mem_image_iff_prod_mem[OF sym] symmetric_context_congruence
  by simp

lemma upair_compatible_with_gctxtI [intro]:
  "Upair t t' \<in> upair ` I \<Longrightarrow> Upair c\<langle>t\<rangle> c\<langle>t'\<rangle> \<in> upair ` I"
  using compatible_with_ground_context
  unfolding compatible_with_context_def
  by (simp add: sym)

lemma symmetric_literal_context_congruence:
  assumes "Upair t t' \<in> upair ` I"
  shows
    "upair ` I \<TTurnstile>l c\<langle>t\<rangle> \<approx> t'' \<longleftrightarrow> upair ` I \<TTurnstile>l c\<langle>t'\<rangle> \<approx> t''"
    "upair ` I \<TTurnstile>l c\<langle>t\<rangle> !\<approx> t'' \<longleftrightarrow> upair ` I \<TTurnstile>l c\<langle>t'\<rangle> !\<approx> t''"
  using assms symmetric_upair_context_congruence
  by auto

end

end
