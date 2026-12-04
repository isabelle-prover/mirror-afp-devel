theory Ground_Ordered_Resolution_Soundness
  imports Ground_Ordered_Resolution
begin


section \<open>Soundness\<close>

context ground_ordered_resolution_calculus
begin

text \<open>The conclusions of the rules follow from their premises independently of the side
  conditions. An interpretation is a set of atoms: it makes \<open>Pos t\<close> or \<open>Neg t\<close> false.\<close>

lemma resolution_entails: "G_entails {add_mset (Pos t) D, add_mset (Neg t) E} {E + D}"
  unfolding G_entails_def true_clss_singleton
  unfolding true_clss_insert
  by auto

lemma factoring_entails: "G_entails {add_mset (Pos t) (add_mset (Pos t) D)} {add_mset (Pos t) D}"
  unfolding G_entails_def true_clss_singleton
  by auto

lemma soundness_ground_resolution:
  assumes "resolution D E C"
  shows "G_entails {D, E} {C}"
  using assms
  by cases (simp add: resolution_entails)

lemma soundness_ground_factoring:
  assumes "factoring D C"
  shows "G_entails {D} {C}"
  using assms
  by cases (simp add: factoring_entails)

sublocale sound_inference_system where
  Inf = G_Inf and Bot = G_Bot and entails = G_entails
proof unfold_locales

  show "G_entails (set (prems_of \<iota>)) {concl_of \<iota>}" if "\<iota> \<in> G_Inf" for \<iota>
    using that soundness_ground_resolution soundness_ground_factoring
    unfolding G_Inf_def
    by auto
qed

end

end
