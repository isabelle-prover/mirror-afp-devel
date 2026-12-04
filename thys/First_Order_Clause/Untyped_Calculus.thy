theory Untyped_Calculus
  imports
    Saturation_Framework_Extensions.Clausal_Calculus
    First_Order_Clause_Notation
    Monoid_Action.Locale_Ext
begin


section \<open>Untyped calculi\<close>

text \<open>A typed calculus works on formulas paired with environments. Pairing the formulas with one
  environment \<open>\<V>\<close> gives an untyped calculus: its inferences are those that become typed
  inferences when all their formulas are paired with \<open>\<V>\<close>, and its entailment and redundancy are
  those of the formulas paired with \<open>\<V>\<close>. Soundness carries over. Completeness carries over if
  removing the environments from a typed inference whose premises are paired with \<open>\<V>\<close> gives an
  untyped inference, and if the typed inference is redundant when the untyped one is.\<close>

abbreviation remove_types :: "('e \<times> 'f) inference \<Rightarrow> 'f inference" where
  "remove_types \<equiv> map_inference snd"

locale untyped_consequence_relation =
  typed: consequence_relation where Bot = typed_bottom and entails = typed_entails
  for
    typed_bottom :: "('e \<times> 'f) set" (\<open>\<bottom>\<^sub>\<tau>\<close>) and
    typed_entails (infix \<open>\<Turnstile>\<^sub>\<tau>\<close> 50) +
  fixes
    \<V> :: 'e and
    bottom (\<open>\<bottom>\<^sub>N\<close>)
defines "bottom \<equiv> {C. (\<V>, C) \<in> \<bottom>\<^sub>\<tau>}"
  assumes exists_bottom_with_\<V>: "\<exists>C. (\<V>, C) \<in> \<bottom>\<^sub>\<tau>"
begin

abbreviation entails (infix \<open>\<Turnstile>\<close> 50) where
  "N \<Turnstile> N' \<equiv> Pair \<V> ` N \<Turnstile>\<^sub>\<tau> Pair \<V> ` N'"

sublocale consequence_relation where Bot = "\<bottom>\<^sub>N" and entails = "(\<Turnstile>)"
proof unfold_locales

  show "\<bottom>\<^sub>N \<noteq> {}"
    using exists_bottom_with_\<V>
    unfolding bottom_def
    by blast
next
  fix B N
  assume "B \<in> \<bottom>\<^sub>N"

  then show "{B} \<Turnstile> N"
    using typed.bot_entails_all
    unfolding bottom_def
    by simp
next
  fix N N' :: "'f set"
  assume "N \<subseteq> N'"

  then show "N' \<Turnstile> N"
    using typed.subset_entailed
    by (simp add: image_mono)
next
  fix N N' :: "'f set"
  assume "\<forall>C \<in> N'. N \<Turnstile> {C}"

  then have "\<forall>C \<in> Pair \<V> ` N'. Pair \<V> ` N \<Turnstile>\<^sub>\<tau> {C}"
    by auto

  then show "N \<Turnstile> N'"
    by (rule typed.all_formulas_entailed)
next
  fix N\<^sub>1 N\<^sub>2 N\<^sub>3 :: "'f set"
  assume "N\<^sub>1 \<Turnstile> N\<^sub>2" "N\<^sub>2 \<Turnstile> N\<^sub>3"

  then show "N\<^sub>1 \<Turnstile> N\<^sub>3"
    by (rule typed.entails_trans)
qed

end

locale untyped_inference_system =
  typed: inference_system where Inf = typed_inferences
  for typed_inferences :: "('e \<times> 'f) inference set" +
  fixes
    \<V> :: 'e and
    inferences :: "'f inference set"
defines "inferences \<equiv> {\<iota>. map_inference (Pair \<V>) \<iota> \<in> typed_inferences}"
  assumes remove_types_inference:
    "\<And>\<iota>. \<iota> \<in> typed_inferences \<Longrightarrow> set (prems_of \<iota>) \<subseteq> range (Pair \<V>) \<Longrightarrow>
      remove_types \<iota> \<in> inferences"
begin

sublocale inference_system inferences .

end

locale untyped_sound_inference_system =
  untyped_consequence_relation +
  typed: sound_inference_system where
    Inf = typed_inferences and Bot = typed_bottom and entails = typed_entails +
  untyped_inference_system
begin

sublocale sound_inference_system where Inf = inferences and Bot = "\<bottom>\<^sub>N" and entails = "(\<Turnstile>)"
proof unfold_locales
  fix \<iota>
  assume "\<iota> \<in> inferences"

  then have "map_inference (Pair \<V>) \<iota> \<in> typed_inferences"
    unfolding inferences_def
    by simp

  then have
    "set (prems_of (map_inference (Pair \<V>) \<iota>)) \<Turnstile>\<^sub>\<tau> {concl_of (map_inference (Pair \<V>) \<iota>)}"
    by (rule typed.sound)

  then show "set (prems_of \<iota>) \<Turnstile> {concl_of \<iota>}"
    by (simp add: inference.map_sel)
qed

end

locale untyped_calculus =
  typed: calculus where
    Inf = typed_inferences and Bot = typed_bottom and entails = typed_entails and
    Red_I = typed_Red_I and Red_F = typed_Red_F +
  untyped_consequence_relation +
  untyped_inference_system
  for
    typed_Red_I and
    typed_Red_F :: "('e \<times> 'f) set \<Rightarrow> ('e \<times> 'f) set"
begin

abbreviation Red_F where
  "Red_F N \<equiv> {C. (\<V>, C) \<in> typed_Red_F (Pair \<V> ` N)}"

abbreviation Red_I where
  "Red_I N \<equiv> {\<iota>. map_inference (Pair \<V>) \<iota> \<in> typed_Red_I (Pair \<V> ` N)}"

sublocale calculus where
  Inf = inferences and Bot = "\<bottom>\<^sub>N" and entails = "(\<Turnstile>)" and Red_I = Red_I and Red_F = Red_F
proof unfold_locales
  fix N

  show "Red_I N \<subseteq> inferences"
    using typed.Red_I_to_Inf
    unfolding inferences_def
    by blast
next
  fix B N
  assume "B \<in> \<bottom>\<^sub>N" "N \<Turnstile> {B}"

  moreover have "Pair \<V> ` N - typed_Red_F (Pair \<V> ` N) = Pair \<V> ` (N - Red_F N)"
    by blast

  ultimately show "N - Red_F N \<Turnstile> {B}"
    using typed.Red_F_Bot
    unfolding bottom_def
    by fastforce
next
  fix N N' :: "'f set"
  assume "N \<subseteq> N'"

  then show "Red_F N \<subseteq> Red_F N'"
    using typed.Red_F_of_subset[OF image_mono]
    by blast
next
  fix N N' :: "'f set"
  assume "N \<subseteq> N'"

  then show "Red_I N \<subseteq> Red_I N'"
    using typed.Red_I_of_subset[OF image_mono]
    by blast
next
  fix N N' :: "'f set"
  assume "N' \<subseteq> Red_F N"

  then have "Pair \<V> ` N' \<subseteq> typed_Red_F (Pair \<V> ` N)"
    by blast

  then have "typed_Red_F (Pair \<V> ` N) \<subseteq> typed_Red_F (Pair \<V> ` N - Pair \<V> ` N')"
    by (rule typed.Red_F_of_Red_F_subset)

  moreover have "Pair \<V> ` N - Pair \<V> ` N' = Pair \<V> ` (N - N')"
    by blast

  ultimately show "Red_F N \<subseteq> Red_F (N - N')"
    by auto
next
  fix N N' :: "'f set"
  assume "N' \<subseteq> Red_F N"

  then have "Pair \<V> ` N' \<subseteq> typed_Red_F (Pair \<V> ` N)"
    by blast

  then have "typed_Red_I (Pair \<V> ` N) \<subseteq> typed_Red_I (Pair \<V> ` N - Pair \<V> ` N')"
    by (rule typed.Red_I_of_Red_F_subset)

  moreover have "Pair \<V> ` N - Pair \<V> ` N' = Pair \<V> ` (N - N')"
    by blast

  ultimately show "Red_I N \<subseteq> Red_I (N - N')"
    by auto
next
  fix \<iota> N
  assume "\<iota> \<in> inferences" "concl_of \<iota> \<in> N"

  then show "\<iota> \<in> Red_I N"
    using typed.Red_I_of_Inf_to_N
    unfolding inferences_def
    by (simp add: inference.map_sel)
qed

end

locale untyped_complete_calculus =
  untyped_calculus +
  typed: statically_complete_calculus where
    Inf = typed_inferences and Bot = typed_bottom and entails = typed_entails and
    Red_I = typed_Red_I and Red_F = typed_Red_F +
  assumes typed_Red_I_if_Red_I:
    "\<And>\<iota> N. \<iota> \<in> typed_inferences \<Longrightarrow> set (prems_of \<iota>) \<subseteq> range (Pair \<V>) \<Longrightarrow>
      remove_types \<iota> \<in> Red_I N \<Longrightarrow> \<iota> \<in> typed_Red_I (Pair \<V> ` N)"
begin

sublocale_ext statically_complete_calculus
  via calculus
proof unfold_locales
  fix B N
  assume bottom: "B \<in> \<bottom>\<^sub>N" and entails: "N \<Turnstile> {B}" and saturated: "saturated N"

  have "typed.saturated (Pair \<V> ` N)"
    unfolding typed.saturated_def
  proof (rule subsetI)
    fix \<iota>
    assume "\<iota> \<in> typed.Inf_from (Pair \<V> ` N)"

    then have \<iota>: "\<iota> \<in> typed_inferences" and prems: "set (prems_of \<iota>) \<subseteq> Pair \<V> ` N"
      unfolding typed.Inf_from_def
      by simp_all

    then have "remove_types \<iota> \<in> Inf_from N"
      using remove_types_inference[OF \<iota>]
      unfolding Inf_from_def
      by (auto simp: inference.map_sel)

    then have "remove_types \<iota> \<in> Red_I N"
      using saturated
      unfolding saturated_def
      by blast

    then show "\<iota> \<in> typed_Red_I (Pair \<V> ` N)"
      using typed_Red_I_if_Red_I[OF \<iota>] prems
      by blast
  qed

  moreover have "(\<V>, B) \<in> \<bottom>\<^sub>\<tau>"
    using bottom
    unfolding bottom_def
    by simp

  moreover have "Pair \<V> ` N \<Turnstile>\<^sub>\<tau> {(\<V>, B)}"
    using entails
    by simp

  ultimately obtain B' where "B' \<in> \<bottom>\<^sub>\<tau>" and "B' \<in> Pair \<V> ` N"
    using typed.statically_complete
    by blast

  then show "\<exists>B' \<in> \<bottom>\<^sub>N. B' \<in> N"
    unfolding bottom_def
    by auto
qed

end

end
