theory Saturation_Steps
  imports Saturation_Framework_Extensions.Soundness
begin


section \<open>Simplification rules\<close>

text \<open>A simplification rule \<open>rule D C Cs\<close> removes the formula \<open>C\<close> and adds the formulas \<open>Cs\<close>,
  with the help of side premises \<open>D\<close> that stay. It is a simplification rule of a calculus if the
  side premises and the added formulas make the removed formula redundant, and the removed
  formula and the side premises entail the added formulas.\<close>

locale simplification_rule =
  calculus +
  fixes rule
  assumes
    rule_redundant: "\<And>D C Cs. rule D C Cs \<Longrightarrow> C \<in> Red_F (D \<union> Cs)" and
    rule_sound: "\<And>D C Cs. rule D C Cs \<Longrightarrow> insert C D \<Turnstile> Cs"


section \<open>Saturation by steps\<close>

text \<open>A saturation procedure takes steps from one set of formulas to the next, e.g.\ it adds the
  conclusion of an inference or simplifies a formula. If every step entails its result and is a
  derivation step of the calculus, then the steps are sound, and with a dynamically complete
  calculus they are refutationally complete. This holds for every redundancy criterion.\<close>

locale saturation_steps =
  dynamically_complete_calculus +
  fixes step
  assumes
    step_derive: "\<And>N M. step N M \<Longrightarrow> N \<rhd> M" and
    step_sound: "\<And>N M. step N M \<Longrightarrow> N \<Turnstile> M"
begin

theorem saturation_steps_sound:
  assumes
    chain: "chain step Ns" and
    i: "enat i < llength Ns"
  shows "lhd Ns \<Turnstile> lnth Ns i"
  using i
proof (induction i)
  case 0

  show ?case
    using chain_not_lnull[OF chain] subset_entailed
    by (simp add: lhd_conv_lnth)
next
  case (Suc i)

  have "enat i < llength Ns"
    using Suc(2)
    by (meson Suc_ile_eq preorder_class.less_le_not_le)

  then have "lhd Ns \<Turnstile> lnth Ns i"
    by (rule Suc(1))

  moreover have "lnth Ns i \<Turnstile> lnth Ns (Suc i)"
    using step_sound[OF chain_lnth_rel[OF chain Suc(2)]] .

  ultimately show ?case
    by (rule entails_trans)
qed

text \<open>So the first set entails every formula that a run of steps reaches.\<close>

lemma saturation_steps_entail_member:
  assumes
    chain: "chain step Ns" and
    i: "enat i < llength Ns" and
    B: "B \<in> lnth Ns i"
  shows "lhd Ns \<Turnstile> {B}"
  using entails_trans[OF saturation_steps_sound[OF chain i] subset_entailed] B
  by simp

theorem saturation_steps_complete:
  assumes
    chain: "chain step Ns" and
    "fair Ns"
    "B \<in> Bot"
    "lhd Ns \<Turnstile> {B}"
  shows "\<exists>i. enat i < llength Ns \<and> (\<exists>B' \<in> Bot. B' \<in> lnth Ns i)"
proof -

  have "chain (\<rhd>) Ns"
    using chain_mono[OF _ chain] step_derive
    by blast

  then show ?thesis
    using dynamically_complete assms(2-4)
    by blast
qed

end

text \<open>With a sound inference system and a simplification rule, a step adds the conclusion of an
  inference from the set or applies the rule to a formula of the set, with side premises in the
  rest of the set. These steps are derivation steps and sound.\<close>

locale simplifying_saturation_steps =
  dynamically_complete_calculus +
  sound_inference_system +
  simplification_rule where rule = simplify
  for simplify
begin

inductive saturation_step where
  infer: "\<iota> \<in> Inf \<Longrightarrow> set (prems_of \<iota>) \<subseteq> N \<Longrightarrow> saturation_step N (insert (concl_of \<iota>) N)"
| simplify: "simplify D C Cs \<Longrightarrow> D \<subseteq> N \<Longrightarrow> saturation_step (insert C N) (N \<union> Cs)"

sublocale saturation_steps where step = saturation_step
proof unfold_locales
  fix N M
  assume "saturation_step N M"

  then show "N \<rhd> M"
  proof cases
    case (infer \<iota>)

    then show ?thesis
      by (blast intro: derive.intros)
  next
    case (simplify D C Cs N')

    have "C \<in> Red_F M"
      using rule_redundant[OF simplify(3)] Red_F_of_subset[of "D \<union> Cs" M] simplify(2, 4)
      by blast

    then show ?thesis
      unfolding simplify(1, 2)
      by (blast intro: derive.intros)
  qed
next
  fix N M
  assume "saturation_step N M"

  then show "N \<Turnstile> M"
  proof cases
    case (infer \<iota>)

    have "N \<Turnstile> {concl_of \<iota>}"
      using entails_trans[OF subset_entailed[OF infer(3)] sound[OF infer(2)]] .

    then show ?thesis
      using entails_trans_strong[OF _ subset_entailed, of N "{concl_of \<iota>}" M] infer(1)
      by blast
  next
    case (simplify D C Cs N')

    have "insert C D \<subseteq> N"
      using simplify(1, 4)
      by blast

    then have "N \<Turnstile> Cs"
      using entails_trans[OF subset_entailed rule_sound[OF simplify(3)]]
      by blast

    then show ?thesis
      using entails_trans_strong[OF _ subset_entailed, of N Cs M] simplify(1, 2)
      by blast
  qed
qed

end

end
