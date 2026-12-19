theory Superposition_Saturation_Models
  imports
    Superposition_Calculus_Simplification.Superposition_Simplification
    Superposition_Models
begin


section \<open>Saturation and models\<close>

text \<open>A fair run of saturation steps that never reaches the empty clause starts from a set that
  the calculus does not refute: the steps are refutationally complete.\<close>

context superposition_calculus
begin

lemma not_refuted_if_fair_saturation:
  assumes
    chain: "chain saturation_step Ns" and
    fair: "fair Ns" and
    no_bottom: "\<forall>i. enat i < llength Ns \<longrightarrow> \<bottom>\<^sub>F \<inter> lnth Ns i = {}" and
    B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> entails_\<G> (lhd Ns) {B}"
  using saturation_steps_complete[OF chain fair B] no_bottom
  by blast

end

text \<open>A run of saturation steps from a set with a model never reaches the empty clause: every set
  of the run is entailed by the first, and the calculus refutes no set that the structure models.\<close>

context superposition_calculus_structure
begin

theorem saturation_sound:
  assumes
    models: "models (lhd Ns)" and
    chain: "chain saturation_step Ns" and
    i: "enat i < llength Ns"
  shows "\<bottom>\<^sub>F \<inter> lnth Ns i = {}"
  using saturation_steps_entail_member[OF chain i] refutation_sound[OF models]
  by blast

end

end
