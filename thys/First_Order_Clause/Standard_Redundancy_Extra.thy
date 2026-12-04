theory Standard_Redundancy_Extra
  imports Saturation_Framework_Extensions.Standard_Redundancy_Criterion
begin


section \<open>Saturated sets and the standard redundancy criterion\<close>

text \<open>In a saturated set, the conclusion of an inference has every property that holds for the
  formulas of the set smaller than the main premise and that entailment preserves: the inference
  is redundant, so such formulas entail the conclusion together with the side premises.\<close>

lemma (in calculus_with_finitary_standard_redundancy) concl_if_saturated:
  assumes
    saturated: "saturated N" and
    \<iota>: "\<iota> \<in> Inf_from N" and
    smaller: "\<And>D. D \<in> N \<Longrightarrow> D \<prec> main_prem_of \<iota> \<Longrightarrow> P D" and
    side_prems: "\<forall>D \<in> set (side_prems_of \<iota>). D \<prec> main_prem_of \<iota>" and
    entails: "\<And>DD E. DD \<Turnstile> {E} \<Longrightarrow> \<forall>D \<in> DD. P D \<Longrightarrow> P E"
  shows "P (concl_of \<iota>)"
proof -

  have "\<iota> \<in> Red_I N"
    using saturated \<iota>
    unfolding saturated_def
    by blast

  then obtain DD where
    DD: "DD \<subseteq> N" and
    DD_entails: "DD \<union> set (side_prems_of \<iota>) \<Turnstile> {concl_of \<iota>}" and
    DD_less: "\<forall>D \<in> DD. D \<prec> main_prem_of \<iota>"
    unfolding Red_I_def redundant_infer_def
    by blast

  have "set (side_prems_of \<iota>) \<subseteq> N"
    using \<iota>
    unfolding Inf_from_def
    by (auto dest: in_set_butlastD)

  then have "\<forall>D \<in> DD \<union> set (side_prems_of \<iota>). P D"
    using smaller DD DD_less side_prems
    by blast

  then show ?thesis
    by (rule entails[OF DD_entails])
qed

end
