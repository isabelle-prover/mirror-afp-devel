theory Grounded_Selection_Function
  imports
    Nonground_Selection_Function
    Abstract_Critical_Pairs.HOL_Extra
begin

locale groundable_nonground_clause =
  clause_grounding_lifting where sub_subst = sub_subst
  for
    sub_subst :: "'a \<Rightarrow> 'subst \<Rightarrow> 'a" and
    is_ground_instance :: "'env \<Rightarrow> 'a clause \<Rightarrow> 'subst \<Rightarrow> bool" +
  assumes is_ground_instance_is_ground:
    "\<And>\<Gamma> C \<gamma>. is_ground_instance \<Gamma> C \<gamma> \<Longrightarrow> clause.is_ground (C \<cdot> \<gamma>)"
begin

text \<open>The ground instances of a clause paired with the environment that types its variables.\<close>

definition ground_instances where
  "ground_instances \<C> =
    { clause.to_ground (snd \<C> \<cdot> \<gamma>) | \<gamma>. is_ground_instance (fst \<C>) (snd \<C>) \<gamma> }"

lemma ground_instances_Pair:
  "ground_instances (\<Gamma>, C) = { clause.to_ground (C \<cdot> \<gamma>) | \<gamma>. is_ground_instance \<Gamma> C \<gamma> }"
  unfolding ground_instances_def
  by simp

lemma ground_instancesI [intro]:
  assumes "is_ground_instance \<Gamma> C \<gamma>"
  shows "clause.to_ground (C \<cdot> \<gamma>) \<in> ground_instances (\<Gamma>, C)"
  using assms
  unfolding ground_instances_Pair
  by blast

abbreviation select_subst_stability_on_clause where
  "select_subst_stability_on_clause select select\<^sub>G C\<^sub>G \<Gamma> C \<gamma> \<equiv>
    C \<cdot> \<gamma> = clause.from_ground C\<^sub>G \<and>
    select\<^sub>G C\<^sub>G = clause.to_ground ((select C) \<cdot> \<gamma>) \<and>
    is_ground_instance \<Gamma> C \<gamma>"

abbreviation select_subst_stability_on where
  "select_subst_stability_on select select\<^sub>G N \<equiv>
    \<forall>C\<^sub>G \<in> \<Union> (ground_instances ` N). \<exists>(e, C) \<in> N. \<exists>\<gamma>.
      select_subst_stability_on_clause select select\<^sub>G C\<^sub>G e C \<gamma>"

lemma obtain_subst_stable_on_select_grounding:
  fixes select :: "'a select"
  obtains select\<^sub>G where
    "select_subst_stability_on select select\<^sub>G N"
    "is_select_grounding select select\<^sub>G"
proof -

  let ?N\<^sub>G = "\<Union>(ground_instances ` N)"

  {
    fix \<Gamma> C \<gamma>
    assume
      "(\<Gamma>, C) \<in> N"
      "is_ground_instance \<Gamma> C \<gamma>"

    then have
      "\<exists>\<gamma>'. \<exists>(\<Gamma>', C') \<in> N. \<exists>select\<^sub>G.
        select_subst_stability_on_clause select select\<^sub>G (clause.to_ground (C \<cdot> \<gamma>)) \<Gamma>' C' \<gamma>'"
      using is_ground_instance_is_ground
      by (intro exI[of _ \<gamma>], intro bexI[of _ "(\<Gamma>, C)"]) auto
  }

  then have
    "\<forall>C\<^sub>G \<in> ?N\<^sub>G. \<exists>\<gamma>. \<exists>(\<Gamma>, C) \<in> N. \<exists>select\<^sub>G.
      select_subst_stability_on_clause select select\<^sub>G C\<^sub>G \<Gamma> C \<gamma>"
    unfolding ground_instances_def
    by force

  then have select\<^sub>G_exists_for_premises:
    "\<forall>C\<^sub>G \<in> ?N\<^sub>G. \<exists>select\<^sub>G \<gamma>. \<exists>(\<Gamma>, C) \<in> N.
      select_subst_stability_on_clause select select\<^sub>G C\<^sub>G \<Gamma> C \<gamma>"
    by blast

  obtain select\<^sub>G_on_groundings where
    select\<^sub>G_on_groundings: "select_subst_stability_on select select\<^sub>G_on_groundings N"
    using Ball_Ex_comm(1)[OF select\<^sub>G_exists_for_premises]
    unfolding prod.case_eq_if
    by fast

  define select\<^sub>G where
    "\<And>C\<^sub>G. select\<^sub>G C\<^sub>G = (
      if C\<^sub>G \<in> ?N\<^sub>G
      then select\<^sub>G_on_groundings C\<^sub>G
      else clause.to_ground (select (clause.from_ground C\<^sub>G))
      )"

  have grounding: "is_select_grounding select select\<^sub>G"
    using select\<^sub>G_on_groundings
    unfolding is_select_grounding_def select\<^sub>G_def prod.case_eq_if
    using clause.ground.from_is_viewable clause.subst_id_subst clause.ground.to_from
    by (metis (lifting))

  show ?thesis
    using that[OF _ grounding] select\<^sub>G_on_groundings
    unfolding select\<^sub>G_def
    by fastforce
qed

end

locale grounded_selection_function =
  nonground_selection_function where select = select and sub_subst = sub_subst +
  groundable_nonground_clause where sub_subst = sub_subst
  for
    select :: "'a select" and
    sub_subst :: "'a \<Rightarrow> 'subst \<Rightarrow> 'a" +
  fixes select\<^sub>G
  assumes select\<^sub>G: "is_grounding select\<^sub>G"
begin

abbreviation subst_stability_on where
  "subst_stability_on N \<equiv> select_subst_stability_on select select\<^sub>G N"

sublocale ground: selection_function select\<^sub>G
proof unfold_locales
  fix C

  show "select\<^sub>G C \<subseteq># C"
    using select\<^sub>G
    unfolding is_select_grounding_def clause.to_ground_eq clause.subst_def
    by (metis (lifting) image_mset_subseteq_mono select_subset)
next
  fix l\<^sub>G C\<^sub>G

  assume l\<^sub>G: "l\<^sub>G \<in># select\<^sub>G C\<^sub>G"

  obtain C \<gamma> where
    is_ground: "clause.is_ground (C \<cdot> \<gamma>)" and
    select\<^sub>G: "select\<^sub>G C\<^sub>G = clause.to_ground (select C \<cdot> \<gamma>)"
    using select\<^sub>G
    unfolding is_select_grounding_def
    by meson

  show "is_neg l\<^sub>G"
    using
      clause.sub_from_ground_in_mset[
        OF select_ground_subst[OF is_ground] l\<^sub>G[unfolded select\<^sub>G],
        THEN select_neg_subst]
    by simp
qed

end

end
