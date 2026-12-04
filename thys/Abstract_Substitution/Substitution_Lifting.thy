theory Substitution_Lifting
  imports
    Substitution
    Substitution_Action_Lifting
    Variable_Substitution_Lifting
begin

locale substitution_lifting =
  sub: substitution where
    subst = "sub_subst :: 'sub \<Rightarrow> 'subst \<Rightarrow> 'sub" and
    vars = "sub_vars :: 'sub \<Rightarrow> 'v set" and
    is_ground = sub_is_ground +
  substitution_action_lifting where
    subst = "subst :: 'expr \<Rightarrow> 'subst \<Rightarrow> 'expr"
  for subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69)
begin

sublocale substitution where vars = vars and is_ground = is_ground
  by unfold_locales

end

locale_ext subst_eq_lifting =
  substitution_lifting +
  sub: subst_eq
  via sub: substitution_action
begin

sublocale subst_eq where is_ground = is_ground and vars = vars
  by unfold_locales (metis vars_def sub.subst_eq UN_I map_cong0)

end

locale_ext generic_subst_update_lifting =
  substitution_lifting +
  sub: generic_subst_update where guard = sub.exists_nonground
  via sub: substitution_action
begin

sublocale generic_subst_update where
  vars = vars and is_ground = is_ground and guard = exists_nonground
  using exists_nonground_iff_sub_exists_nonground
  by
    unfold_locales
    (auto
      simp: vars_def sub.is_valid_update_apply_subst sub.is_valid_update_sym
      intro!: map_cong0 sub.subst_update)

end

locale subst_update_lifting = generic_subst_update_lifting where
  is_valid_update = "\<lambda>_ _. True"

locale renaming_variables_lifting =
  substitution_lifting +
  is_renaming_imp_lifting +
  sub: renaming_variables where vars = sub_vars and subst = sub_subst and is_ground = sub_is_ground
begin

sublocale renaming_variables where is_ground = is_ground and vars = vars
  using sub.rename_variables
  by unfold_locales (auto simp: vars_def)

end

locale_ext is_grounding_if_vars_grounded_lifting =
  substitution_lifting +
  sub: is_grounding_if_vars_grounded
  via sub: substitution_action
begin

sublocale is_grounding_if_vars_grounded where is_ground = is_ground and vars = vars
  using sub.is_grounding_if_vars_grounded
  by unfold_locales (auto simp: vars_def is_ground_def)

end

locale based_substitution_lifting =
  substitution_lifting +
  sub: based_substitution where
    vars = sub_vars and subst = sub_subst and is_ground = sub_is_ground +
  based_substitution_action_lifting
begin

sublocale based_substitution where vars = vars and is_ground = is_ground
  by unfold_locales

end

locale generic_ground_subst_update_lifting =
  based_substitution_lifting +
  generic_subst_update_lifting +
  sub: generic_ground_subst_update where
  vars = sub_vars and subst = sub_subst and is_ground = sub_is_ground
begin

sublocale generic_ground_subst_update where vars = vars and is_ground = is_ground
  using sub.ground_subst_update
  by unfold_locales (auto simp: is_ground_def)

end

locale vars_subst_lifting =
  based_substitution_lifting +
  is_ground_iff_lifting +
  sub: vars_subst where vars = sub_vars and subst = sub_subst and is_ground = sub_is_ground
begin

sublocale vars_subst where vars = vars and is_ground = is_ground
proof (unfold_locales, intro subsetI equalityI)
  fix e \<sigma> x
  assume "x \<in> vars (e \<cdot> \<sigma>)"

  then obtain sub where
    "x \<in> sub_vars (sub \<cdot>\<^sub>s \<sigma>)" and
    sub: "sub \<in> to_set e"
    using vars_def
    by auto

  then have "x \<in> \<Union> (base_vars ` (\<lambda>x. x \<cdot>v \<sigma>) ` sub_vars sub)"
    unfolding sub.vars_subst
    by argo

  then show "x \<in> \<Union> (base_vars ` (\<lambda>x. x \<cdot>v \<sigma>) ` vars e)"
    using sub
    unfolding vars_def
    by fast
next
  fix e \<sigma> x
  assume "x \<in> \<Union> (base_vars ` (\<lambda>x. x \<cdot>v \<sigma>) ` vars e)"

  then obtain sub where
    "x \<in> \<Union> (base_vars ` (\<lambda>x. x \<cdot>v \<sigma>) ` sub_vars sub)" and
    sub: "sub \<in> to_set e"
    using vars_def
    by auto

  then have "x \<in> sub_vars (sub \<cdot>\<^sub>s \<sigma>)"
    unfolding sub.vars_subst
    by argo

  then show "x \<in> vars (e \<cdot> \<sigma>)"
    using sub
    unfolding vars_def
    by blast
qed

end

end
