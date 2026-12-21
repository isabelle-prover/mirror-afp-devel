theory Substitution_Action_Lifting
  imports
    Substitution_Action
    Abstract_Substitution_Lifting
begin

locale substitution_action_lifting =
  sub: substitution_action where
  subst = sub_subst and vars = sub_vars and is_ground = sub_is_ground +
  abstract_substitution_lifting where to_set = to_set
  for
    sub_vars :: "'sub \<Rightarrow> 'v set" and
    to_set :: "'expr \<Rightarrow> 'sub set"
begin

sublocale vars_lifting .

sublocale substitution_action where
  subst = "(\<cdot>)" and vars = vars and is_ground = is_ground
  using vars_def sub.is_ground_imp is_ground_def
  by unfold_locales simp

end

locale_ext is_ground_iff_lifting =
  substitution_action_lifting +
  sub: is_ground_iff
  via sub: substitution_action
begin

sublocale is_ground_iff where vars = vars and is_ground = is_ground
  by unfold_locales (simp add: sub.is_ground_if_no_vars vars_def is_ground_def)

end

locale all_ground_substitution_action_lifting =
  substitution_action_lifting +
  all_ground_lifting
begin

sublocale all_ground_substitution_action where
  vars = vars and is_ground = is_ground
  by unfold_locales

end

locale finite_vars_lifting =
  sub: finite_vars where
    vars = "sub_vars :: 'sub \<Rightarrow> 'v set" and subst = sub_subst and is_ground = sub_is_ground +

  finite_to_set where to_set = "to_set :: 'expr \<Rightarrow> 'sub set" +

  substitution_action_lifting
begin

abbreviation to_fset :: "'expr \<Rightarrow> 'sub fset" where
  "to_fset e \<equiv> Abs_fset (to_set e)"

sublocale finite_vars where vars = vars and is_ground = is_ground
  by unfold_locales (auto simp: vars_def)

lemma fset_to_fset [simp]: "fset (to_fset e) = to_set e"
  using Abs_fset_inverse finite_to_set
  by blast

lemma to_fset_map: "to_fset (subst e \<sigma>) = (\<lambda>sub. sub \<cdot>\<^sub>s \<sigma>) |`| to_fset e"
  using to_set_map
  by (metis fset.set_map fset_cong fset_to_fset)

lemma to_fset_is_ground_subst:
  assumes "sub |\<in>| to_fset e" "is_ground (subst e \<gamma>)"
  shows "sub_is_ground (sub \<cdot>\<^sub>s \<gamma>)"
  using assms
  by (simp add: to_set_is_ground_subst)

end

locale_ext based_substitution_action_lifting =
  substitution_action_lifting +
  based_abstract_substitution_lifting +
  sub: based_substitution_action
  via sub: substitution_action \<mapsto> substitution_action
begin

sublocale based_substitution_action where vars = vars and is_ground = is_ground
  by unfold_locales

end

locale_ext variables_in_base_imgu_lifting =
  based_substitution_action_lifting +
  sub: variables_in_base_imgu
  via sub: based_substitution_action
begin

sublocale variables_in_base_imgu where vars = vars and is_ground = is_ground
proof unfold_locales
  fix e \<mu> EE
  assume imgu: "sub.base.is_imgu \<mu> EE" "finite EE" "\<forall>E \<in> EE. finite E"

  show "vars (e \<cdot> \<mu>) \<subseteq> vars e \<union> \<Union> (base_vars ` \<Union> EE)"
  proof (intro subsetI)
    fix x
    assume "x \<in> vars (e \<cdot> \<mu>)"

    then obtain sub where "x \<in> sub_vars (sub \<cdot>\<^sub>s \<mu>)" and sub: "sub \<in> to_set e"
      using vars_def
      by auto

    then have "x \<in> sub_vars sub \<union> \<Union> (base_vars ` \<Union> EE)"
      using sub.variables_in_base_imgu[OF imgu]
      by blast

    then show "x \<in> vars e \<union> \<Union> (base_vars ` \<Union> EE)"
      unfolding vars_def
      using sub
      by blast
  qed
qed

end

locale natural_magma_substitution_action_lifting =
  substitution_action_lifting +
  natural_magma
begin

sublocale natural_magma_abstract_substitution_lifting
  by unfold_locales

lemma vars_add [simp]: "vars (add sub e) = sub_vars sub \<union> vars e"
  unfolding vars_def
  by simp

lemma vars_plus [simp]: "vars (plus e e') = vars e \<union> vars e'"
  unfolding vars_def
  by simp

sublocale_ext plus: vars_operation where operation = plus
  via substitution_action \<mapsto> left: substitution_action, substitution_action
  by unfold_locales (rule vars_plus)

end

locale natural_magma_with_empty_substitution_action_lifting =
  natural_magma_substitution_action_lifting +
  natural_magma_with_empty
begin

sublocale natural_magma_with_empty_abstract_substitution_lifting
  by unfold_locales

lemma vars_empty [simp]: "vars empty = {}"
  unfolding vars_def
  by simp

end

locale_ext natural_magma_functor_substitution_action_lifting =
  natural_magma_substitution_action_lifting +
  natural_magma_functor
  via natural_functor
begin

lemmas add_subst [simp] = map_add

lemmas plus_subst [simp] = map_plus

sublocale plus: abstract_substitution_operation where
  subst = subst and is_ground = is_ground and left_subst = subst and left_is_ground = is_ground and
  operation = plus
  by unfold_locales (rule map_plus)

end

locale substitution_action_homomorphism_lifting =
  abstract_substitution_homomorphism_lifting +
  substitution_action_lifting +
  sub: substitution_action_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and subst' = sub_subst' and
    is_ground' = sub_is_ground' and embed = sub_embed and vars = sub_vars and
    vars' = sub_vars' +
  target: substitution_action_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and sub_subst = sub_subst' and
    sub_is_ground = sub_is_ground' and subst = subst' and sub_vars = sub_vars' and
    to_set = to_set'
  for sub_vars'
begin

sublocale substitution_action_homomorphism where
  subst = subst and is_ground = is_ground and subst' = subst' and
  is_ground' = target.is_ground and vars = vars and vars' = target.vars
  by unfold_locales (simp add: vars_def target.vars_def to_set'_embed sub.vars_embed)

end

locale substitution_action_lifting_composition =
  sub: substitution_action_lifting where
    sub_subst = sub_sub_subst and sub_vars = sub_sub_vars and sub_is_ground = sub_sub_is_ground and
    subst = sub_subst and to_set = sub_to_set +
  substitution_action_lifting where
    sub_subst = sub_subst and sub_vars = sub.vars and sub_is_ground = sub.is_ground
  for
    sub_sub_subst sub_sub_vars sub_sub_is_ground and
    sub_subst (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_to_set
begin

sublocale_ext natural_functor_composition where "apply" = sub_sub_subst
  via natural_functor
  by unfold_locales

sublocale nonempty_to_set_composition sub_to_set to_set
  by unfold_locales

sublocale composition: substitution_action_lifting where
  sub_subst = sub_sub_subst and sub_vars = sub_sub_vars and sub_is_ground = sub_sub_is_ground and
  to_set = composed_to_set
  by unfold_locales

lemma composed_vars_eq: "composition.vars = vars"
  by (rule ext, unfold composition.vars_def vars_def sub.vars_def) blast

end

end
