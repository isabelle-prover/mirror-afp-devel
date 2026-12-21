theory Substitution_Action
  imports
    Abstract_Substitution
    "HOL-Library.FSet"
begin


section \<open>Substitution Actions\<close>

locale substitution_action = abstract_substitution where
  subst = subst
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    vars :: "'expr \<Rightarrow> 'v set" +
    assumes is_ground_imp: "\<And>e. is_ground e \<Longrightarrow> vars e = {}"

text \<open>Constant actions are substitution actions on expressions without variables (see
  @{thm [source] const_abstract_substitution}).\<close>

lemma const_substitution_action [locale_witness]:
  assumes "abstract_substitution_monoid comp_subst id_subst"
  shows "substitution_action comp_subst id_subst (const True) const (const {})"
proof -

  interpret abstract_substitution_monoid comp_subst id_subst
    using assms .

  show ?thesis
    by unfold_locales simp
qed


subsection \<open>Properties of substitution actions\<close>

locale is_ground_iff = substitution_action +
  assumes is_ground_if_no_vars: "\<And>e. vars e = {} \<Longrightarrow> is_ground e"
begin

lemma is_ground_iff: "is_ground e \<longleftrightarrow> vars e = {}"
  using is_ground_imp is_ground_if_no_vars
  by blast

end

locale all_ground_substitution_action =
  substitution_action +
  all_ground
begin

lemma vars_ground: "vars e = {}"
  by (rule is_ground_imp) (rule all_ground)

end

locale finite_vars = substitution_action where vars = vars
  for vars :: "'expr \<Rightarrow> 'v set" +
  assumes finite_vars [intro]: "\<And>e. finite (vars e)"
begin

abbreviation finite_vars :: "'expr \<Rightarrow> 'v fset" where
  "finite_vars e \<equiv> Abs_fset (vars e)"

lemma fset_finite_vars [simp]: "fset (finite_vars e) = vars e"
  using Abs_fset_inverse finite_vars
  by blast

end

locale infinite_variables = substitution_action where vars = vars
  for vars :: "'expr \<Rightarrow> 'v set" +
  assumes infinite_variables [intro]: "exists_nonground \<Longrightarrow> infinite (UNIV :: 'v set)"

locale based_substitution_action =
  substitution_action where vars = vars +
  base: substitution_action where
  vars = base_vars and subst = base_subst and is_ground = base_is_ground +
  based_abstract_substitution
  for base_vars :: "'base \<Rightarrow> 'v set" and vars :: "'expr \<Rightarrow> 'v set"

locale variables_in_base_imgu = based_substitution_action +
  assumes variables_in_base_imgu:
    "\<And>e \<mu> EE. base.is_imgu \<mu> EE \<Longrightarrow> finite EE \<Longrightarrow> \<forall>E \<in> EE. finite E \<Longrightarrow>
      vars (e \<cdot> \<mu>) \<subseteq> vars e \<union> \<Union>(base_vars ` \<Union> EE)"

locale vars_operation =
  left: substitution_action where
    subst = left_subst and is_ground = left_is_ground and vars = left_vars +
  substitution_action where subst = subst and vars = vars
  for
    left_subst :: "'a \<Rightarrow> 'subst \<Rightarrow> 'a" and
    left_is_ground :: "'a \<Rightarrow> bool" and
    left_vars :: "'a \<Rightarrow> 'v set" and
    subst :: "'b \<Rightarrow> 'subst \<Rightarrow> 'b" and
    vars :: "'b \<Rightarrow> 'v set" +
  fixes operation :: "'a \<Rightarrow> 'b \<Rightarrow> 'b"
  assumes vars_operation [simp]: "\<And>a b. vars (operation a b) = left_vars a \<union> vars b"

locale vars_operation_all_ground =
  vars_operation where subst = subst +
  grounding_operation where subst = subst +
  all_ground where subst = subst
  for subst :: "'b \<Rightarrow> 'subst \<Rightarrow> 'b"
begin

sublocale left: all_ground where subst = left_subst and is_ground = left_is_ground
proof unfold_locales
  fix a

  show "left_is_ground a"
    using all_ground is_ground_operation
    by blast
qed

end

locale substitution_action_homomorphism =
  abstract_substitution_homomorphism +
  substitution_action +
  target: substitution_action where
    comp_subst = comp_subst' and id_subst = id_subst' and subst = subst' and
    is_ground = is_ground' and vars = vars'
  for vars' +
  assumes vars_embed: "\<And>e. vars' (embed e) = vars e"

end
