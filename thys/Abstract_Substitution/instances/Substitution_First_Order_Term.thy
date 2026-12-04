theory Substitution_First_Order_Term
  imports
    Abstract_Substitution.Sorted_Substitution
    "Regular_Tree_Relations.Ground_Terms"
begin


section \<open>Substitutions for first order terms\<close>


subsection \<open>Interpretations for first order terms\<close>

abbreviation (input) apply_subst where
  "apply_subst x \<sigma> \<equiv> \<sigma> x"

abbreviation is_ground where
  "is_ground t \<equiv> vars_term t = {}"

global_interpretation "term": base_substitution where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and subst = "(\<cdot>)" and vars = vars_term and
  apply_subst = apply_subst and is_ground = is_ground
  by unfold_locales (auto simp: ground_term_subst)

lemma term_is_renaming_iff: "term.is_renaming \<rho> \<longleftrightarrow> inj \<rho> \<and> (\<forall>x. \<exists>x'. \<rho> x = Var x')"
  unfolding term.is_renaming_def
  by (metis eval_subst_def ex_inverse_of_renaming injI is_Var_def subst_apply_eq_Var term.inject(1))

locale_ext term_properties =
  base_substitution +
  grounding +
  finite_vars +
  renaming_variables +
  exists_ground +
  subst_eq +
  create_renaming +
  vars_subst_update
  via base_substitution

global_interpretation "term": term_properties where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and subst = "(\<cdot>)" and subst_update = fun_upd and
  apply_subst = apply_subst and vars = vars_term and to_ground = gterm_of_term and
  from_ground = term_of_gterm and is_ground = is_ground
proof unfold_locales
  fix \<rho> :: "('f, 'v) subst" and t

  assume \<rho>: "term.is_renaming \<rho>"

  then show renaming: "inj \<rho> \<and> (\<forall>x. \<exists>x'. \<rho> x = Var x')"
    unfolding term_is_renaming_iff .

  show "vars_term (t \<cdot> \<rho>) = term.rename \<rho> ` vars_term t"
  proof (induction t)
    case (Var x)

    have "\<rho> x = Var (term.rename \<rho> x)"
      using renaming
      unfolding term.rename_def[OF \<rho>] is_Var_def
      by (meson someI_ex)

    then show ?case
      by fastforce
  next
    case (Fun f ts)

    then show ?case
      by force
  qed
next
  fix t :: "('f, 'v) term" and \<sigma> \<sigma>' :: "('f, 'v) subst"
  assume "\<And>x. x \<in> vars_term t \<Longrightarrow> \<sigma> x = \<sigma>' x"

  then show "t \<cdot> \<sigma> = t \<cdot> \<sigma>'"
    by (rule term_subst_eq)
next
  fix t and \<sigma> :: "('f, 'v) subst"

  show "vars_term (t \<cdot> \<sigma>) = \<Union> (vars_term ` \<sigma> ` vars_term t)"
    by (metis vars_term_subst)
next

  show "\<exists>t. is_ground t"
    by (meson vars_term_of_gterm)
qed (auto simp: ground_vars_term_empty eval_with_fresh_var)

lemma exists_nonground_term [intro]: "\<exists>t. \<not>is_ground t"
  by (auto intro: term.set_intros(3))

lemmas term_id_subst_rename = term.id_subst_rename[OF exists_nonground_term]


subsection \<open>Compatibility with First\_Order\_Term\<close>

text \<open>Prefer @{thm [source] term.subst_id_subst} to @{thm [source] subst_apply_term_empty}.\<close>
declare subst_apply_term_empty[no_atp]

lemmas term_context_ground_iff_term_is_ground [simp] = ground_vars_term_empty

text \<open>The other direction does not hold!\<close>
lemma Term_is_renaming_if_is_renaming:
  assumes "term.is_renaming \<rho>"
  shows "Term.is_renaming \<rho>"
  using assms
  unfolding is_renaming_def term_is_renaming_iff
  by (metis inj_on_subset is_VarI top_greatest)

lemma Term_subst_domain_eq_subst_domain [simp]: "Term.subst_domain \<sigma> = term.subst_domain \<sigma>"
  by (simp add: subst_domain_def term.subst_domain_def)

lemma Term_range_vars_eq_range_vars [simp]: "Term.range_vars \<sigma> = term.range_vars \<sigma>"
  by (simp add: range_vars_def term.range_vars_def)

lemma Unifiers_unifiers_Times_iff_is_unifier:
  "\<mu> \<in> Unifiers.unifiers (E \<times> E) \<longleftrightarrow> term.is_unifier \<mu> E"
  unfolding term.is_unifier_iff unifiers_def
  by simp

lemma Unifiers_unifiers_Union_Times_iff_is_unifier_set:
  "\<mu> \<in> Unifiers.unifiers (\<Union>E\<in>EE. E \<times> E) \<longleftrightarrow> term.is_unifier_set \<mu> EE"
  using Unifiers_unifiers_Times_iff_is_unifier
  unfolding term.is_unifier_set_def unifiers_def
  by fast

lemma Unifiers_is_mgu_Union_Times_iff_is_mgu:
  "Unifiers.is_mgu \<mu> (\<Union>E\<in>EE. E \<times> E) \<longleftrightarrow> term.is_mgu \<mu> EE"
  unfolding term.is_mgu_def is_mgu_def
  using Unifiers_unifiers_Union_Times_iff_is_unifier_set
  by (metis (mono_tags, lifting))

lemma Unifiers_is_imgu_Union_Times_iff_is_imgu:
  "Unifiers.is_imgu \<mu> (\<Union>E\<in>EE. E \<times> E) \<longleftrightarrow> term.is_imgu \<mu> EE"
  unfolding term.is_imgu_def is_imgu_def
  using Unifiers_unifiers_Union_Times_iff_is_unifier_set
  by auto

lemma Unifiers_is_mgu_iff_is_imgu_image_set_prod:
  fixes \<mu> :: "('f, 'v) subst" and E :: "(('f, 'v) term \<times> ('f, 'v) term) set"
  shows "Unifiers.is_imgu \<mu> E \<longleftrightarrow> term.is_imgu \<mu> (set_prod ` E)"
proof (rule iffI)
  assume "is_imgu \<mu> E"

  moreover then have
    "\<forall>e \<in> E. fst e \<cdot> \<mu> = snd e \<cdot> \<mu>"
    "\<forall>\<tau> :: ('f, 'v) subst. (\<forall>e \<in> E. fst e \<cdot> \<tau> = snd e \<cdot> \<tau>) \<longrightarrow> \<tau> = \<mu> \<circ>\<^sub>s \<tau>"
    unfolding is_imgu_def unifiers_def
    by auto

  moreover then have
    "\<And>\<tau> :: ('f, 'v) subst. \<forall>e \<in> E. \<forall>t t'. e = (t, t') \<longrightarrow> card {t \<cdot> \<tau>, t' \<cdot> \<tau>} \<le> Suc 0 \<Longrightarrow> \<mu> \<circ>\<^sub>s \<tau> = \<tau>"
    by (metis Suc_n_not_le_n card_1_singleton_iff card_Suc_eq insert_iff prod.collapse)

  ultimately show "term.is_imgu \<mu> (set_prod ` E)"
    unfolding term.is_imgu_def term.is_unifier_set_def term.is_unifier_def
    by (auto split: prod.splits)
next
  assume is_imgu: "term.is_imgu \<mu> (set_prod ` E)"

  show "is_imgu \<mu> E"
  proof (unfold is_imgu_def unifiers_def, intro conjI ballI)

    show "\<mu> \<in> {\<sigma>. \<forall>e \<in> E. fst e \<cdot> \<sigma> = snd e \<cdot> \<sigma>}"
      using term.is_imgu_unifies[OF is_imgu]
      by fastforce
  next
    fix \<tau> :: "('f, 'v) subst"
    assume "\<tau> \<in> {\<sigma>. \<forall>e \<in> E. fst e \<cdot> \<sigma> = snd e \<cdot> \<sigma>}"

    then have "\<forall>e \<in> E. fst e \<cdot> \<tau> = snd e \<cdot> \<tau>"
      by blast

    then show "\<tau> = \<mu> \<circ>\<^sub>s \<tau>"
      using is_imgu
      unfolding term.is_imgu_def term.is_unifier_set_def
      by fastforce
  qed
qed


subsection \<open>Updates of sets of variables\<close>

text \<open>Substitutions are functions, so they update arbitrary sets of variables.\<close>

global_interpretation "term": generic_subst_updates where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and subst = "(\<cdot>)" and subst_update = fun_upd and
  apply_subst = apply_subst and vars = vars_term and is_ground = is_ground and
  is_valid_update = "\<lambda>_ _. True" and subst_updates = "\<lambda>\<sigma> X f x. if x \<in> X then f x else \<sigma> x"
  by unfold_locales simp_all


subsection \<open>Interpretations for IMGUs\<close>

text \<open>We could also use @{locale base_variables_in_base_imgu}, but would then require infinite
  variables.\<close>
global_interpretation "term": range_vars_subset_if_is_imgu where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and subst = "(\<cdot>)" and apply_subst = apply_subst and
  vars = vars_term and is_ground = is_ground
proof unfold_locales
  fix \<mu> :: "('f, 'v) subst" and EE

  assume imgu: "term.is_imgu \<mu> EE" and finite: "\<forall>E \<in> EE. finite E" "finite EE"

  have is_imgu: "Unifiers.is_imgu \<mu> (\<Union>E\<in>EE. E \<times> E)"
    using imgu Unifiers_is_imgu_Union_Times_iff_is_imgu[of _ EE]
    by simp

  have finite_prod: "finite (\<Union>E\<in>EE. E \<times> E)"
    using finite
    by blast

  have vars_term:
    "(\<Union>e\<in>\<Union>E\<in>EE. E \<times> E. vars_term (fst e) \<union> vars_term (snd e)) = (\<Union>e\<in>\<Union>EE. vars_term e)"
    by fastforce

  show "term.range_vars \<mu> \<subseteq> \<Union> (vars_term ` \<Union>EE)"
    using vars_term imgu_range_vars_subset[OF is_imgu finite_prod]
    by simp
qed

global_interpretation "term": exists_imgu where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and subst = "(\<cdot>)" and is_ground = is_ground
proof unfold_locales
  fix \<upsilon> :: "('f, 'v) subst" and t t'
  assume unifier: "t \<cdot> \<upsilon> = t' \<cdot> \<upsilon>"

  show "\<exists>\<mu>. term.is_imgu \<mu> {{t, t'}}"
  proof (rule exI)

    show "term.is_imgu (the_mgu t t') {{t, t'}}"
      using the_mgu_is_imgu unifier
      unfolding Unifiers_is_mgu_iff_is_imgu_image_set_prod
      by auto
  qed
qed


subsection \<open>Additional lemmas\<close>

lemma is_renaming_iff_ex_inj_fun_on_vars: "term.is_renaming \<rho> \<longleftrightarrow> (\<exists>f. inj f \<and> \<rho> = Var \<circ> f)"
  unfolding term_is_renaming_iff
  by (metis (no_types, lifting) ext comp_def inj_compose inj_on_Var inj_on_imageI2)

end
