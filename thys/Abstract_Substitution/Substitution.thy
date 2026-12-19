theory Substitution
  imports
    Substitution_Action
    Variable_Substitution
begin

locale substitution =
  substitution_action where subst = subst and vars = vars +
  variable_substitution where subst = subst and is_ground = is_ground and apply_subst = apply_subst
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    vars :: "'expr \<Rightarrow> 'v set" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69)


subsection \<open>Properties of substitutions\<close>

locale is_grounding_if_vars_grounded =
  substitution where
    vars = vars and apply_subst = apply_subst
  for
    vars :: "'expr \<Rightarrow> 'v set" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  fixes base_is_ground :: "'base \<Rightarrow> bool"
  assumes is_grounding_if_vars_grounded:
    "\<And>e. \<forall>y \<in> vars e. base_is_ground (y \<cdot>v \<sigma>) \<Longrightarrow> is_ground (e \<cdot> \<sigma>)"

locale vars_grounded_if_is_grounding =
  substitution where
    vars = vars and apply_subst = apply_subst
  for
    vars :: "'expr \<Rightarrow> 'v set" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  fixes base_is_ground :: "'base \<Rightarrow> bool"
  assumes vars_grounded_if_is_grounding:
    "\<And>e \<gamma> x. is_ground (e \<cdot> \<gamma>) \<Longrightarrow> x \<in> vars e \<Longrightarrow> base_is_ground (x \<cdot>v \<gamma>)"

locale vars_grounded_iff_is_grounding =
  is_grounding_if_vars_grounded +
  vars_grounded_if_is_grounding
begin

lemma vars_grounded_iff_is_grounding:
  "(\<forall>x \<in> vars e. base_is_ground (x \<cdot>v \<gamma>)) \<longleftrightarrow> is_ground (e \<cdot> \<gamma>)"
  using is_grounding_if_vars_grounded vars_grounded_if_is_grounding
  by blast

end

locale subst_eq =
  substitution where
    is_ground = is_ground and apply_subst = apply_subst
  for
    is_ground :: "'expr \<Rightarrow> bool" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  assumes subst_eq: "\<And>e \<sigma> \<sigma>'. (\<And>x. x \<in> vars e \<Longrightarrow> x \<cdot>v \<sigma> = x \<cdot>v \<sigma>') \<Longrightarrow> e \<cdot> \<sigma> = e \<cdot> \<sigma>'"
begin

lemma subset_subst_eq:
  assumes "\<forall>x \<in> vars e. x \<cdot>v \<sigma>\<^sub>1 = x \<cdot>v \<sigma>\<^sub>2" "vars e' \<subseteq> vars e"
  shows "e' \<cdot> \<sigma>\<^sub>1 = e' \<cdot> \<sigma>\<^sub>2"
  using assms
  by (meson subset_iff subst_eq)

text \<open>Agreement of a composed substitution on the variables turns into agreement of instances.\<close>

lemma subst_subst_eq_subst:
  assumes
    agree: "\<And>x. x \<in> V \<Longrightarrow> exists_nonground \<Longrightarrow> x \<cdot>v \<mu> \<odot> \<delta> = x \<cdot>v \<sigma>" and
    vars: "vars e \<subseteq> V"
  shows "e \<cdot> \<mu> \<cdot> \<delta> = e \<cdot> \<sigma>"
proof -

  have "e \<cdot> \<mu> \<odot> \<delta> = e \<cdot> \<sigma>"
  proof (rule subst_eq)
    fix x
    assume x: "x \<in> vars e"

    then have exists_nonground
      using is_ground_imp
      by blast

    then show "x \<cdot>v \<mu> \<odot> \<delta> = x \<cdot>v \<sigma>"
      using agree vars x
      by blast
  qed

  then show ?thesis
    unfolding subst_comp_subst .
qed

end

locale generic_subst_update =
  substitution where
    is_ground = is_ground and apply_subst = apply_subst +
  generic_apply_subst_update where
    apply_subst = apply_subst
  for
    is_ground :: "'expr \<Rightarrow> bool" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  assumes
    subst_update [simp]:
      "\<And>x e u \<sigma>. guard \<Longrightarrow> x \<notin> vars e \<Longrightarrow> e \<cdot> \<sigma>\<lbrakk>x := u\<rbrakk> = e \<cdot> \<sigma>" and
    subst_update_twice [simp]:
      "\<And>\<sigma> x a b. guard \<Longrightarrow> is_valid_update x b \<Longrightarrow> (\<sigma>\<lbrakk>x := a\<rbrakk>)\<lbrakk>x := b\<rbrakk> = \<sigma>\<lbrakk>x := b\<rbrakk>" and
    subst_update_apply_subst:
      "\<And>\<sigma> x. guard \<Longrightarrow> \<sigma>\<lbrakk>x := x \<cdot>v \<sigma>\<rbrakk> = \<sigma>" and
    is_valid_update_apply_subst:
      "\<And>x \<sigma>. guard \<Longrightarrow> is_valid_update x (x \<cdot>v \<sigma>)" and
    is_valid_update_sym:
      "\<And>x y. guard \<Longrightarrow> is_valid_update x (y \<cdot>v id_subst) \<Longrightarrow> is_valid_update y (x \<cdot>v id_subst)"
begin

lemmas subst_update_var [simp] = subst_update_same subst_update_other subst_update_apply_subst

end

locale subst_update =
  generic_subst_update where is_valid_update = "\<lambda>_ _. True" and guard = "\<exists>e. \<not>is_ground e"

locale generic_subst_update_eq =
  substitution +
  generic_subst_update where is_ground = is_ground and guard = exists_nonground +
  subst_eq where is_ground = is_ground

locale subst_update_eq = generic_subst_update_eq where is_valid_update = "\<lambda>_ _. True"


subsection \<open>Updates of sets of variables\<close>

text \<open>An operation that updates a substitution on a set of variables at once. It may update any
  set of variables, but only its updates on finite sets are specified, so that it can be built from
  single updates, e.g.\ by choice.\<close>

locale generic_subst_updates =
  generic_subst_update_eq +
  fixes subst_updates (\<open>_\<lbrakk>_ \<mapsto> _\<rbrakk>\<close> [1000, 0, 0] 71)
  assumes
    subst_updates_in [simp]:
      "\<And>\<sigma> X f x. exists_nonground \<Longrightarrow> finite X \<Longrightarrow> x \<in> X \<Longrightarrow> is_valid_update x (f x) \<Longrightarrow>
        x \<cdot>v \<sigma>\<lbrakk>X \<mapsto> f\<rbrakk> = f x" and
    subst_updates_notin [simp]:
      "\<And>\<sigma> X f x. exists_nonground \<Longrightarrow> finite X \<Longrightarrow> x \<notin> X \<Longrightarrow>
        x \<cdot>v \<sigma>\<lbrakk>X \<mapsto> f\<rbrakk> = x \<cdot>v \<sigma>"
begin

lemma redundant_subst_updates [simp]:
  assumes
    exists_nonground and
    "finite X"
    "\<And>x. x \<in> vars e \<Longrightarrow> x \<in> X \<Longrightarrow> f x = x \<cdot>v \<sigma>"
  shows "e \<cdot> \<sigma>\<lbrakk>X \<mapsto> f\<rbrakk> = e \<cdot> \<sigma>"
proof (rule subst_eq)
  fix x
  assume x: "x \<in> vars e"

  show "x \<cdot>v \<sigma>\<lbrakk>X \<mapsto> f\<rbrakk> = x \<cdot>v \<sigma>"
  proof (cases "x \<in> X")
    case True

    then show ?thesis
      using assms x is_valid_update_apply_subst
      by simp
  next
    case False

    then show ?thesis
      using assms
      by simp
  qed
qed

lemma subst_updates_subst:
  assumes
    exists_nonground and
    "finite X"
    "\<And>x. x \<in> vars e \<Longrightarrow> x \<in> X \<and> f x = x \<cdot>v \<sigma>"
  shows "e \<cdot> id_subst\<lbrakk>X \<mapsto> f\<rbrakk> = e \<cdot> \<sigma>"
proof (rule subst_eq)
  fix x
  assume "x \<in> vars e"

  then show "x \<cdot>v id_subst\<lbrakk>X \<mapsto> f\<rbrakk> = x \<cdot>v \<sigma>"
    using assms is_valid_update_apply_subst
    by simp
qed

end

locale renaming_variables =
  substitution +
  is_renaming_imp where is_ground = is_ground +
  assumes
    rename_variables: "\<And>e \<rho>. is_renaming \<rho> \<Longrightarrow> vars (e \<cdot> \<rho>) = rename \<rho> ` (vars e)"
begin

lemma rename_variables_id_subst:
  assumes "is_renaming \<rho>"
  shows "var_subst id_subst ` vars (e \<cdot> \<rho>) = var_subst \<rho> ` (vars e)"
proof (cases exists_nonground)
  case exists_nonground: True

  show ?thesis
    using id_subst_rename[OF exists_nonground assms] image_cong
    unfolding rename_variables[OF assms]
    by fast
next
  case False

  then show ?thesis
    using is_ground_imp
    by simp
qed

lemma renaming_range:
  assumes \<rho>: "is_renaming \<rho>" and x: "x \<in> vars (e \<cdot> \<rho>)"
  shows "x \<cdot>v id_subst \<in> range (var_subst \<rho>)"
  using rename_variables_id_subst[OF \<rho>] x
  by fastforce

lemma renaming_inv_into:
  assumes "is_renaming \<rho>" "x \<in> vars (e \<cdot> \<rho>)"
  shows "inv (var_subst \<rho>) (x \<cdot>v id_subst) \<cdot>v \<rho> = x \<cdot>v id_subst"
  using f_inv_into_f[OF renaming_range[OF assms]] .

lemma renaming_inv_in_vars:
  assumes \<rho>: "is_renaming \<rho>" and x: "x \<in> vars (e \<cdot> \<rho>)"
  shows "inv (var_subst \<rho>) (x \<cdot>v id_subst) \<in> vars e"
proof (cases exists_nonground)
  case True

  then show ?thesis
    using assms rename_variables_id_subst[OF \<rho>]
    by (metis (no_types, lifting) imageI image_inv_f_f is_renaming_imp)
next
  case False

  then show ?thesis
    using x is_ground_imp
    by simp
qed

end

locale generic_create_renaming =
  based_variable_substitution +
  generic_subst_update where is_ground = is_ground and guard = exists_nonground +
  subst_ext where is_ground = is_ground
begin

lemma comp_subst_inv:
  assumes
    exists_nonground: exists_nonground and
    f_X: "f ` X = X" and
    inv: "\<And>x. x \<in> X \<Longrightarrow> g (f x) = x" and
    \<sigma>_X: "\<And>x. x \<in> X \<Longrightarrow> x \<cdot>v \<sigma> = f x \<cdot>v id_subst" and
    \<sigma>: "\<And>x. x \<notin> X \<Longrightarrow> x \<cdot>v \<sigma> = x \<cdot>v id_subst" and
    \<sigma>'_X: "\<And>x. x \<in> X \<Longrightarrow> x \<cdot>v \<sigma>' = g x \<cdot>v id_subst" and
    \<sigma>': "\<And>x. x \<notin> X \<Longrightarrow> x \<cdot>v \<sigma>' = x \<cdot>v id_subst"
  shows "\<sigma> \<odot> \<sigma>' = id_subst"
proof (rule subst_ext[OF exists_nonground])
  fix x

  have base_exists_nonground: base.exists_nonground
    using exists_nonground
    unfolding base_exists_nonground_iff_exists_nonground .

  show "x \<cdot>v \<sigma> \<odot> \<sigma>' = x \<cdot>v id_subst"
  proof (cases "x \<in> X")
    case True

    moreover then have "f x \<in> X"
      using f_X
      by auto

    ultimately show ?thesis
      using \<sigma>_X \<sigma>'_X inv base.apply_subst_subst[OF base_exists_nonground]
      unfolding base.comp_subst_iff[OF base_exists_nonground]
      by simp
  next
    case False

    then show ?thesis
      using \<sigma> \<sigma>' base.apply_subst_subst[OF base_exists_nonground]
      unfolding base.comp_subst_iff[OF base_exists_nonground]
      by simp
  qed
qed

lemma obtain_renaming_of_inj:
  assumes
    exists_nonground: exists_nonground and
    finite_S: "finite S" and
    inj_f: "inj_on f S" and
    fresh: "f ` S \<inter> S = {}" and
    valid_f: "\<And>x. x \<in> S \<Longrightarrow> is_valid_update x (f x \<cdot>v id_subst)"
  obtains \<rho> where
    "is_renaming \<rho>"
    "\<And>x. x \<in> S \<Longrightarrow> x \<cdot>v \<rho> = f x \<cdot>v id_subst"
proof -

  let ?U = "S \<union> f ` S"
  let ?f = "\<lambda>x. if x \<in> S then f x else inv_into S f x"
  let ?g = "\<lambda>x. if x \<in> f ` S then inv_into S f x else f x"

  have finite_U: "finite ?U"
    using finite_S
    by simp

  have f_U: "?f ` ?U = ?U"
  proof (intro equalityI)

    show "?f ` ?U \<subseteq> ?U"
      using inj_f fresh
      by (auto simp: inv_into_into)
  next

    show "?U \<subseteq> ?f ` ?U"
    proof
      fix x
      assume x: "x \<in> ?U"

      show "x \<in> ?f ` ?U"
      proof (cases "x \<in> S")
        case True

        have "?f (f x) = x"
          using inj_f True fresh
          by auto

        then show ?thesis
          using inj_f True fresh
          by (smt (verit, best) Un_iff image_iff)
      next
        case False

        then show ?thesis
          using x
          by auto
      qed
    qed
  qed

  have inv: "?g (?f x) = x" if x: "x \<in> ?U" for x
  proof (cases "x \<in> S")
    case True

    then show ?thesis
      using inj_f True
      by (simp add: f_inv_into_f injD)
  next
    case False

    then show ?thesis
      using x inj_f fresh
      by auto
  qed

  have valid_f_U: "is_valid_update x (?f x \<cdot>v id_subst)" if x: "x \<in> ?U" for x
  proof (cases "x \<in> S")
    case True

    then show ?thesis
      using valid_f
      by simp
  next
    case False

    then show ?thesis
      using x valid_f inj_f inv is_valid_update_sym[OF exists_nonground]
      by force
  qed

  have valid_g_U: "is_valid_update x (?g x \<cdot>v id_subst)" if x: "x \<in> ?U" for x
  proof (cases "x \<in> f ` S")
    case True

    then obtain y where y: "y \<in> S" and x_y: "x = f y"
      by blast

    then have "is_valid_update y (x \<cdot>v id_subst)"
      using valid_f
      by simp

    then have "is_valid_update x (y \<cdot>v id_subst)"
      by (rule is_valid_update_sym[OF exists_nonground])

    then show ?thesis
      using True inj_f y x_y
      by simp
  next
    case False

    then show ?thesis
      using valid_f x False
      by fastforce
  qed

  obtain \<rho> where
    \<rho>_U: "\<And>x. x \<in> ?U \<Longrightarrow> x \<cdot>v \<rho> = ?f x \<cdot>v id_subst" and
    \<rho>: "\<And>x. x \<notin> ?U \<Longrightarrow> x \<cdot>v \<rho> = x \<cdot>v id_subst"
    using obtain_subst_updates[OF finite_U, where f = "\<lambda>x. ?f x \<cdot>v id_subst" and \<sigma> = id_subst]
      exists_nonground valid_f_U
    by metis

  obtain \<rho>' where
    \<rho>'_U: "\<And>x. x \<in> ?U \<Longrightarrow> x \<cdot>v \<rho>' = ?g x \<cdot>v id_subst" and
    \<rho>': "\<And>x. x \<notin> ?U \<Longrightarrow> x \<cdot>v \<rho>' = x \<cdot>v id_subst"
    using obtain_subst_updates[OF finite_U, where f = "\<lambda>x. ?g x \<cdot>v id_subst" and \<sigma> = id_subst]
      exists_nonground valid_g_U
    by metis

  have "is_renaming \<rho>"
    unfolding is_renaming_def
    using comp_subst_inv[OF exists_nonground f_U inv \<rho>_U \<rho> \<rho>'_U \<rho>']
    by blast

  moreover have "x \<cdot>v \<rho> = f x \<cdot>v id_subst" if "x \<in> S" for x
    using \<rho>_U that
    by simp

  ultimately show thesis
    by (rule that)
qed

end

locale create_renaming = generic_create_renaming where is_valid_update = "\<lambda>_ _. True"
begin

sublocale subst_update
  by unfold_locales

end


subsection \<open>Renaming apart\<close>

locale generic_renaming_apart =
  generic_create_renaming +
  is_renaming_imp +
  assumes obtain_fresh_variables:
    "\<And>V W. exists_nonground \<Longrightarrow> finite V \<Longrightarrow> finite W \<Longrightarrow>
      \<exists>f. inj_on f W \<and> f ` W \<inter> (V \<union> W) = {} \<and> (\<forall>y \<in> W. is_valid_update y (f y \<cdot>v id_subst))"
begin

lemma obtain_renames_apart:
  assumes finite_V: "finite V" and finite_W: "finite W"
  obtains \<rho> where "renames_apart \<rho> V W"
proof (cases exists_nonground)
  case False

  then have "renames_apart id_subst V W"
    unfolding renames_apart_def
    using is_renaming_id_subst
    by simp

  then show thesis
    by (rule that)
next
  case exists_nonground: True

  obtain f where
    inj: "inj_on f W" and
    fresh: "f ` W \<inter> (V \<union> W) = {}" and
    valid: "\<And>y. y \<in> W \<Longrightarrow> is_valid_update y (f y \<cdot>v id_subst)"
    using obtain_fresh_variables[OF exists_nonground finite_V finite_W]
    by blast

  have fresh_W: "f ` W \<inter> W = {}"
    using fresh
    by blast

  obtain \<rho> where
    \<rho>: "is_renaming \<rho>" and
    \<rho>_W: "\<And>y. y \<in> W \<Longrightarrow> y \<cdot>v \<rho> = f y \<cdot>v id_subst"
    using obtain_renaming_of_inj[OF exists_nonground finite_W inj fresh_W valid]
    by metis

  have "rename \<rho> y \<notin> V" if y: "y \<in> W" for y
  proof -

    have "rename \<rho> y \<cdot>v id_subst = f y \<cdot>v id_subst"
      using id_subst_rename[OF exists_nonground \<rho>] \<rho>_W[OF y]
      by simp

    then have "rename \<rho> y = f y"
      using inj_id_subst[OF exists_nonground] inj_eq
      by meson

    then show ?thesis
      using fresh y
      by blast
  qed

  then have "renames_apart \<rho> V W"
    unfolding renames_apart_def
    using \<rho>
    by blast

  then show thesis
    by (rule that)
qed

sublocale exists_renaming_apart
proof unfold_locales

  show "\<exists>\<rho>. renames_apart \<rho> V W" if "finite V" and "finite W" for V W
    using that
    by (rule obtain_renames_apart) blast
qed

end

locale renaming_apart =
  create_renaming where vars = vars +
  is_renaming_imp +
  infinite_variables where vars = vars
  for vars :: "'expr \<Rightarrow> 'v set"
begin

sublocale generic_renaming_apart where is_valid_update = "\<lambda>_ _. True"
proof unfold_locales
  fix V W :: "'v set"
  assume exists_nonground: exists_nonground and finite_V: "finite V" and finite_W: "finite W"

  have "infinite (UNIV - (V \<union> W))"
    using infinite_variables[OF exists_nonground] finite_V finite_W
    by (simp add: Diff_infinite_finite)

  then obtain B where B: "B \<subseteq> UNIV - (V \<union> W)" "finite B" "card B = card W"
    by (meson infinite_arbitrarily_large)

  then obtain f where "inj_on f W" and "f ` W \<subseteq> B"
    using inj_on_iff_card_le[OF finite_W]
    by (metis order_refl)

  then show "\<exists>f. inj_on f W \<and> f ` W \<inter> (V \<union> W) = {} \<and> (\<forall>y \<in> W. True)"
    using B
    by blast
qed

end

locale base_substitution =
  substitution where vars = vars and apply_subst = "apply_subst :: 'v \<Rightarrow> 'subst \<Rightarrow> 'base" +
  base_variable_substitution where is_ground = is_ground
  for vars :: "'base \<Rightarrow> 'v set"

locale based_substitution =
  substitution where
    vars = "vars :: 'expr \<Rightarrow> 'v set" and apply_subst = "apply_subst :: 'v \<Rightarrow> 'subst \<Rightarrow> 'base" +
  base: base_substitution where
    subst = "base_subst :: 'base \<Rightarrow> 'subst \<Rightarrow> 'base" and vars = "base_vars :: 'base \<Rightarrow> 'v set" and
    is_ground = base_is_ground +
  based_variable_substitution
  for vars base_vars
begin

sublocale based_substitution_action
  by unfold_locales

definition range_vars :: "'subst \<Rightarrow> 'v set" where
  "range_vars \<sigma> = (\<Union>(base_vars ` subst_range \<sigma>))"

lemma range_vars_id_subst [simp]: "range_vars id_subst = {}"
  unfolding range_vars_def
  by simp

lemma subst_domain_comp_subst:
  assumes exists_nonground
  shows "subst_domain (\<sigma> \<odot> \<tau>) \<subseteq> subst_domain \<sigma> \<union> subst_domain \<tau>"
proof
  fix x
  assume x: "x \<in> subst_domain (\<sigma> \<odot> \<tau>)"

  have base_exists_nonground: base.exists_nonground
    using assms
    unfolding base_exists_nonground_iff_exists_nonground .

  show "x \<in> subst_domain \<sigma> \<union> subst_domain \<tau>"
    using x base.comp_subst_iff[OF base_exists_nonground]
      base.apply_subst_subst[OF base_exists_nonground]
    unfolding subst_domain_def
    by auto
qed

end

context base_substitution
begin

sublocale_ext based_substitution
  via base_substitution
  by unfold_locales auto

end

text \<open>The expressions of a based substitution can be a view of the base that keeps all variables,
  e.g.\ the expressions of one sort among the sorted expressions. Then the view embeds the
  expressions in the base: it commutes with substitution and reflects equality.\<close>

locale based_substitution_all_vars_view =
  based_substitution +
  base: generic_abstract_substitution_view where
    subst = base_subst and is_ground = base_is_ground and view_subst = subst and
    view_is_ground = is_ground +
  assumes base_vars_from_view: "\<And>e. base_vars (from_view e) = vars e"
begin

lemma from_view_subst: "from_view (e \<cdot> \<sigma>) = from_view e \<cdot>b \<sigma>"
  unfolding base.view_subst_eq
  by (simp add: base.is_viewable_subst)

lemma base_is_unifier_set_from_view:
  "base.is_unifier_set \<sigma> {{from_view e, from_view e'}} \<longleftrightarrow> is_unifier_set \<sigma> {{e, e'}}"
  unfolding base.is_unifier_set_two_iff from_view_subst[symmetric]
  by auto

end


section \<open>Properties of substitutions on base expressions\<close>

locale generic_based_subst_update =
  based_substitution +
  generic_subst_update where guard = exists_nonground
begin

lemma id_subst_subst_update:
  assumes exists_nonground and "is_valid_update x u"
  shows "(x \<cdot>v id_subst) \<cdot>b \<sigma>\<lbrakk>x := u\<rbrakk> = u"
  using assms base.apply_subst_subst subst_update_var(1) base_exists_nonground_iff_exists_nonground
  by simp

end

locale generic_ground_subst_update =
  generic_based_subst_update +
  assumes ground_subst_update [simp]:
    "\<And>e \<gamma> x u. is_valid_update x u \<Longrightarrow> base_is_ground u \<Longrightarrow> is_ground (e \<cdot> \<gamma>) \<Longrightarrow>
      is_ground (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>)"

locale ground_subst_update =
  subst_update +
  generic_ground_subst_update where is_valid_update = "\<lambda>_ _. True"

locale_ext base_ground_subst_update =
  base_substitution +
  ground_subst_update
  via base_substitution

locale vars_id_subst =
  base_substitution +
  assumes vars_id_subst: "\<And>x. exists_nonground \<Longrightarrow> vars (x \<cdot>v id_subst) = {x}"

locale_ext vars_subst =
  based_substitution +
  is_ground_iff +
  base: vars_id_subst +
  base: is_ground_iff
  via base: base_substitution +
  assumes vars_subst: "\<And>e \<sigma>. vars (e \<cdot> \<sigma>) = \<Union> (base_vars ` var_subst \<sigma> ` vars e)"
begin

sublocale vars_grounded_iff_is_grounding
proof unfold_locales
  fix e \<sigma>
  assume "\<forall>y \<in> vars e. base_is_ground (y \<cdot>v \<sigma>)"

  then show "is_ground (e \<cdot> \<sigma>)"
    using vars_subst is_ground_iff base.is_ground_imp
    by simp
next
  fix e \<gamma> x
  assume "is_ground (e \<cdot> \<gamma>)" "x \<in> vars e"

  then show "base_is_ground (x \<cdot>v \<gamma>)"
    using vars_subst is_ground_imp base.is_ground_if_no_vars
    by fast
qed

lemma vars_subst_subset: "vars (e \<cdot> \<sigma>) \<subseteq> (vars e - subst_domain \<sigma>) \<union> range_vars \<sigma>"
proof (rule subsetI)
  fix x
  assume "x \<in> vars (e \<cdot> \<sigma>)"

  then obtain y where y: "y \<in> vars e" and x: "x \<in> base_vars (y \<cdot>v \<sigma>)"
    unfolding vars_subst
    by blast

  show "x \<in> (vars e - subst_domain \<sigma>) \<union> range_vars \<sigma>"
  proof (cases "y \<in> subst_domain \<sigma>")
    case True

    then have "y \<cdot>v \<sigma> \<in> subst_range \<sigma>"
      by fast

    then show ?thesis
      using x
      unfolding range_vars_def
      by blast
  next
    case False

    then have "x = y"
      using x base.vars_id_subst y vars_subst[of e id_subst] base.is_ground_iff
      unfolding subst_id_subst subst_domain_def
      by auto

    then show ?thesis
      using y False
      by force
  qed
qed

text \<open>A substitution that is absorbed by a substitution \<open>\<tau>\<close> introduces no variables outside the
  domain and range of \<open>\<tau>\<close>.\<close>

lemma vars_subst_subset_if_absorbed:
  assumes
    absorb: "\<mu> \<odot> \<tau> = \<tau>" and
    domain: "subst_domain \<tau> \<subseteq> V" and
    range: "range_vars \<tau> \<subseteq> V"
  shows "vars (e \<cdot> \<mu>) \<subseteq> vars e \<union> V"
proof
  fix x
  assume x: "x \<in> vars (e \<cdot> \<mu>)"

  show "x \<in> vars e \<union> V"
  proof (rule ccontr)
    assume x_not_in: "x \<notin> vars e \<union> V"

    have base_exists_nonground: base.exists_nonground
      using x is_ground_imp base_exists_nonground_iff_exists_nonground
      by blast

    have "x \<cdot>v \<tau> = x \<cdot>v id_subst"
      using x_not_in domain
      unfolding subst_domain_def
      by blast

    then have "x \<in> vars (e \<cdot> \<mu> \<cdot> \<tau>)"
      using x base.vars_id_subst[OF base_exists_nonground]
      unfolding vars_subst[of "e \<cdot> \<mu>" \<tau>]
      by force

    then have "x \<in> vars (e \<cdot> \<tau>)"
      unfolding subst_comp_subst[symmetric] absorb .

    then show False
      using vars_subst_subset[of e \<tau>] x_not_in domain range
      by blast
  qed
qed

end

locale generic_vars_subst_update =
  based_substitution +
  vars_subst +
  generic_subst_update where guard = exists_nonground
begin

sublocale generic_ground_subst_update
proof unfold_locales
  fix e \<gamma> x u
  assume valid: "is_valid_update x u" and u: "base_is_ground u" and e: "is_ground (e \<cdot> \<gamma>)"

  show "is_ground (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>)"
  proof (cases "x \<in> vars e")
    case True

    then show ?thesis
      using e subst_update_var(1,2) u valid vars_grounded_iff_is_grounding
      by metis
  next
    case False

    then show ?thesis
      using subst_update(1) e
      by (cases exists_nonground) auto
  qed
qed

lemma vars_id_subst_update:
  assumes "is_valid_update x u"
  shows "vars (e \<cdot> id_subst\<lbrakk>x := u\<rbrakk>) \<subseteq> vars e \<union> base_vars u"
proof (cases exists_nonground)
  case exists_nonground: True

  show ?thesis
  proof (rule subsetI)
    fix y
    assume "y \<in> vars (e \<cdot> id_subst\<lbrakk>x := u\<rbrakk>)"

    then show "y \<in> vars e \<union> base_vars u"
      using assms exists_nonground subst_id_subst subst_update_var(1, 2) vars_subst
      by (smt (verit, del_insts) UN_iff UnCI image_iff)
  qed
next
  case False

  then show ?thesis
    by simp
qed

end

locale vars_subst_update = generic_vars_subst_update where is_valid_update = "\<lambda>_ _. True"
begin

sublocale ground_subst_update
  by unfold_locales

end

locale_ext base_vars_subst =
  base_substitution +
  vars_subst
  via base_substitution
begin

lemma range_vars_comp_subst: "range_vars (\<sigma> \<odot> \<tau>) \<subseteq> range_vars \<sigma> \<union> range_vars \<tau>"
proof
  fix x
  assume "x \<in> range_vars (\<sigma> \<odot> \<tau>)"

  then obtain y where y: "y \<in> subst_domain (\<sigma> \<odot> \<tau>)" and x: "x \<in> vars (y \<cdot>v \<sigma> \<odot> \<tau>)"
    unfolding range_vars_def
    by blast

  then have exists_nonground: exists_nonground
    using is_ground_imp
    by blast

  have x': "x \<in> vars (y \<cdot>v \<sigma> \<cdot> \<tau>)"
    using x
    unfolding comp_subst_iff[OF exists_nonground] .

  show "x \<in> range_vars \<sigma> \<union> range_vars \<tau>"
  proof (cases "y \<in> subst_domain \<sigma>")
    case True

    then have "vars (y \<cdot>v \<sigma>) \<subseteq> range_vars \<sigma>"
      unfolding range_vars_def
      by blast

    then show ?thesis
      using x' vars_subst_subset[of "y \<cdot>v \<sigma>" \<tau>]
      by blast
  next
    case False

    then have "y \<cdot>v \<sigma> = y \<cdot>v id_subst"
      unfolding subst_domain_def
      by blast

    then have "y \<cdot>v \<sigma> \<odot> \<tau> = y \<cdot>v \<tau>"
      using comp_subst_iff[OF exists_nonground] apply_subst_subst[OF exists_nonground]
      by simp

    then have "y \<in> subst_domain \<tau>" and "x \<in> vars (y \<cdot>v \<tau>)"
      using y x
      unfolding subst_domain_def
      by simp_all

    then show ?thesis
      unfolding range_vars_def
      by blast
  qed
qed

end


section \<open>Substitutions of a single binding\<close>

text \<open>The laws of a substitution of a single binding on expressions, variables and unifiers, derived
  from its laws on the variables in @{locale generic_apply_subst_of}.\<close>

locale generic_subst_of =
  subst_eq +
  generic_apply_subst_of where guard = exists_nonground
begin

lemma subst_subst_of_absorb:
  assumes x: "x \<notin> vars e" and valid: "is_valid_update x u"
  shows "e \<cdot> subst_of x u = e"
proof (cases exists_nonground)
  case exists_nonground: True

  have "e \<cdot> subst_of x u = e \<cdot> id_subst"
  proof (rule subst_eq)
    fix y
    assume "y \<in> vars e"

    then have "y \<noteq> x"
      using x
      by blast

    with exists_nonground show "y \<cdot>v subst_of x u = y \<cdot>v id_subst"
      using valid
      by (rule subst_of_other)
  qed

  then show ?thesis
    by simp
next
  case False

  then show ?thesis
    by simp
qed

end

locale generic_vars_subst_of =
  vars_subst +
  generic_apply_subst_of where guard = exists_nonground
begin

lemma subst_domain_subst_of:
  assumes exists_nonground and "is_valid_update x u"
  shows "subst_domain (subst_of x u) = (if u = x \<cdot>v id_subst then {} else {x})"
proof -

  have "y \<cdot>v subst_of x u = y \<cdot>v id_subst \<longleftrightarrow> y \<noteq> x \<or> u = x \<cdot>v id_subst" for y
    using assms subst_of_same subst_of_other
    by (cases "y = x") auto

  then show ?thesis
    unfolding subst_domain_def
    by auto
qed

lemma range_vars_subst_of:
  assumes valid: "is_valid_update x u"
  shows "range_vars (subst_of x u) \<subseteq> base_vars u"
proof (cases exists_nonground)
  case True

  then show ?thesis
    using valid subst_of_same
    unfolding range_vars_def subst_domain_subst_of[OF True valid]
    by auto
next
  case False

  then have "\<And>b. base_vars b = {}"
    using base.is_ground_imp base_exists_nonground_iff_exists_nonground
    by blast

  then show ?thesis
    unfolding range_vars_def
    by simp
qed

end

locale generic_base_subst_of =
  base_substitution +
  subst_ext +
  generic_subst_of
begin

lemma comp_subst_subst_of_absorb:
  assumes exists_nonground and "is_valid_update x u" and "x \<cdot>v \<tau> = u \<cdot> \<tau>"
  shows "subst_of x u \<odot> \<tau> = \<tau>"
proof (rule subst_ext[OF assms(1)])
  fix y

  show "y \<cdot>v subst_of x u \<odot> \<tau> = y \<cdot>v \<tau>"
    using assms subst_of_same subst_of_other comp_subst_iff apply_subst_subst
    by (cases "y = x") simp_all
qed

text \<open>Variable elimination: binding a variable that does not occur in an expression to it turns an
  IMGU of the remaining sets into an IMGU of all of them.\<close>

lemma is_imgu_subst_of:
  assumes
    exists_nonground: exists_nonground and
    valid: "is_valid_update x u" and
    x: "x \<notin> vars u" and
    imgu: "is_imgu \<delta> ((\<lambda>X. subst_set X (subst_of x u)) ` XX)"
  shows "is_imgu (subst_of x u \<odot> \<delta>) (insert {x \<cdot>v id_subst, u} XX)"
proof (unfold is_imgu_def, intro conjI allI impI)

  have "x \<cdot>v id_subst \<cdot> subst_of x u = u \<cdot> subst_of x u"
    using
      apply_subst_subst[OF exists_nonground] subst_of_same[OF exists_nonground valid]
      subst_subst_of_absorb[OF x valid]
    by simp

  moreover have "is_unifier_set (subst_of x u \<odot> \<delta>) XX"
    using imgu
    unfolding is_imgu_def is_unifier_set_subst_set
    by blast

  ultimately show "is_unifier_set (subst_of x u \<odot> \<delta>) (insert {x \<cdot>v id_subst, u} XX)"
    by (simp add: is_unifier_set_insert)
next
  fix \<tau>
  assume "is_unifier_set \<tau> (insert {x \<cdot>v id_subst, u} XX)"

  then have unifier: "x \<cdot>v \<tau> = u \<cdot> \<tau>" and XX: "is_unifier_set \<tau> XX"
    using apply_subst_subst[OF exists_nonground]
    by (simp_all add: is_unifier_set_insert)

  have absorb: "subst_of x u \<odot> \<tau> = \<tau>"
    using exists_nonground valid unifier
    by (rule comp_subst_subst_of_absorb)

  have "\<delta> \<odot> \<tau> = \<tau>"
    using imgu XX absorb
    unfolding is_imgu_def is_unifier_set_subst_set
    by auto

  then show "subst_of x u \<odot> \<delta> \<odot> \<tau> = \<tau>"
    using absorb
    by (simp add: assoc)
qed

end

locale range_vars_subset_if_is_imgu = base_vars_subst +
  assumes range_vars_subset_if_is_imgu:
    "\<And>\<mu> EE. is_imgu \<mu> EE \<Longrightarrow> finite EE \<Longrightarrow> \<forall>E \<in> EE. finite E \<Longrightarrow>
      range_vars \<mu> \<subseteq> (\<Union>e\<in>\<Union>EE. vars e)"
begin

sublocale_ext variables_in_base_imgu
  via substitution_action \<mapsto> base: substitution_action
  using range_vars_subset_if_is_imgu vars_subst_subset
  by unfold_locales fastforce

end

locale_ext base_variables_in_base_imgu =
  base_substitution where vars = "vars :: 'expr \<Rightarrow> 'v set" +
  subst_update +
  finite_vars +
  infinite_variables +
  vars_subst +
  subst_reflects_variables
  via base_substitution
begin

lemma imgu_subst_domain_subset:
  assumes imgu: "is_imgu \<mu> EE"
  shows "subst_domain \<mu> \<subseteq> \<Union> (vars ` \<Union>EE)"
proof (intro Set.subsetI)
  fix x
  assume "x \<in> subst_domain \<mu>"

  then have x_\<mu>: "x \<cdot>v \<mu> \<noteq> x \<cdot>v id_subst"
    unfolding subst_domain_def
    by auto

  then have exists_nonground: exists_nonground
    using imgu
    unfolding is_imgu_def
    using is_ground_set_def right_neutral subst_set_ident_if_ground
    by (metis is_unifier_def is_unifier_set_def)

  show "x \<in> \<Union>(vars ` \<Union>EE)"
  proof (rule ccontr)
    assume x: "x \<notin> \<Union>(vars ` \<Union>EE)"

    define \<tau> where
      "\<tau> \<equiv> \<mu>\<lbrakk>x := x \<cdot>v id_subst\<rbrakk>"

    have "x \<cdot>v \<mu> \<odot> \<tau> \<noteq> x \<cdot>v \<tau>"
    proof (cases "\<exists>y. x \<cdot>v \<mu> = y \<cdot>v id_subst")
      case True

      then obtain y where y: "x \<cdot>v \<mu> = y \<cdot>v id_subst"
        by auto

      then have "x \<noteq> y"
        using x_\<mu>
        by blast

      moreover have "y \<cdot>v \<mu> \<noteq> x \<cdot>v id_subst"
      proof (rule notI)
        assume y_\<mu>: "y \<cdot>v \<mu> = x \<cdot>v id_subst"

        then show False
          using exists_nonground imgu x_\<mu> y_\<mu> apply_subst_subst comp_subst_iff
          unfolding is_imgu_def
          by metis
      qed

      ultimately show ?thesis
        using exists_nonground
        unfolding comp_subst_iff[OF exists_nonground] y \<tau>_def
        by (metis apply_subst_subst subst_update_var(1,2))
    next
      case False

      then show ?thesis
        unfolding \<tau>_def comp_subst_iff[OF exists_nonground]
        using subst_to_var_imp_var exists_nonground
        by (metis subst_update_var(1))
    qed

    then have "\<mu> \<odot> \<tau> \<noteq> \<tau>"
      by metis

    moreover have "is_unifier_set \<tau> EE"
      using imgu x
      unfolding is_imgu_def \<tau>_def is_unifier_set_def is_unifier_def subst_set_def
      by (smt (verit, ccfv_threshold) UN_iff UnionI all_subst_ident_if_ground image_cong
          subst_update)

    ultimately show False
      using imgu
      unfolding is_imgu_def
      by auto
  qed
qed

lemma imgu_subst_domain_finite:
  assumes imgu: "is_imgu \<mu> EE" and finite_E: "\<forall>E \<in> EE. finite E" and finite_EE: "finite EE"
  shows "finite (subst_domain \<mu>)"
  using imgu_subst_domain_subset[OF imgu] finite_EE finite_E finite_vars
  by (metis finite_Union finite_UN_I infinite_super)

lemma imgu_range_vars_finite:
  assumes imgu: "is_imgu \<mu> EE" and finite_E: "\<forall>X \<in> EE. finite X" and finite_EE: "finite EE"
  shows "finite (range_vars \<mu>)"
  using imgu_subst_domain_finite[OF assms] finite_vars
  unfolding range_vars_def
  by blast

lemma imgu_range_vars_vars_subset:
  assumes imgu: "is_imgu \<mu> EE" and finite_E: "\<forall>E \<in> EE. finite E" and finite_EE: "finite EE"
  shows "\<Union>(vars ` subst_set (\<Union>EE) \<mu>) \<subseteq> \<Union>(vars ` \<Union>EE)"
proof (cases exists_nonground)
  case exists_nonground: True

  show ?thesis
  proof (intro Set.subsetI)
    fix y
    assume y: "y \<in> \<Union> (vars ` subst_set (\<Union> EE) \<mu>)"

    then obtain x where
      x: "x \<in> \<Union>(vars ` \<Union> EE)" "y \<in> vars (x \<cdot>v \<mu>)"
      using vars_subst
      unfolding subst_set_def
      by auto

    have exists_fresh: "infinite X \<Longrightarrow> finite Y \<Longrightarrow> \<exists>x \<in> X. x \<notin> Y" for X Y :: "'v set"
      by (meson infinite_super subset_eq)

    obtain z where z: "z \<notin> range_vars \<mu>" "z \<notin> subst_domain \<mu>"
      using
        exists_fresh[of _ "range_vars \<mu> \<union> subst_domain \<mu>"]
        imgu_subst_domain_finite[OF assms]
        imgu_range_vars_finite[OF assms]
        infinite_variables[OF exists_nonground]
      using x(2)
      by blast

    define \<tau> where
      "\<tau> \<equiv> id_subst\<lbrakk>y := z \<cdot>v id_subst\<rbrakk> \<odot> \<mu>"

    have "y \<in> \<Union> (vars ` \<Union> EE)"

    proof (rule ccontr)
      assume y': "y \<notin> \<Union> (vars ` \<Union> EE)"

      then have x_neq_y: "x \<noteq> y"
        using x
        by auto

      have "x \<cdot>v \<mu> \<odot> \<tau> \<noteq> x \<cdot>v \<tau>"
      proof -

        have "\<forall>x. x \<cdot>v \<mu> = x \<cdot>v id_subst \<or> z \<notin> vars (x \<cdot>v \<mu>)"
          using range_vars_def subst_domain_def z(1)
          by auto

        then have "z \<notin> vars (x \<cdot>v \<mu>)"
          using x(2) x_neq_y is_ground_iff
          unfolding range_vars_def subst_domain_def
          by (metis base.vars_id_subst empty_iff insert_iff)

        moreover have "z \<in> vars (x \<cdot>v \<mu> \<cdot> id_subst\<lbrakk>y := z \<cdot>v id_subst\<rbrakk>)"
          using x(2) base.vars_id_subst subst_update_same is_ground_iff
          unfolding vars_subst
          by (metis UN_iff all_not_in_conv insertCI rev_image_eqI)

        then have "z \<in> vars (x \<cdot>v \<mu> \<cdot> id_subst\<lbrakk>y := z \<cdot>v id_subst\<rbrakk> \<cdot> \<mu>)"
          using z(2) base.vars_id_subst is_ground_iff
          unfolding range_vars_def subst_domain_def vars_subst
          by fastforce

        ultimately show ?thesis
          using x_neq_y is_ground_iff
          unfolding \<tau>_def comp_subst_iff
          by (metis apply_subst_subst subst_comp_subst subst_update_var(2))
      qed

      then have "\<mu> \<odot> \<tau> \<noteq> \<tau>"
        by metis

      moreover have "is_unifier_set \<tau> EE"
        using imgu exists_nonground y'
        unfolding is_imgu_def \<tau>_def is_unifier_set_def is_unifier_def subst_set_def
        by simp

      ultimately show False
        using imgu
        unfolding is_imgu_def
        by auto
    qed

    then show "y \<in> \<Union> (vars ` \<Union> EE)"
      by (smt (verit, best) UN_iff x(2))
  qed
next
  case False

  then show ?thesis
    by (simp add: subst_set_def)
qed

sublocale_ext range_vars_subset_if_is_imgu
  via base_substitution
proof unfold_locales
  fix \<mu> EE
  assume imgu: "is_imgu \<mu> EE" and finite: "finite EE" "\<forall>E \<in> EE. finite E"

  have "range_vars \<mu> = (\<Union>x \<in> subst_domain \<mu>. vars (x \<cdot>v \<mu>))"
    by (simp add: range_vars_def)

  also have "\<dots> \<subseteq> \<Union>(vars ` subst_set (\<Union>EE) \<mu>)"
    using imgu_subst_domain_subset[OF imgu] subsetD vars_subst
    unfolding subst_set_def
    by fastforce

  also have "\<dots> \<subseteq> (\<Union>e\<in>\<Union>EE. vars e)"
    using imgu_range_vars_vars_subset[OF imgu finite(2,1)] .

  finally show "range_vars \<mu> \<subseteq> (\<Union>e\<in>\<Union>EE. vars e)" .
qed

end


section \<open>Properties of full views\<close>

text \<open>The expressions of a full view keep the variables of the base expressions they view, and the
  view commutes with substitution and reflects equality. So the variable laws of the base hold for
  them.\<close>

locale_ext vars_subst_view =
  based_substitution_all_vars_view +
  base: base_vars_subst
  via base: base_substitution
begin

sublocale vars_subst
proof unfold_locales

  show "is_ground e" if "vars e = {}" for e
    using that
    unfolding base.view_is_ground_eq base_vars_from_view[symmetric]
    by (rule base.is_ground_if_no_vars)
next

  show "vars (e \<cdot> \<sigma>) = \<Union> (base_vars ` var_subst \<sigma> ` vars e)" for e \<sigma>
    unfolding base_vars_from_view[symmetric] from_view_subst
    by (rule base.vars_subst)
qed

end

locale_ext subst_eq_view =
  based_substitution_all_vars_view +
  base: subst_eq
  via base: substitution
begin

sublocale subst_eq
proof unfold_locales
  fix e \<sigma> \<sigma>'
  assume "\<And>x. x \<in> vars e \<Longrightarrow> x \<cdot>v \<sigma> = x \<cdot>v \<sigma>'"

  then have "from_view e \<cdot>b \<sigma> = from_view e \<cdot>b \<sigma>'"
    unfolding base_vars_from_view[symmetric]
    by (rule base.subst_eq)

  then have "from_view (e \<cdot> \<sigma>) = from_view (e \<cdot> \<sigma>')"
    unfolding from_view_subst .

  then show "e \<cdot> \<sigma> = e \<cdot> \<sigma>'"
    by (metis base.view.to_from)
qed

end

locale_ext renaming_variables_view =
  based_substitution_all_vars_view +
  base: renaming_variables
  via base: substitution
begin

sublocale renaming_variables
proof unfold_locales

  show "inj (var_subst \<rho>) \<and> (\<forall>x. \<exists>x'. x \<cdot>v \<rho> = x' \<cdot>v id_subst)"
    if "exists_nonground" and "is_renaming \<rho>" for \<rho>
    using base.is_renaming_imp[of \<rho>] that
    unfolding base_exists_nonground_iff_exists_nonground
    by blast
next

  show "vars (e \<cdot> \<rho>) = rename \<rho> ` vars e" if "is_renaming \<rho>" for e \<rho>
    unfolding base_vars_from_view[symmetric] from_view_subst
    using that
    by (rule base.rename_variables)
qed

end

locale_ext finite_vars_view =
  based_substitution_all_vars_view +
  base: finite_vars
  via base: substitution_action
begin

sublocale finite_vars
proof unfold_locales

  show "finite (vars e)" for e
    unfolding base_vars_from_view[symmetric]
    by (rule base.finite_vars)
qed

end

text \<open>The updates of the base carry over to the viewed expressions. The variables of the viewed
  expressions are the variables whose base expression is viewable, e.g.\ the variables of the
  viewed sort. Exactly these variables can be updated with viewed expressions.\<close>

locale_ext subst_update_view =
  based_substitution_all_vars_view +
  base: generic_ground_subst_update
  via base: based_substitution \<mapsto> based_substitution +
  assumes is_valid_update_from_view_iff:
    "\<And>x e. exists_nonground \<Longrightarrow> is_valid_update x (from_view e) \<longleftrightarrow> is_viewable (x \<cdot>v id_subst)"
begin

sublocale generic_ground_subst_update
proof unfold_locales
  fix x e u \<sigma>
  assume exists_nonground and "x \<notin> vars e"

  then have "from_view e \<cdot>b \<sigma>\<lbrakk>x := u\<rbrakk> = from_view e \<cdot>b \<sigma>"
    unfolding base_vars_from_view[symmetric] base_exists_nonground_iff_exists_nonground[symmetric]
    by (rule base.subst_update)

  then show "e \<cdot> \<sigma>\<lbrakk>x := u\<rbrakk> = e \<cdot> \<sigma>"
    unfolding from_view_subst[symmetric]
    by simp
next
  fix e \<gamma> x u
  assume "is_valid_update x u" "base_is_ground u" "is_ground (e \<cdot> \<gamma>)"

  then show "is_ground (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>)"
    unfolding base.view_is_ground_eq from_view_subst
    by (rule base.ground_subst_update)
qed (simp_all add: base_exists_nonground_iff_exists_nonground[symmetric]
      base.is_valid_update_apply_subst base.is_valid_update_sym)

lemma is_viewable_var_if_is_valid_update:
  assumes "exists_nonground" "is_valid_update x b" "is_viewable b"
  shows "is_viewable (x \<cdot>v id_subst)"
  using assms is_valid_update_from_view_iff base.view.from_to
  by metis

lemma is_viewable_var_if_is_viewable_apply_subst:
  assumes exists_nonground "is_viewable (x \<cdot>v \<sigma>)"
  shows "is_viewable (x \<cdot>v id_subst)"
  using assms is_viewable_var_if_is_valid_update is_valid_update_apply_subst
  by blast

end

text \<open>A variable of the view occurs only in viewable expressions: an expression that contains a
  variable whose base expression is viewable is viewable itself. This rules out expressions outside
  the view that contain variables of the view, e.g.\ types that contain term variables, as
  dependent types do.\<close>

locale is_viewable_if_view_var =
  based_substitution_all_vars_view +
  assumes is_viewable_if_view_var:
    "\<And>b x. x \<in> base_vars b \<Longrightarrow> is_viewable (x \<cdot>v id_subst) \<Longrightarrow> is_viewable b"

text \<open>A variable of the view exists: a variable whose base expression is viewable, and a term that
  is not ground. Only with such a variable do the laws of an evaluation relate the value of a ground
  term to the values of its subterms.\<close>

locale view_var =
  based_substitution_all_vars_view +
  assumes
    exists_nonground_view: exists_nonground and
    exists_view_var: "\<exists>x. is_viewable (x \<cdot>v id_subst)"

text \<open>Over the same variables, the image of a variable is that variable, if there are variables.
  Then a variable is substituted by the image of its substitute.\<close>

locale base_substitution_homomorphism =
  substitution_action_homomorphism +
  base_substitution +
  target: base_substitution where
    comp_subst = comp_subst' and id_subst = id_subst' and subst = subst' and
    is_ground = is_ground' and vars = vars' and apply_subst = apply_subst'
  for apply_subst' +
  assumes embed_var:
    "\<And>x. exists_nonground \<Longrightarrow> embed (apply_subst x id_subst) = apply_subst' x id_subst'"
begin

lemma apply_subst_embed:
  assumes exists_nonground
  shows "apply_subst' x (subst_embed \<sigma>) = embed (apply_subst x \<sigma>)"
  using
    assms apply_subst_subst embed_subst embed_var target.apply_subst_subst target_exists_nonground
  by metis

end


subsection \<open>Evaluation of base expressions\<close>

text \<open>An evaluation gives every base expression a value in a carrier \<^typ>\<open>'a\<close>, given a value for
  every variable.\<close>

locale evaluation =
  base_substitution where subst = subst and vars = vars and apply_subst = apply_subst
  for
    subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>\<close> 69) and
    vars :: "'base \<Rightarrow> 'v set" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  fixes
    eval :: "'base \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" and
    is_valid_value :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
  assumes
    eval_var:
      "\<And>x \<alpha>. exists_nonground \<Longrightarrow> is_valid_value x (\<alpha> x) \<Longrightarrow> eval (x \<cdot>v id_subst) \<alpha> = \<alpha> x" and
    eval_subst:
      "\<And>e \<sigma> \<alpha>. (\<And>x. x \<in> vars (e \<cdot> \<sigma>) \<Longrightarrow> is_valid_value x (\<alpha> x)) \<Longrightarrow>
        eval (e \<cdot> \<sigma>) \<alpha> = eval e (\<lambda>x. eval (x \<cdot>v \<sigma>) \<alpha>)" and
    eval_cong: "\<And>e \<alpha> \<alpha>'. (\<And>x. x \<in> vars e \<Longrightarrow> \<alpha> x = \<alpha>' x) \<Longrightarrow> eval e \<alpha> = eval e \<alpha>'" and
    is_valid_value_eval:
      "\<And>x \<sigma> \<alpha>. exists_nonground \<Longrightarrow> (\<And>y. y \<in> vars (x \<cdot>v \<sigma>) \<Longrightarrow> is_valid_value y (\<alpha> y)) \<Longrightarrow>
        is_valid_value x (eval (x \<cdot>v \<sigma>) \<alpha>)"
begin

lemma eval_ground:
  assumes "is_ground e"
  shows "eval e \<alpha> = eval e \<alpha>'"
  using is_ground_imp[OF assms]
  by (blast intro: eval_cong)

end


subsection \<open>Wellfounded strict generalization\<close>

text \<open>A size of the expressions that does not decrease under substitutions and stays the same only
  if the substitution maps the variables of the expression to variables. It bounds the number of
  variables, e.g.\ the number of symbols of a term, where a variable counts less than every other
  symbol.\<close>

locale generalization_size =
  based_substitution where vars = vars
  for vars :: "'expr \<Rightarrow> 'v set" +
  fixes expr_size :: "'expr \<Rightarrow> nat"
  assumes
    expr_size_subst: "\<And>e \<sigma>. expr_size e \<le> expr_size (e \<cdot> \<sigma>)" and
    is_Var_if_expr_size_subst:
      "\<And>e \<sigma> x. expr_size (e \<cdot> \<sigma>) = expr_size e \<Longrightarrow> x \<in> vars e \<Longrightarrow> base.is_Var (x \<cdot>v \<sigma>)" and
    card_vars_le_expr_size: "\<And>e. card (vars e) \<le> expr_size e"

locale_ext base_generalization_size =
  base_substitution +
  generalization_size
  via base_substitution

text \<open>An instance of the same size only identifies variables. So a strict instance is bigger or has
  fewer variables, and strict generalization is wellfounded.\<close>

locale wellfounded_generalization =
  generalization_size +
  vars_subst +
  finite_vars +
  generic_subst_update_eq
begin

lemma strictly_generalizes_expr_size:
  assumes "strictly_generalizes e e'"
  shows
    "expr_size e < expr_size e' \<or> expr_size e = expr_size e' \<and> card (vars e') < card (vars e)"
proof -

  obtain \<sigma> where e': "e' = e \<cdot> \<sigma>" and not_generalizes: "\<not> generalizes e' e"
    using assms
    unfolding strictly_generalizes_def generalizes_def
    by blast

  have "card (vars e') < card (vars e)" if expr_size: "expr_size e' = expr_size e"
  proof -

    have exists_nonground: exists_nonground
    proof (rule ccontr)
      assume "\<not> exists_nonground"

      then have "e' = e"
        unfolding e'
        by simp

      then show False
        using not_generalizes generalizes.refl
        by simp
    qed

    then have base_exists_nonground: base.exists_nonground
      unfolding base_exists_nonground_iff_exists_nonground .

    have "\<forall>x \<in> vars e. base.is_Var (x \<cdot>v \<sigma>)"
      using is_Var_if_expr_size_subst expr_size
      unfolding e'
      by blast

    then obtain f where f: "\<And>x. x \<in> vars e \<Longrightarrow> x \<cdot>v \<sigma> = f x \<cdot>v id_subst"
      by metis

    have vars_e': "vars e' = f ` vars e"
      using f base.vars_id_subst[OF base_exists_nonground]
      unfolding e' vars_subst
      by auto

    have "card (vars e') \<noteq> card (vars e)"
    proof
      assume "card (vars e') = card (vars e)"

      then have inj: "inj_on f (vars e)"
        unfolding vars_e'
        by (rule eq_card_imp_inj_on[OF finite_vars])

      obtain \<sigma>' where
        \<sigma>': "\<And>y. y \<in> f ` vars e \<Longrightarrow> is_valid_update y (inv_into (vars e) f y \<cdot>v id_subst) \<Longrightarrow>
          y \<cdot>v \<sigma>' = inv_into (vars e) f y \<cdot>v id_subst"
        using
          obtain_subst_updates[OF finite_imageI[OF finite_vars[of e]],
            where f = "\<lambda>y. inv_into (vars e) f y \<cdot>v id_subst"]
          exists_nonground
        by metis

      have "x \<cdot>v \<sigma> \<odot> \<sigma>' = x \<cdot>v id_subst" if x: "x \<in> vars e" for x
      proof -

        have "is_valid_update (f x) (x \<cdot>v id_subst)"
          using is_valid_update_apply_subst[OF exists_nonground, of x \<sigma>]
            is_valid_update_sym[OF exists_nonground]
          unfolding f[OF x]
          by blast

        then have "f x \<cdot>v \<sigma>' = x \<cdot>v id_subst"
          using \<sigma>' inj x
          by simp

        then show ?thesis
          using f[OF x] base.comp_subst_iff[OF base_exists_nonground]
            base.apply_subst_subst[OF base_exists_nonground]
          by simp
      qed

      then have "e' \<cdot> \<sigma>' = e"
        using subst_eq[of e "\<sigma> \<odot> \<sigma>'" id_subst]
        unfolding e' subst_comp_subst[symmetric]
        by simp

      then show False
        using not_generalizes
        unfolding generalizes_def
        by blast
    qed

    moreover have "card (vars e') \<le> card (vars e)"
      unfolding vars_e'
      by (rule card_image_le[OF finite_vars])

    ultimately show ?thesis
      by simp
  qed

  then show ?thesis
    using expr_size_subst[of e \<sigma>]
    unfolding e'
    by fastforce
qed

lemma wfp_strictly_generalizes: "wfp strictly_generalizes"
proof (rule wfp_if_convertible_to_wfp)

  show "wfp (\<lambda>n m. (n, m) \<in> less_than <*lex*> less_than)"
    using wf_lex_prod[OF wf_less_than wf_less_than]
    unfolding wfp_def
    by simp
next
  fix e e'
  assume "strictly_generalizes e e'"

  then show
    "((expr_size e, expr_size e - card (vars e)), (expr_size e', expr_size e' - card (vars e')))
      \<in> less_than <*lex*> less_than"
    using strictly_generalizes_expr_size[of e e'] card_vars_le_expr_size[of e]
    by auto
qed

end

text \<open>The expressions of a full view have the size of the base expressions they view.\<close>

locale_ext generalization_size_view =
  based_substitution_all_vars_view where base_vars = base_vars +
  base: base_generalization_size where expr_size = base_expr_size
  for base_vars :: "'base \<Rightarrow> 'v set" and base_expr_size :: "'base \<Rightarrow> nat"
  via base: base_substitution
begin

sublocale generalization_size where expr_size = "base_expr_size \<circ> from_view"
proof unfold_locales

  show "(base_expr_size \<circ> from_view) e \<le> (base_expr_size \<circ> from_view) (e \<cdot> \<sigma>)" for e \<sigma>
    unfolding comp_def from_view_subst
    by (rule base.expr_size_subst)
next

  show "base.is_Var (x \<cdot>v \<sigma>)"
    if "(base_expr_size \<circ> from_view) (e \<cdot> \<sigma>) = (base_expr_size \<circ> from_view) e" "x \<in> vars e"
    for e \<sigma> x
    using that base.is_Var_if_expr_size_subst
    unfolding comp_def from_view_subst base_vars_from_view[symmetric]
    by blast
next

  show "card (vars e) \<le> (base_expr_size \<circ> from_view) e" for e
    unfolding comp_def base_vars_from_view[symmetric]
    by (rule base.card_vars_le_expr_size)
qed

end

end
