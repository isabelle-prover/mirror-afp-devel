theory Substitution_HOL_ex_Unification
  imports Substitution_HOL_ex_Unification_Definitions
begin

text \<open>The substitutions of
  @{theory Abstract_Substitution_Instances.Substitution_HOL_ex_Unification_Definitions}
  as instances of the substitution locales.\<close>


subsection \<open>Base Substitution\<close>

global_interpretation "term": base_substitution where
  comp_subst = subst_comp and id_subst = subst_id and subst = subst and vars = vars_of and
  apply_subst = apply_subst and is_ground = is_ground
proof unfold_locales
  fix t and \<sigma> \<sigma>' :: "'v subst"

  show "t \<cdot> \<sigma> \<odot> \<sigma>' = t \<cdot> \<sigma> \<cdot> \<sigma>'"
    by transfer simp
next
  fix t :: "'v trm"

  show "t \<cdot> subst_id = t"
    by transfer simp
next
  fix t :: "'v trm"

  assume "vars_of t = {}"

  then show "\<forall>\<sigma>. t \<cdot> \<sigma> = t"
    by transfer (metis agreement empty_iff subst_Nil)
next
  fix \<sigma> :: "'v subst" and x

  show "Var x \<cdot> subst_id \<cdot> \<sigma> = Var x \<cdot> \<sigma>"
    by transfer simp
qed simp


subsection \<open>Substitution Properties\<close>

global_interpretation "term": create_renaming where
  comp_subst = subst_comp and id_subst = subst_id and subst = subst and vars = vars_of and
  apply_subst = apply_subst and
  subst_update = subst_update' and
  base_subst = subst and base_is_ground = is_ground and is_ground = is_ground
proof unfold_locales
  fix \<sigma> x and update :: "'v trm"

  show "Var x \<cdot> subst_update (x, update) \<sigma> = update"
    by transfer simp
next
  fix \<sigma> :: "'v subst" and x y :: 'v and update
  assume "x \<noteq> y"

  then show "Var x \<cdot> subst_update (y, update) \<sigma> = Var x \<cdot> \<sigma>"
    by transfer simp
next
  fix x :: "'v" and t u and \<sigma> :: "'v subst"
  assume "x \<notin> vars_of t"

  then show "t \<cdot> subst_update (x, u) \<sigma> = t \<cdot> \<sigma>"
    by transfer (simp add: repl_invariance)
next
  fix \<sigma> :: "'v subst" and x

  show "subst_update (x, Var x \<cdot> \<sigma>) \<sigma> = \<sigma>"
    by transfer (simp add: agreement subst_eq_intro)
next
  fix \<sigma>  :: "'v subst" and x a b

  show "subst_update (x, b)(subst_update (x, a) \<sigma>) = subst_update (x, b) \<sigma>"
    by transfer (simp add: agreement subst_eq_def)
next
  fix \<sigma> \<sigma>' :: "'v subst"
  assume "\<And>x. Var x \<cdot> \<sigma> = Var x \<cdot> \<sigma>'"

  then show "\<sigma> = \<sigma>'"
    by transfer (simp add: subst_eq_def agreement)
qed simp

global_interpretation "term": finite_vars where
  comp_subst = subst_comp and id_subst = subst_id and subst = subst and vars = vars_of and
  is_ground = is_ground
  by unfold_locales auto

global_interpretation "term": vars_subst where
  comp_subst = subst_comp and id_subst = "subst_id :: 'v subst" and
  subst = subst and vars = vars_of and apply_subst = apply_subst and is_ground = is_ground and
  base_subst = subst and base_is_ground = is_ground and base_vars = vars_of
  by (unfold_locales; transfer) (simp_all add: vars_of_subst_conv_Union)

global_interpretation "term": renaming_variables where
  comp_subst = subst_comp and id_subst = "subst_id :: 'v subst" and
  subst = subst and vars = vars_of and apply_subst = apply_subst and is_ground = is_ground
proof (unfold_locales, intro conjI)
  fix \<rho> :: "'v subst" and t
  assume \<rho>: "term.is_renaming \<rho>"

  then show "inj (\<lambda>x. Var x \<cdot> \<rho>)"
    unfolding inj_def term.is_renaming_def
    by (metis term.subst_inv trm.inject(1))

  show rename: "\<forall>x. \<exists>x'. Var x \<cdot> \<rho> = Var x' \<cdot> subst_id"
    using \<rho> term.subst_inv
    unfolding term.is_renaming_def subst.rep_eq
    by (metis subst_apply_eq_Var subst_comp.left_neutral)

  show "vars_of (t \<cdot> \<rho>) = term.rename \<rho> ` vars_of t"
  proof (induction t)
    case (Var y)

    have "Var y \<cdot> \<rho> = Var (term.rename \<rho> y)"
      using rename someI_ex[of "\<lambda>x'. Var y \<cdot> \<rho> = Var x' \<cdot> subst_id"]
      unfolding term.rename_def[OF \<rho>]
      by auto

    then show ?case
      by simp
  next
    case (Const c)

    then show ?case
      by auto
  next
    case (Comb t1 t2)

    then show ?case
      by (simp add: image_Un subst.rep_eq)
  qed
qed

global_interpretation "term": subst_eq where
  comp_subst = subst_comp and id_subst = "subst_id :: 'v subst" and
  subst = subst and vars = vars_of and apply_subst = apply_subst and
  is_ground = is_ground
  by unfold_locales (transfer, simp add: agreement)

text \<open>The substitutions are finite, so they update sets of variables with the construction from
  single updates.\<close>

global_interpretation "term": generic_subst_updates where
  comp_subst = subst_comp and id_subst = "subst_id :: 'v subst" and
  subst = subst and vars = vars_of and apply_subst = apply_subst and is_ground = is_ground and
  subst_update = subst_update' and is_valid_update = "\<lambda>_ _. True" and
  subst_updates = term.choice_subst_updates
  by unfold_locales simp_all


subsection \<open>Compatibility with HOL-ex.Unification\<close>

lemma subst_domain_eq_term_subst_domain [simp]: "subst_domain \<sigma> = term.subst_domain \<sigma>"
  unfolding term.subst_domain_def
  by transfer (simp add: Unification.subst_domain_def)

lemma range_vars_eq_term_range_vars [simp]: "range_vars \<sigma> = term.range_vars \<sigma>"
  unfolding term.range_vars_def subst_domain_eq_term_subst_domain[symmetric]
  by transfer (auto simp: Unification.range_vars_def Unification.subst_domain_def)

lemma Unifier_iff_term_is_unifier: "Unifier \<mu> t t' \<longleftrightarrow> term.is_unifier \<mu> {t, t'}"
  unfolding term.is_unifier_def term.subst_set_def
  by transfer (use Unification.Unifier_def subset_singleton_iff in fastforce)

lemma Unifier_iff_is_unifier_set: "Unifier \<mu> t t' \<longleftrightarrow> term.is_unifier_set \<mu> {{t, t'}}"
  using Unifier_iff_term_is_unifier
  unfolding term.is_unifier_set_def
  by auto

lemma IMGU_iff_term_is_mgu: "IMGU \<mu> t t' \<longleftrightarrow> term.is_imgu \<mu> {{t, t'}}"
  unfolding term.is_imgu_def Unifier_iff_is_unifier_set[symmetric]
  by transfer (meson Unification.IMGU_def subst_sym)

lemma IMGU_range_vars_subset:
  assumes "IMGU \<mu> t t'"
  shows "range_vars \<mu> \<subseteq> vars_of t \<union> vars_of t'"
  using assms
  by transfer (rule IMGU_range_vars_subset)


subsection \<open>Interpretations for IMGUs\<close>

text\<open>We could also prove @{locale range_vars_subset_if_is_imgu}
     without needing infinite variables.\<close>
global_interpretation "term": base_variables_in_base_imgu where
  comp_subst = subst_comp and id_subst = "subst_id :: 'v :: infinite subst" and
  subst = subst and vars = vars_of and subst_update = subst_update' and
  apply_subst = apply_subst and is_ground = is_ground
proof (unfold_locales; transfer)
  fix t :: "'v trm" and x \<sigma>

  show "t \<lhd> \<sigma> = Var x \<lhd> [] \<Longrightarrow> \<exists>x. t = Var x \<lhd> []"
    using subst_apply_eq_Var
    by fastforce
qed (auto simp: infinite_UNIV)

global_interpretation "term": exists_imgu where
  comp_subst = subst_comp and id_subst = subst_id and subst = subst and
  is_ground = is_ground
proof unfold_locales
  fix \<upsilon> and t t' :: "'v trm"
  assume "t \<cdot> \<upsilon> = t' \<cdot> \<upsilon>"

  then have "Unifier \<upsilon> t t'"
    by transfer (simp add: Unification.Unifier_def)

  then obtain \<mu> where "unify t t' = Some \<mu>"
    using unify_eq_Some_if_Unifier
    by blast

  then have IMGU: "IMGU \<mu> t t'"
    by (simp add: unify_computes_IMGU)

  show "\<exists>\<mu>. term.is_imgu \<mu> {{t, t'}}"
  proof (rule exI)

    show "term.is_imgu \<mu> {{t, t'}}"
      using IMGU IMGU_iff_term_is_mgu
      by auto
  qed
qed

end
