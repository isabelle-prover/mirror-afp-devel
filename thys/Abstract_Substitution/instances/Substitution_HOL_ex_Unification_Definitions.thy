theory Substitution_HOL_ex_Unification_Definitions
  imports
    Abstract_Substitution.Sorted_Substitution
    "HOL-ex.Unification"
    Fresh_Identifiers.Fresh
begin


section \<open>Substitutions for first order terms as binary tree\<close>

no_notation Comb (infix \<open>\<cdot>\<close> 60)

quotient_type 'v subst = "('v \<times> 'v trm) list" / "(\<doteq>)"
proof (rule equivpI)

  show "reflp (\<doteq>)"
    using reflpI subst_refl
    by metis
next

  show "symp (\<doteq>)"
    using sympI subst_sym
    by metis
next

  show "transp (\<doteq>)"
    using transpI subst_trans
    by metis
qed


subsection \<open>Substitution monoid\<close>

lift_definition subst_comp :: "'v subst \<Rightarrow> 'v subst \<Rightarrow> 'v subst" (infixl \<open>\<odot>\<close> 70)
  is Unification.comp
  using Unification.subst_cong .

lift_definition subst_id :: "'v subst"
  is "[]" .

global_interpretation subst_comp: monoid subst_comp subst_id
proof unfold_locales
  fix \<sigma> \<sigma>' \<sigma>'' :: "'v subst"

  show "\<sigma> \<odot> \<sigma>' \<odot> \<sigma>'' = \<sigma> \<odot> (\<sigma>' \<odot>  \<sigma>'')"
    by transfer auto
next
  fix \<sigma> :: "'v subst"

  show "subst_id \<odot> \<sigma> = \<sigma>"
    by transfer simp

  show "\<sigma> \<odot> subst_id = \<sigma>"
    by transfer simp
qed


subsection \<open>Transfer definitions and lemmas from HOL-ex.Unification\<close>

lift_definition subst :: "'v trm \<Rightarrow> 'v subst \<Rightarrow> 'v trm" (infixl \<open>\<cdot>\<close> 69)
  is Unification.subst
  using Unification.subst_eq_dest .

lift_definition subst_domain :: "'v subst \<Rightarrow> 'v set"
  is Unification.subst_domain
  by (metis (no_types, lifting) ext subst_domain_def subst_eq_def)

lift_definition range_vars :: "'v subst \<Rightarrow> 'v set"
  is Unification.range_vars
  by (metis (no_types, lifting) ext range_vars_def subst_eq_def)

lift_definition Unifier :: "'v subst \<Rightarrow> 'v trm \<Rightarrow> 'v trm \<Rightarrow> bool"
  is Unification.Unifier
  unfolding subst_eq_def Unifier_def
  by auto

lift_definition IMGU :: "'v subst \<Rightarrow> 'v trm \<Rightarrow> 'v trm \<Rightarrow> bool"
  is Unification.IMGU
  unfolding subst_eq_def IMGU_def
  by (simp add: Unification.Unifier_def)

lift_definition unify :: "'v trm \<Rightarrow> 'v trm \<Rightarrow> 'v subst option"
  is Unification.unify .

abbreviation apply_subst where
  "apply_subst x \<sigma> \<equiv> subst (Var x) \<sigma>"

lemma unify_eq_Some_if_Unifier:
  assumes "Unifier \<sigma> t t'"
  shows "\<exists>\<tau>. unify t t' = Some \<tau>"
proof -

  obtain rep_\<sigma> where \<sigma>_def: "\<sigma> = abs_subst rep_\<sigma>"
    by transfer simp

  from assms have "Unification.Unifier rep_\<sigma> t t'"
    unfolding \<sigma>_def
    by transfer

  then obtain rep_\<tau> where "Unification.unify t t' = Some rep_\<tau>"
    using Unification.unify_eq_Some_if_Unifier
    by blast

  then have "unify t t' = Some (abs_subst rep_\<tau>)"
    by (simp add: unify.abs_eq)

  then show ?thesis
    by blast
qed

lemma unify_computes_IMGU:
  assumes "unify t t' = Some \<sigma>"
  shows "IMGU \<sigma> t t'"
proof -

  obtain rep_\<sigma> where \<sigma>_def: "\<sigma> = abs_subst rep_\<sigma>"
    by transfer simp

  have "map_option abs_subst (Unification.unify t t') = Some (abs_subst rep_\<sigma>)"
    using assms \<sigma>_def
    by (simp add: unify.abs_eq)

  then obtain rep_\<sigma>' where
    "Unification.unify t t' = Some rep_\<sigma>'" and
    rep_\<sigma>': "abs_subst rep_\<sigma>' = abs_subst rep_\<sigma>"
    by (cases "Unification.unify t t'") auto

  then have "Unification.IMGU rep_\<sigma>' t t'"
    using Unification.unify_computes_IMGU
    by blast

  then have "IMGU (abs_subst rep_\<sigma>') t t'"
    by transfer

  then show "IMGU \<sigma> t t'"
    using rep_\<sigma>' \<sigma>_def
    by simp
qed

lift_definition subst_update :: "'v \<times> 'v trm \<Rightarrow> 'v subst \<Rightarrow> 'v subst"
  is "(#)"
proof -
  fix update and \<sigma> \<sigma>' :: "('v \<times> 'v trm) list"
  assume subst_eq: "\<sigma> \<doteq> \<sigma>'"

  {
    fix t

    have "t \<lhd> update # \<sigma> = t \<lhd> update # \<sigma>'"
    proof (induction t)
      case Var

      then show ?case
        using subst_eq
        unfolding subst_eq_def
        by (metis assoc.simps(2) prod.exhaust subst.simps(1))
    qed simp_all
  }

  then show "update # \<sigma> \<doteq> update # \<sigma>' "
    unfolding subst_eq_def
    by satx
qed

abbreviation subst_update' where
  "subst_update' \<sigma> x update \<equiv> subst_update (x, update) \<sigma>"

abbreviation is_ground where
  "is_ground t \<equiv> vars_of t = {}"

text \<open>Substitutions are equal if they agree on all variables.\<close>

lemma subst_ext:
  assumes "\<And>x. Var x \<cdot> \<sigma> = Var x \<cdot> \<sigma>'"
  shows "\<sigma> = \<sigma>'"
  using assms
  by transfer (auto simp: subst_eq_def agreement)

end
