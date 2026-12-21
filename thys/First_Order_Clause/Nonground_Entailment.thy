theory Nonground_Entailment
  imports
    Abstract_Critical_Pairs.Nonground_Context
    Ground_Congruence
    Equational_Clause
    Entailment_Lifting
    Fold_Extra
begin


section \<open>Entailment\<close>

text \<open>A congruence on the ground terms. The terms are a view of base expressions that keeps all
  variables. Two ground base expressions are congruent if they view congruent terms, and updating a
  grounding substitution with a congruent ground base expression keeps the congruence of the
  instances.\<close>

locale_ext term_entailment =
  based_subst_update_rewriting +
  ground_congruence
  via context_rewriting
begin

abbreviation base_congruence where
  "base_congruence b b' \<equiv>
    is_viewable b \<and> is_viewable b' \<and> (to_ground (to_view b), to_ground (to_view b')) \<in> I"

lemma symp_base_congruence: "symp base_congruence"
  using sym
  unfolding symp_def sym_def
  by blast

sublocale "term": symmetric_base_entailment_congruence where
  subst = "(\<cdot>t)" and apply_subst = "(\<cdot>v)" and base_R = base_congruence
proof unfold_locales
  fix \<gamma> t t' u x

  assume
    update_is_valid: "is_valid_update x u" and
    update_is_ground: "base_is_ground u" and
    var_update: "base_congruence (x \<cdot>v \<gamma>) u" and
    term_grounding: "is_ground (t \<cdot>t \<gamma>)" and
    updated_term: "(to_ground (t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>), t') \<in> I"

  show "(to_ground (t \<cdot>t \<gamma>), t') \<in> I"
  proof (cases "x \<in> vars t")
    case x_in_t: True

    have exists_nonground: term.exists_nonground
      using x_in_t term.is_ground_imp
      by blast

    have u: "from_view (to_view u) = u"
      using var_update term.base.view.from_to
      by blast

    have x_is_viewable: "is_viewable (x \<cdot>v id_subst)"
      using term.is_viewable_var_if_is_valid_update[OF exists_nonground update_is_valid] var_update
      by blast

    have u_is_ground: "is_ground (to_view u)"
      unfolding term.base.view_is_ground_eq u
      by (rule update_is_ground)

    have "(to_ground (to_view u), to_ground (to_view (x \<cdot>v \<gamma>))) \<in> I"
      using var_update sym symD
      by metis

    then have "(to_ground (t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>), to_ground (t \<cdot>t \<gamma>)) \<in> I"
      using
        subst_update_mem_if_compatible_with_context[
          OF trans compatible_with_ground_context term_grounding u_is_ground x_in_t x_is_viewable]
      unfolding u
      by blast

    then show ?thesis
      using sym trans updated_term
      by (meson symD transE)
  next
    case x_not_in_t: False

    then have "t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk> = t \<cdot>t \<gamma>"
      using term.all_subst_ident_if_ground term.subst_update
      by metis

    then show ?thesis
      using updated_term
      by argo
  qed
qed (rule sym symp_base_congruence)+

lemma subst_update_congruent:
  assumes
    exists_nonground: term.exists_nonground and
    t_grounding: "is_ground (t \<cdot>t \<gamma>)" and
    x_in_t: "x \<in> vars t" and
    u_is_valid: "is_valid_update x u" and
    u_is_ground: "base_is_ground u" and
    u: "base_congruence u (x \<cdot>v \<gamma>)"
  shows "(to_ground (t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>), to_ground (t \<cdot>t \<gamma>)) \<in> I"
proof -

  have u_from_view: "from_view (to_view u) = u"
    using u term.base.view.from_to
    by blast

  have x_is_viewable: "is_viewable (x \<cdot>v id_subst)"
    using term.is_viewable_var_if_is_valid_update[OF exists_nonground u_is_valid] u
    by blast

  have u_view_is_ground: "is_ground (to_view u)"
    unfolding term.base.view_is_ground_eq u_from_view
    by (rule u_is_ground)

  show ?thesis
    using
      subst_update_mem_if_compatible_with_context[
        OF trans compatible_with_ground_context t_grounding u_view_is_ground x_in_t x_is_viewable] u
    unfolding u_from_view
    by blast
qed

end

text \<open>Entailment of clauses by a congruence on the ground terms: updating a grounding substitution
  with a congruent ground base expression keeps the entailment. Such congruences only matter for
  equational clauses: nonequational calculi use the entailment of the saturation framework
  (\<open>lifting.entails_\<G>\<close>).\<close>

locale_ext clause_entailment =
  term_entailment +
  grounded_equational_clause
  via "term": grounding
begin

sublocale_ext atom: generic_ground_subst_update_lifting
  via atom: substitution_action_lifting
  by unfold_locales

sublocale_ext atom: symmetric_entailment_congruence where
  entails_def = "\<lambda>a. atom.to_ground a \<in> upair ` I" and base_R = base_congruence
  via atom: generic_subst_update
proof unfold_locales
  fix a \<gamma> x u

  assume assms:
    "is_valid_update x u"
    "base_is_ground u"
    "base_is_ground (x \<cdot>v \<gamma>)"
    "base_congruence (x \<cdot>v \<gamma>) u"
    "atom.is_ground (a \<cdot>a \<gamma>)"
    "atom.to_ground (a \<cdot>a \<gamma>\<lbrakk>x := u\<rbrakk>) \<in> upair ` I"

  show "atom.to_ground (a \<cdot>a \<gamma>) \<in> upair ` I"
  proof (cases a)
    case (Upair t t')

    moreover have
      "(to_ground (t' \<cdot>t \<gamma>), to_ground (t \<cdot>t \<gamma>)) \<in> I \<longleftrightarrow>
        (to_ground (t \<cdot>t \<gamma>), to_ground (t' \<cdot>t \<gamma>)) \<in> I"
      by (metis local.sym symD)

    ultimately show ?thesis
      using assms
      by (auto simp: sym term.simultaneous_congruence)
  qed
qed (rule symp_base_congruence)

sublocale_ext literal: generic_ground_subst_update_lifting
  via literal: substitution_action_lifting
  by unfold_locales

sublocale_ext literal: entailment_lifting_conj where
  sub_entails = atom.entails and is_negated = is_neg and base_R = base_congruence and
  entails_def = "\<lambda>l. upair ` I \<TTurnstile>l literal.to_ground l"
  via literal: substitution_action_lifting
proof unfold_locales
  fix l

  show
    "(upair ` I \<TTurnstile>l literal.to_ground l) =
      (if is_neg l then Not else (\<lambda>x. x)) (Finite_Set.fold (\<and>) True (atom.entails ` set_literal l))"
    by (cases l) auto
qed auto

sublocale_ext clause: generic_ground_subst_update_lifting
  via clause: substitution_action_lifting
  by unfold_locales

sublocale_ext clause: entailment_lifting_disj where
  sub_entails = literal.entails and is_negated = "\<lambda>_. False" and base_R = base_congruence and
  entails_def = "\<lambda>C. upair ` I \<TTurnstile> clause.to_ground C"
  via clause: substitution_action_lifting
proof unfold_locales
  fix C

  show
    "upair ` I \<TTurnstile> clause.to_ground C \<longleftrightarrow>
      (if False then Not else (\<lambda>x. x)) (Finite_Set.fold (\<or>) False (literal.entails ` set_mset C))"
    using clause.to_ground_empty
    by (induction C) auto
qed simp

end

end
