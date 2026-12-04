theory Entailment_Congruence
  imports
    Abstract_Substitution.Substitution_Lifting
    First_Order_Clause_Notation
begin


section \<open>Entailment under substitution updates\<close>

text \<open>Entailment is a congruence for updates of grounding substitutions: updating a variable with
  a ground base expression related to its value keeps the entailment. Only valid updates are
  considered, e.g.\ updates with base expressions of the variable's sort.\<close>

locale entailment_congruence =
  generic_ground_subst_update where
    subst = subst and
    apply_subst = apply_subst
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  fixes
    entails_def :: "'expr \<Rightarrow> bool" (\<open>(\<Turnstile> _)\<close> [50] 50) and
    base_R :: "'base \<Rightarrow> 'base \<Rightarrow> bool"
  assumes
    congruence:
      "\<And>e \<gamma> x u.
        is_valid_update x u \<Longrightarrow>
        base_is_ground u \<Longrightarrow>
        base_is_ground (x \<cdot>v \<gamma>) \<Longrightarrow>
        base_R (x \<cdot>v \<gamma>) u \<Longrightarrow>
        is_ground (e \<cdot> \<gamma>) \<Longrightarrow>
        \<Turnstile> e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk> \<Longrightarrow>
        \<Turnstile> e \<cdot> \<gamma>"
begin

abbreviation entails where
  "entails \<equiv> entails_def"

end

locale symmetric_entailment_congruence = entailment_congruence +
  assumes sym: "symp base_R"
begin

lemma symmetric_congruence:
  assumes
    update_is_valid: "is_valid_update x u" and
    update_is_ground: "base_is_ground u" and
    var_grounding: "base_is_ground (x \<cdot>v \<gamma>)" and
    var_update: "base_R (x \<cdot>v \<gamma>) u" and
    expr_grounding: "is_ground (e \<cdot> \<gamma>)"
  shows "\<Turnstile> e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk> \<longleftrightarrow> \<Turnstile> e \<cdot> \<gamma>"
proof (rule iffI)
  assume "\<Turnstile> e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>"

  then show "\<Turnstile> e \<cdot> \<gamma>"
    by (rule congruence[OF assms])
next
  assume e_\<gamma>: "\<Turnstile> e \<cdot> \<gamma>"

  show "\<Turnstile> e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>"
  proof (cases exists_nonground)
    case True

    show ?thesis
      by
        (rule congruence[OF is_valid_update_apply_subst[OF True] var_grounding, of "\<gamma>\<lbrakk>x := u\<rbrakk>" e])
        (auto simp: e_\<gamma> sympD[OF sym var_update] True update_is_ground update_is_valid
          expr_grounding is_valid_update_apply_subst)
  next
    case False

    then show ?thesis
      using e_\<gamma>
      by simp
  qed
qed

end

text \<open>For the expressions that the others are lifted from, entailment is membership of the
  grounding in a symmetric relation on the ground expressions.\<close>

locale symmetric_base_entailment_congruence =
  generic_ground_subst_update where
    subst = subst and
    apply_subst = apply_subst +
  grounding where
    subst = subst and
    to_ground = to_ground
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G" +
  fixes
    I :: "('expr\<^sub>G \<times> 'expr\<^sub>G) set" and
    base_R :: "'base \<Rightarrow> 'base \<Rightarrow> bool"
  assumes
    sym: "sym I" and
    base_sym: "symp base_R" and
    congruence:
      "\<And>e e' \<gamma> x u.
        is_valid_update x u \<Longrightarrow>
        base_is_ground u \<Longrightarrow>
        base_is_ground (x \<cdot>v \<gamma>) \<Longrightarrow>
        base_R (x \<cdot>v \<gamma>) u \<Longrightarrow>
        is_ground (e \<cdot> \<gamma>) \<Longrightarrow>
        (to_ground (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>), e') \<in> I \<Longrightarrow>
        (to_ground (e \<cdot> \<gamma>), e') \<in> I"
begin

text \<open>For every ground expression, being related to it by \<open>I\<close> is a symmetric entailment
  congruence.\<close>

sublocale related: symmetric_entailment_congruence where
  entails_def = "\<lambda>e. (to_ground e, e') \<in> I" for e'
proof unfold_locales

  show "symp base_R"
    by (rule base_sym)
qed (rule congruence)

lemma simultaneous_congruence:
  assumes
    "is_valid_update x u" "is_valid_update x' u'"
    "base_is_ground u" "base_is_ground u'"
    "base_is_ground (x \<cdot>v \<gamma>)" "base_is_ground (x' \<cdot>v \<gamma>)"
    "base_R (x \<cdot>v \<gamma>) u" "base_R (x' \<cdot>v \<gamma>) u'"
    "is_ground (e \<cdot> \<gamma>)" "is_ground (e' \<cdot> \<gamma>)"
  shows
    "(to_ground (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>), to_ground (e' \<cdot> \<gamma>\<lbrakk>x' := u'\<rbrakk>)) \<in> I \<longleftrightarrow>
      (to_ground (e \<cdot> \<gamma>), to_ground (e' \<cdot> \<gamma>)) \<in> I"
  using assms
  by (metis sym symE related.symmetric_congruence)

lemma simultaneous_congruence_same:
  assumes
    "is_valid_update x u" "base_is_ground u" "base_is_ground (x \<cdot>v \<gamma>)"
    "base_R (x \<cdot>v \<gamma>) u"
    "is_ground (e \<cdot> \<gamma>)" "is_ground (e' \<cdot> \<gamma>)"
  shows
    "(to_ground (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>), to_ground (e' \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>)) \<in> I \<longleftrightarrow>
      (to_ground (e \<cdot> \<gamma>), to_ground (e' \<cdot> \<gamma>)) \<in> I"
  using simultaneous_congruence assms
  by blast

end

end
