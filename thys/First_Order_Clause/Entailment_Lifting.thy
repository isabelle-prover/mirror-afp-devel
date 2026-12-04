theory Entailment_Lifting
  imports Entailment_Congruence
begin


section \<open>Lifting entailment through a functor\<close>

locale entailment_lifting =
  generic_ground_subst_update_lifting where
    sub_subst = sub_subst and sub_vars = sub_vars and sub_is_ground = sub_is_ground and
    subst = subst +
  sub: symmetric_entailment_congruence where
    subst = sub_subst and vars = sub_vars and is_ground = sub_is_ground and
    entails_def = sub_entails
  for
    sub_subst :: "'sub \<Rightarrow> 'subst \<Rightarrow> 'sub" (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_vars :: "'sub \<Rightarrow> 'v set" and
    sub_is_ground :: "'sub \<Rightarrow> bool" and
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    sub_entails (\<open>(\<Turnstile>\<^sub>s _)\<close> [50] 50) +
  fixes
    is_negated :: "'expr \<Rightarrow> bool" and
    empty :: bool and
    connective :: "bool \<Rightarrow> bool \<Rightarrow> bool" and
    entails_def (\<open>(\<Turnstile> _)\<close> [50] 50)
  assumes
    is_negated_subst: "\<And>e \<sigma>. is_negated (e \<cdot> \<sigma>) \<longleftrightarrow> is_negated e" and
    entails_def: "\<And>e. \<Turnstile> e \<longleftrightarrow>
      (if is_negated e then Not else (\<lambda>x. x))
        (Finite_Set.fold connective empty (sub_entails ` to_set e))"
begin

sublocale symmetric_entailment_congruence where
  vars = vars and is_ground = is_ground
proof unfold_locales
  fix e \<gamma> x u
  assume
    "is_valid_update x u"
    "base_is_ground u"
    "base_is_ground (x \<cdot>v \<gamma>)"
    "base_R (x \<cdot>v \<gamma>) u"
    "is_ground (e \<cdot> \<gamma>)"
    "\<Turnstile> e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>"

  moreover then have "\<forall>s \<in> to_set e. \<Turnstile>\<^sub>s s \<cdot>\<^sub>s \<gamma>\<lbrakk>x := u\<rbrakk> \<longleftrightarrow> \<Turnstile>\<^sub>s s \<cdot>\<^sub>s \<gamma>"
    using sub.symmetric_congruence to_set_is_ground_subst
    by blast

  ultimately show "\<Turnstile> e \<cdot> \<gamma>"
    unfolding entails_def is_negated_subst to_set_map
    by (smt (verit, best) image_cong image_image)
qed (rule sub.sym)

end

locale entailment_lifting_conj = entailment_lifting where
  connective = "(\<and>)" and empty = True

locale entailment_lifting_disj = entailment_lifting where
  connective = "(\<or>)" and empty = False

end
