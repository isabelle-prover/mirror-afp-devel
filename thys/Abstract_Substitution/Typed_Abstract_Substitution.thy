theory Typed_Abstract_Substitution
  imports
    Abstract_Substitution
    Typing
begin


section \<open>Typed Abstract Substitutions\<close>

locale typed_abstract_substitution =
  abstract_substitution where subst = subst
  for subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) +
  fixes is_welltyped :: "'env \<Rightarrow> 'expr \<Rightarrow> bool"

text \<open>Typing as a judgement. The types are a second action of the same substitution monoid.\<close>

locale base_typed_abstract_substitution =
  abstract_substitution where subst = subst +
  type: abstract_substitution where subst = type_subst and is_ground = type_is_ground
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    type_subst :: "'ty \<Rightarrow> 'subst \<Rightarrow> 'ty" (infixl \<open>\<cdot>\<tau>\<close> 69) and
    type_is_ground :: "'ty \<Rightarrow> bool" +
  fixes welltyped :: "'env \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)
  assumes typing: "\<And>\<Gamma>. typing (welltyped \<Gamma>)"
begin

sublocale typing "welltyped \<Gamma>" for \<Gamma>
  by (rule typing)

sublocale typed_abstract_substitution where is_welltyped = is_welltyped
  by unfold_locales

named_notation type_subst_option: type.subst_option

sublocale type_option: right_monoid_action comp_subst id_subst type.subst_option
  by (rule type.comp_subst.lifting_monoid_action_to_option)

lemmas subst_type_option_compose [simp] = type_option.action_compatibility

end


subsection \<open>Type-preserving substitutions\<close>

locale generic_typed_abstract_substitution =
  typed_abstract_substitution where subst = subst and is_welltyped = is_welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    is_welltyped :: "'env \<Rightarrow> 'expr \<Rightarrow> bool" +
  fixes
    type_preserving_on_dependencies :: "'env \<Rightarrow> 'subst \<Rightarrow> 'env \<Rightarrow> 'expr \<Rightarrow> bool"
      (\<open>_ \<turnstile> _ : _ on _\<close> [50, 0, 50, 51] 50) and
    type_subst_env :: "'env \<Rightarrow> 'subst \<Rightarrow> 'env" (infixl \<open>\<cdot>\<V>\<close> 69)
begin

definition is_typed_imgu :: "'env \<Rightarrow> 'subst \<Rightarrow> 'expr set set \<Rightarrow> bool" where
  "is_typed_imgu \<Gamma> \<mu> XX \<longleftrightarrow>
    is_unifier_set \<mu> XX \<and>
    (\<forall>e \<in> \<Union>XX. \<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on e) \<and>
    (\<forall>e \<sigma> \<Gamma>'. \<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e \<longrightarrow>
      \<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on e) \<and>
    (\<forall>\<upsilon> \<Gamma>'. is_unifier_set \<upsilon> XX \<and> (\<forall>e \<in> \<Union>XX. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e) \<longrightarrow>
      \<mu> \<odot> \<upsilon> = \<upsilon>)"

lemma is_typed_imgu_is_unifier_set:
  assumes "is_typed_imgu \<Gamma> \<mu> XX"
  shows "is_unifier_set \<mu> XX"
  using assms
  unfolding is_typed_imgu_def
  by blast

corollary is_typed_imgu_unifies_pair:
  assumes "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
  shows "e \<cdot> \<mu> = e' \<cdot> \<mu>"
  using is_typed_imgu_is_unifier_set[OF assms]
  by (simp add: is_unifier_iff)

lemma is_typed_imgu_type_preserving:
  assumes "is_typed_imgu \<Gamma> \<mu> XX" "e \<in> \<Union>XX"
  shows "\<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on e"
  using assms
  unfolding is_typed_imgu_def
  by blast

lemma is_typed_imgu_type_preserving_in_scope:
  assumes "is_typed_imgu \<Gamma> \<mu> XX" "\<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e"
  shows "\<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on e"
  using assms
  unfolding is_typed_imgu_def
  by blast

lemma is_typed_imgu_absorption:
  assumes
    "is_typed_imgu \<Gamma> \<mu> XX"
    "is_unifier_set \<upsilon> XX"
    "\<forall>e \<in> \<Union>XX. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
  shows "\<mu> \<odot> \<upsilon> = \<upsilon>"
  using assms
  unfolding is_typed_imgu_def
  by blast

lemma is_typed_imgu_is_idem:
  assumes "is_typed_imgu \<Gamma> \<mu> XX"
  shows "is_idem \<mu>"
  using assms
  unfolding is_typed_imgu_def is_idem_def
  by blast

end

locale generic_base_typed_abstract_substitution =
  base_typed_abstract_substitution where subst = subst and welltyped = welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    welltyped :: "'env \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) +
  fixes
    type_preserving_on_dependencies :: "'env \<Rightarrow> 'subst \<Rightarrow> 'env \<Rightarrow> 'expr \<Rightarrow> bool"
      (\<open>_ \<turnstile> _ : _ on _\<close> [50, 0, 50, 51] 50) and
    type_subst_env :: "'env \<Rightarrow> 'subst \<Rightarrow> 'env" (infixl \<open>\<cdot>\<V>\<close> 69)
begin

sublocale generic_typed_abstract_substitution where is_welltyped = is_welltyped
  by unfold_locales

end


subsection \<open>Stability of typedness\<close>

locale generic_typed_subst_stability =
  generic_typed_abstract_substitution +
  assumes is_welltyped_subst_stability [simp]:
    "\<And>\<Gamma> \<Gamma>' e \<sigma>. \<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e \<Longrightarrow>
      is_welltyped \<Gamma> e \<Longrightarrow> is_welltyped \<Gamma>' (e \<cdot> \<sigma>)"

locale generic_typed_subst_stability_strong =
  generic_typed_abstract_substitution +
  assumes is_welltyped_subst_stability_iff [simp]:
    "\<And>\<Gamma> \<Gamma>' e \<sigma>. \<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e \<Longrightarrow>
      is_welltyped \<Gamma>' (e \<cdot> \<sigma>) \<longleftrightarrow> is_welltyped \<Gamma> e"
begin

sublocale generic_typed_subst_stability
proof unfold_locales
  fix \<Gamma> \<Gamma>' e \<sigma>
  assume "\<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e" "is_welltyped \<Gamma> e"

  then show "is_welltyped \<Gamma>' (e \<cdot> \<sigma>)"
    by (rule is_welltyped_subst_stability_iff[THEN iffD2])
qed

lemma type_preserving_unifier:
  assumes
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e'"
    "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
  shows "is_welltyped \<Gamma> e \<longleftrightarrow> is_welltyped \<Gamma> e'"
  using assms is_welltyped_subst_stability_iff
  by metis

lemma type_preserving_is_unifier:
  assumes
    "\<forall>e \<in> E. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "is_unifier \<upsilon> E"
  shows "\<forall>e \<in> E. \<forall>e' \<in> E. is_welltyped \<Gamma> e \<longleftrightarrow> is_welltyped \<Gamma> e'"
  using assms type_preserving_unifier
  unfolding is_unifier_iff
  by blast

lemma type_preserving_is_unifier_set:
  assumes
    "\<forall>e \<in> \<Union>EE. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "is_unifier_set \<upsilon> EE"
  shows "\<forall>E \<in> EE. \<forall>e \<in> E. \<forall>e' \<in> E. is_welltyped \<Gamma> e \<longleftrightarrow> is_welltyped \<Gamma> e'"
  using assms type_preserving_is_unifier
  unfolding is_unifier_set_def
  by blast

lemma type_preserving_is_typed_imgu:
  assumes "is_typed_imgu \<Gamma> \<mu> EE"
  shows "\<forall>E \<in> EE. \<forall>e \<in> E. \<forall>e' \<in> E. is_welltyped \<Gamma> e \<longleftrightarrow> is_welltyped \<Gamma> e'"
  using assms type_preserving_is_unifier_set
  unfolding is_typed_imgu_def
  by meson

lemma type_preserving_is_typed_imgu_two:
  assumes "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
  shows "is_welltyped \<Gamma> e \<longleftrightarrow> is_welltyped \<Gamma> e'"
  using type_preserving_is_typed_imgu[OF assms]
  by fastforce

end


subsection \<open>Substitution stability\<close>

locale generic_base_typed_subst_stability =
  generic_base_typed_abstract_substitution +
  assumes typed_subst_stability [intro]:
    "\<And>\<Gamma> \<Gamma>' e \<sigma> \<tau>. \<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e \<Longrightarrow> \<Gamma> \<turnstile> e : \<tau> \<Longrightarrow>
      \<Gamma>' \<turnstile> e \<cdot> \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
begin

sublocale generic_typed_subst_stability where is_welltyped = is_welltyped
proof unfold_locales
  fix \<Gamma> \<Gamma>' e \<sigma>
  assume type_preserving: "\<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e" and "is_welltyped \<Gamma> e"

  then obtain \<tau> where \<tau>: "\<Gamma> \<turnstile> e : \<tau>"
    by (elim exE)

  have "\<Gamma>' \<turnstile> e \<cdot> \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    using type_preserving \<tau>
    by (rule typed_subst_stability)

  then show "is_welltyped \<Gamma>' (e \<cdot> \<sigma>)"
    by (rule exI)
qed

lemma subst_stability_right_unique:
  assumes
    "\<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e"
    "\<Gamma> \<turnstile> e : \<tau>"
    "\<Gamma>' \<turnstile> e \<cdot> \<sigma> : \<tau>'"
  shows "\<tau>' = \<tau> \<cdot>\<tau> \<sigma>"
  using assms(3) typed_subst_stability[OF assms(1, 2)]
  by (rule right_uniqueD)

lemma type_preserving_unifier_type_of:
  assumes
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
    "is_welltyped \<Gamma> e"
  shows "\<exists>\<tau>. \<Gamma>' \<turnstile> e \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon> \<and> \<Gamma>' \<turnstile> e' \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon>"
proof -

  obtain \<tau> where \<tau>: "\<Gamma> \<turnstile> e : \<tau>"
    using assms(3)
    by (elim exE)

  have "\<Gamma>' \<turnstile> e \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon>"
    using assms(1) \<tau>
    by (rule typed_subst_stability)

  then show ?thesis
    using assms(2)
    by auto
qed

lemma type_preserving_is_unifier_type_of:
  assumes
    "\<forall>e \<in> E. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "is_unifier \<upsilon> E"
    "\<forall>e \<in> E. is_welltyped \<Gamma> e"
  shows "\<forall>e \<in> E. \<forall>e' \<in> E. \<exists>\<tau>. \<Gamma>' \<turnstile> e \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon> \<and> \<Gamma>' \<turnstile> e' \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon>"
  using assms type_preserving_unifier_type_of
  unfolding is_unifier_iff
  by blast

lemma type_preserving_is_unifier_set_type_of:
  assumes
    "\<forall>e \<in> \<Union>EE. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "is_unifier_set \<upsilon> EE"
    "\<forall>e \<in> \<Union>EE. is_welltyped \<Gamma> e"
  shows
    "\<forall>E \<in> EE. \<forall>e \<in> E. \<forall>e' \<in> E. \<exists>\<tau>. \<Gamma>' \<turnstile> e \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon> \<and> \<Gamma>' \<turnstile> e' \<cdot> \<upsilon> : \<tau> \<cdot>\<tau> \<upsilon>"
  using assms type_preserving_is_unifier_type_of
  unfolding is_unifier_set_def
  by auto

lemma type_preserving_is_typed_imgu_type_of:
  assumes
    "is_typed_imgu \<Gamma> \<mu> EE"
    "\<forall>e \<in> \<Union>EE. is_welltyped \<Gamma> e"
  shows
    "\<forall>E \<in> EE. \<forall>e \<in> E. \<forall>e' \<in> E. \<exists>\<tau>.
      \<Gamma> \<cdot>\<V> \<mu> \<turnstile> e \<cdot> \<mu> : \<tau> \<cdot>\<tau> \<mu> \<and> \<Gamma> \<cdot>\<V> \<mu> \<turnstile> e' \<cdot> \<mu> : \<tau> \<cdot>\<tau> \<mu>"
  using assms type_preserving_is_unifier_set_type_of
  unfolding is_typed_imgu_def
  by blast

lemma type_preserving_is_typed_imgu_two_type_of:
  assumes
    "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
    "is_welltyped \<Gamma> e"
  shows "\<exists>\<tau>. \<Gamma> \<cdot>\<V> \<mu> \<turnstile> e \<cdot> \<mu> : \<tau> \<cdot>\<tau> \<mu> \<and> \<Gamma> \<cdot>\<V> \<mu> \<turnstile> e' \<cdot> \<mu> : \<tau> \<cdot>\<tau> \<mu>"
  using type_preserving_unifier_type_of is_typed_imgu_type_preserving[OF assms(1)]
    is_typed_imgu_is_unifier_set[OF assms(1)] assms(2)
  by fastforce

end

locale generic_base_typed_subst_stability_strong =
  generic_base_typed_abstract_substitution +
  assumes typed_subst_stability_strong:
    "\<And>\<Gamma> \<Gamma>' e \<sigma>. \<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e \<Longrightarrow>
      type_of \<Gamma>' (e \<cdot> \<sigma>) = type_of \<Gamma> e \<cdot>\<tau>? \<sigma>"
begin

sublocale generic_typed_subst_stability_strong where is_welltyped = is_welltyped
proof unfold_locales
  fix \<Gamma> \<Gamma>' e \<sigma>
  assume "\<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e"

  then have "type_of \<Gamma>' (e \<cdot> \<sigma>) = type_of \<Gamma> e \<cdot>\<tau>? \<sigma>"
    by (rule typed_subst_stability_strong)

  then show "is_welltyped \<Gamma>' (e \<cdot> \<sigma>) \<longleftrightarrow> is_welltyped \<Gamma> e"
    by (simp add: type_of_iff_is_welltyped[symmetric])
qed

sublocale generic_base_typed_subst_stability
proof unfold_locales
  fix \<Gamma> \<Gamma>' e \<sigma> \<tau>
  assume type_preserving: "\<Gamma> \<turnstile> \<sigma> : \<Gamma>' on e" and \<tau>: "\<Gamma> \<turnstile> e : \<tau>"

  from type_preserving have "type_of \<Gamma>' (e \<cdot> \<sigma>) = type_of \<Gamma> e \<cdot>\<tau>? \<sigma>"
    by (rule typed_subst_stability_strong)

  then show "\<Gamma>' \<turnstile> e \<cdot> \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    using \<tau>
    by (simp add: type_of_Some_iff[symmetric])
qed

end


subsection \<open>Existence of typed IMGUs\<close>

locale generic_exists_typed_imgu =
  generic_typed_abstract_substitution +
  assumes exists_typed_imgu:
    "\<And>\<Gamma> \<Gamma>' \<upsilon> e e'. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e \<Longrightarrow>
      \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e' \<Longrightarrow> is_welltyped \<Gamma> e \<Longrightarrow> is_welltyped \<Gamma> e' \<Longrightarrow>
      e \<cdot> \<upsilon> = e' \<cdot> \<upsilon> \<Longrightarrow> \<exists>\<mu>. is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
begin

lemma obtains_typed_imgu:
  assumes
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e'"
    "is_welltyped \<Gamma> e"
    "is_welltyped \<Gamma> e'"
    "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
  obtains \<mu> where "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
proof -

  obtain \<mu> where "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
    using exists_typed_imgu[OF assms]
    by (elim exE)

  then show thesis
    by (rule that)
qed

end

text \<open>IMGUs are typed IMGUs if they preserve the types of every expression in the scope of the
  environment whenever a type-preserving unifier exists, e.g.\ for untyped expressions. Then typed
  IMGUs exist whenever IMGUs exist.\<close>

locale generic_type_preserving_if_is_imgu =
  generic_typed_abstract_substitution +
  exists_imgu +
  assumes type_preserving_if_is_imgu:
    "\<And>\<Gamma> \<Gamma>' \<Gamma>'' \<upsilon> \<sigma> \<mu> e e' d. \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e \<Longrightarrow>
      \<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e' \<Longrightarrow> e \<cdot> \<upsilon> = e' \<cdot> \<upsilon> \<Longrightarrow> is_imgu \<mu> {{e, e'}} \<Longrightarrow>
      \<Gamma> \<turnstile> \<sigma> : \<Gamma>'' on d \<Longrightarrow>
      \<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on d"
begin

sublocale generic_exists_typed_imgu
proof unfold_locales
  fix \<Gamma> \<Gamma>' \<upsilon> e e'
  assume
    e: "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e" and
    e': "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e'" and
    unifier: "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"

  obtain \<mu> where \<mu>: "is_imgu \<mu> {{e, e'}}"
    using unifier
    by (rule obtains_imgu)

  have \<mu>_type: "\<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on d"
    if "\<Gamma> \<turnstile> \<sigma> : \<Gamma>'' on d" for d \<Gamma>'' \<sigma>
    using e e' unifier \<mu> that
    by (rule type_preserving_if_is_imgu)

  have "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
    using \<mu> \<mu>_type[OF e] \<mu>_type[OF e'] \<mu>_type
    unfolding is_typed_imgu_def is_imgu_def
    by blast

  then show "\<exists>\<mu>. is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
    by (rule exI)
qed

lemma is_typed_imgu_if_is_imgu:
  assumes
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e"
    "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e'"
    "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
    "is_imgu \<mu> {{e, e'}}"
  shows "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
proof -

  have \<mu>_type: "\<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on d"
    if "\<Gamma> \<turnstile> \<sigma> : \<Gamma>'' on d" for d \<Gamma>'' \<sigma>
    using assms that
    by (rule type_preserving_if_is_imgu)

  show ?thesis
    using assms(4) \<mu>_type[OF assms(1)] \<mu>_type[OF assms(2)] \<mu>_type
    unfolding is_typed_imgu_def is_imgu_def
    by blast
qed

lemma is_imgu_if_is_typed_imgu:
  assumes "is_typed_imgu \<Gamma> \<mu> {{e, e'}}"
  shows "is_imgu \<mu> {{e, e'}}"
proof -

  have unifier: "e \<cdot> \<mu> = e' \<cdot> \<mu>"
    using assms
    by (rule is_typed_imgu_unifies_pair)

  have
    e: "\<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on e" and
    e': "\<Gamma> \<turnstile> \<mu> : (\<Gamma> \<cdot>\<V> \<mu>) on e'"
    using is_typed_imgu_type_preserving[OF assms]
    by simp_all

  obtain \<mu>' where \<mu>': "is_imgu \<mu>' {{e, e'}}"
    using unifier
    by (rule obtains_imgu)

  have "\<mu> \<odot> \<mu>' = \<mu>'"
  proof (rule is_typed_imgu_absorption[OF assms])

    show "is_unifier_set \<mu>' {{e, e'}}"
      using \<mu>'
      unfolding is_imgu_def
      by blast
  next

    show "\<forall>d \<in> \<Union>{{e, e'}}. \<Gamma> \<turnstile> \<mu>' : (\<Gamma> \<cdot>\<V> \<mu>') on d"
      using type_preserving_if_is_imgu[OF e e' unifier \<mu>'] e e'
      by auto
  qed

  then show ?thesis
    using \<mu>' is_typed_imgu_is_unifier_set[OF assms]
    unfolding is_imgu_def
    by (metis assoc)
qed

end

end
