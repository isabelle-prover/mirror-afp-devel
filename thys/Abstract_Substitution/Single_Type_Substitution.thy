theory Single_Type_Substitution
  imports Typed_Substitution
begin


section \<open>Expressions of a single type\<close>

locale base_single_typed_substitution =
  base_typed_substitution +
  vars_id_subst +
  welltyped_id_subst +
  variables_in_base_imgu where
    base_subst = subst and base_is_ground = is_ground and base_vars = vars +
  exists_imgu +
  fixes the_type
  assumes
    welltyped_the_type: "\<And>\<V> e. \<forall>x \<in> vars e. \<V> x = Some the_type \<Longrightarrow> \<V> \<turnstile> e : the_type" and
    welltyped_imp_the_type: "\<And>\<V> e \<tau>. \<V> \<turnstile> e : \<tau> \<Longrightarrow> \<tau> = the_type" and
    type_is_ground_the_type: "type_is_ground the_type"
begin

text \<open>The environment that gives every variable the type.\<close>

abbreviation the_type_env where
  "the_type_env \<equiv> \<lambda>_. Some the_type"

lemma type_subst_the_type_env [simp]: "the_type_env \<cdot>\<V> \<sigma> = the_type_env"
  using type_is_ground_the_type
  by (simp add: type_subst_env_def)

lemma not_depends_on_single_type: "\<not> depends_on \<V> x y"
  using welltyped_imp_the_type type.is_ground_imp[OF type_is_ground_the_type]
  unfolding depends_on_def
  by blast

lemma dependency_closure_single_type [simp]: "dependency_closure \<V> X = X"
  using not_depends_on_single_type
  unfolding dependency_closure_def
  by (blast elim: converse_rtranclpE)

lemma welltyped_env_on_the_type:
  assumes "\<forall>x \<in> X. \<V> x = Some the_type"
  shows "welltyped_env_on X \<V>"
proof (intro ballI)
  fix x
  assume "x \<in> dependency_closure \<V> X"

  then have "\<forall>y \<in> vars (x \<cdot>v id_subst). \<V> y = Some the_type"
    using assms vars_id_subst is_ground_imp
    by (cases exists_nonground) auto

  then show "is_welltyped \<V> (x \<cdot>v id_subst)"
    using welltyped_the_type
    by blast
qed

lemma type_preserving_on_the_type_env: "type_preserving_on X \<V> the_type_env \<sigma>"
  using type_is_ground_the_type welltyped_the_type
  by (auto dest: welltyped_imp_the_type)

sublocale_ext generic_type_preserving_if_is_imgu
  via generic_typed_abstract_substitution
proof unfold_locales
  fix \<Gamma> \<Gamma>' \<Gamma>'' \<upsilon> \<sigma> \<mu> e e' d
  assume
    e: "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e" and
    e': "\<Gamma> \<turnstile> \<upsilon> : \<Gamma>' on e'" and
    "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>" and
    \<mu>: "is_imgu \<mu> {{e, e'}}" and
    d: "\<Gamma> \<turnstile> \<sigma> : \<Gamma>'' on d"

  have \<Gamma>: "\<Gamma> y = Some the_type" if "y \<in> vars d \<union> vars e \<union> vars e'" for y
  proof -

    have exists_nonground
      using that is_ground_imp
      by blast

    moreover have "is_welltyped \<Gamma> (y \<cdot>v id_subst)"
      using that d e e'
      by auto

    ultimately show ?thesis
      using welltyped_id_subst_type welltyped_imp_the_type
      by blast
  qed

  have vars_subst_\<mu>: "vars (d' \<cdot> \<mu>) \<subseteq> vars d' \<union> vars e \<union> vars e'" for d'
    using variables_in_base_imgu[OF \<mu>]
    by auto

  show "\<Gamma> \<turnstile> \<mu> : \<Gamma> \<cdot>\<V> \<mu> on d"
  proof (rule conjI)

    show "welltyped_env_on (vars d) \<Gamma>"
      using d
      by blast
  next

    show "type_preserving_on (dependency_closure \<Gamma> (vars d)) \<Gamma> (\<Gamma> \<cdot>\<V> \<mu>) \<mu>"
    proof (intro ballI allI impI)
      fix x \<tau>
      assume "x \<in> dependency_closure \<Gamma> (vars d)" and x_\<tau>: "\<Gamma> \<turnstile> x \<cdot>v id_subst : \<tau>"

      then have x: "x \<in> vars d"
        by simp

      have "vars (x \<cdot>v \<mu>) \<subseteq> vars d \<union> vars e \<union> vars e'"
      proof (cases exists_nonground)
        case True

        then have "vars (x \<cdot>v \<mu>) = vars (x \<cdot>v id_subst \<cdot> \<mu>)"
          by (simp add: apply_subst_subst)

        then show ?thesis
          using vars_subst_\<mu>[of "x \<cdot>v id_subst"] x vars_id_subst[OF True]
          by auto
      next
        case False

        then show ?thesis
          using is_ground_imp
          by auto
      qed

      then have "\<Gamma> \<cdot>\<V> \<mu> \<turnstile> x \<cdot>v \<mu> : the_type"
        using \<Gamma> type_is_ground_the_type
        by (intro welltyped_the_type) auto

      then show "\<Gamma> \<cdot>\<V> \<mu> \<turnstile> x \<cdot>v \<mu> : \<tau> \<cdot>\<tau> \<mu>"
        using welltyped_imp_the_type[OF x_\<tau>] type_is_ground_the_type
        by simp
    qed
  qed
qed

end

text \<open>Expressions viewing a base of a single type, e.g.\ untyped terms, are welltyped in the
  environment of the type. Their typed IMGUs are their IMGUs, and their IMGUs are typed IMGUs in
  the environment of the type.\<close>

locale_ext based_single_typed_substitution =
  based_typed_substitution +
  base: base_single_typed_substitution
  via base: base_typed_substitution
begin

lemma is_welltyped_the_type_env [simp]: "is_welltyped base.the_type_env e"
  by (auto intro: base.welltyped_the_type simp flip: base_welltyped_from_view)

lemma base_is_imgu_from_view: "base.is_imgu \<mu> {{from_view e, from_view e'}} \<longleftrightarrow> is_imgu \<mu> {{e, e'}}"
  unfolding is_imgu_def base.is_imgu_def base_is_unifier_set_from_view ..

lemma is_imgu_if_is_typed_imgu:
  assumes \<mu>: "is_typed_imgu \<V> \<mu> {{e, e'}}"
  shows "is_imgu \<mu> {{e, e'}}"
proof -

  have unifier: "from_view e \<cdot>b \<mu> = from_view e' \<cdot>b \<mu>"
    using is_typed_imgu_unifies_pair[OF \<mu>]
    unfolding from_view_subst[symmetric]
    by simp

  have
    e: "base.type_preserving_on_dependencies \<V> \<mu> (\<V> \<cdot>\<V> \<mu>) (from_view e)" and
    e': "base.type_preserving_on_dependencies \<V> \<mu> (\<V> \<cdot>\<V> \<mu>) (from_view e')"
    using is_typed_imgu_type_preserving[OF \<mu>, of e] is_typed_imgu_type_preserving[OF \<mu>, of e']
    unfolding base_vars_from_view
    by simp_all

  obtain \<mu>' where \<mu>': "base.is_imgu \<mu>' {{from_view e, from_view e'}}"
    using unifier
    by (rule base.obtains_imgu)

  have "\<mu> \<odot> \<mu>' = \<mu>'"
  proof (rule is_typed_imgu_absorption[OF \<mu>])

    show "is_unifier_set \<mu>' {{e, e'}}"
      using \<mu>'
      unfolding base.is_imgu_def base_is_unifier_set_from_view
      by blast
  next

    show "\<forall>d \<in> \<Union>{{e, e'}}. \<V> \<turnstile> \<mu>' : \<V> \<cdot>\<V> \<mu>' on d"
      using
        base.type_preserving_if_is_imgu[OF e e' unifier \<mu>' e]
        base.type_preserving_if_is_imgu[OF e e' unifier \<mu>' e']
      unfolding base_vars_from_view
      by auto
  qed

  then show ?thesis
    using \<mu>' is_typed_imgu_is_unifier_set[OF \<mu>]
    unfolding is_imgu_def base.is_imgu_def base_is_unifier_set_from_view
    by (metis assoc)
qed

lemma is_typed_imgu_the_type_env_if_is_imgu:
  assumes "is_imgu \<mu> {{e, e'}}"
  shows "is_typed_imgu base.the_type_env \<mu> {{e, e'}}"
proof (rule base_is_typed_imgu_from_view)

  show "base.is_typed_imgu base.the_type_env \<mu> {{from_view e, from_view e'}}"
  proof (rule base.is_typed_imgu_if_is_imgu)

    show
      "base.type_preserving_on_dependencies base.the_type_env \<mu> base.the_type_env (from_view e)"
      "base.type_preserving_on_dependencies base.the_type_env \<mu> base.the_type_env (from_view e')"
      by (simp_all add: base.welltyped_env_on_the_type base.type_preserving_on_the_type_env)
  next

    show "from_view e \<cdot>b \<mu> = from_view e' \<cdot>b \<mu>"
      using is_imgu_unifies_pair[OF assms]
      unfolding from_view_subst[symmetric]
      by simp
  next

    show "base.is_imgu \<mu> {{from_view e, from_view e'}}"
      using assms
      unfolding base_is_imgu_from_view .
  qed
qed

end

end
