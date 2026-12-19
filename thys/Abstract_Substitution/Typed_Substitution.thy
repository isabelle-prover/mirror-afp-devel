theory Typed_Substitution
  imports
    Typed_Variable_Substitution
    Typed_Substitution_Action
    Sorted_Substitution
begin


section \<open>Typed Substitutions\<close>

locale base_typed_substitution =
  base_substitution where subst = subst and vars = vars and apply_subst = apply_subst +
  type: substitution where
    subst = type_subst and vars = type_vars and is_ground = type_is_ground and
    apply_subst = apply_subst +
  base_typed_variable_substitution where
    subst = subst and apply_subst = apply_subst and welltyped = welltyped +
  base_typed_substitution_action where
    subst = subst and vars = vars and type_vars = type_vars and welltyped = welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    vars :: "'expr \<Rightarrow> 'v set" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>v\<close> 69) and
    type_vars :: "'ty \<Rightarrow> 'v set" and
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)
begin


subsection \<open>Dependencies\<close>

text \<open>A welltyped variable depends on the variables of its type.\<close>

definition depends_on :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "depends_on \<V> x y \<longleftrightarrow> (\<exists>\<tau>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<and> y \<in> type_vars \<tau>)"

definition dependency_closure :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'v set \<Rightarrow> 'v set" where
  "dependency_closure \<V> X = {y. \<exists>x \<in> X. (depends_on \<V>)\<^sup>*\<^sup>* x y}"

lemma dependency_closure_induct [consumes 1, case_names base step]:
  assumes
    "y \<in> dependency_closure \<V> X" and
    base: "\<And>x. x \<in> X \<Longrightarrow> P x" and
    step: "\<And>y z. y \<in> dependency_closure \<V> X \<Longrightarrow> depends_on \<V> y z \<Longrightarrow> P y \<Longrightarrow> P z"
  shows "P y"
proof -

  obtain x where x: "x \<in> X" and path: "(depends_on \<V>)\<^sup>*\<^sup>* x y"
    using assms(1)
    unfolding dependency_closure_def
    by blast

  from path show "P y"
  proof (induction rule: rtranclp_induct)
    case base

    from x show ?case
      by (rule assms(2))
  next
    case (step y z)

    have "y \<in> dependency_closure \<V> X"
      using x step.hyps(1)
      unfolding dependency_closure_def
      by blast

    then show ?case
      using step.hyps(2) step.IH
      by (rule assms(3))
  qed
qed

lemma dependency_closure_empty [simp]: "dependency_closure \<V> {} = {}"
  unfolding dependency_closure_def
  by blast

lemma dependency_closure_union [simp]:
  "dependency_closure \<V> (X \<union> Y) = dependency_closure \<V> X \<union> dependency_closure \<V> Y"
  unfolding dependency_closure_def
  by blast

lemma dependency_closure_UN [simp]:
  "dependency_closure \<V> (\<Union>x \<in> A. X x) = (\<Union>x \<in> A. dependency_closure \<V> (X x))"
  unfolding dependency_closure_def
  by blast

lemma dependency_closure_mono:
  assumes "X \<subseteq> Y"
  shows "dependency_closure \<V> X \<subseteq> dependency_closure \<V> Y"
  using assms
  unfolding dependency_closure_def
  by blast

lemma subset_dependency_closure: "X \<subseteq> dependency_closure \<V> X"
  unfolding dependency_closure_def
  by blast

lemma dependency_closure_idem [simp]:
  "dependency_closure \<V> (dependency_closure \<V> X) = dependency_closure \<V> X"
  using rtranclp_trans
  unfolding dependency_closure_def
  by fast

lemma dependency_closure_closed:
  assumes "x \<in> dependency_closure \<V> X" "depends_on \<V> x y"
  shows "y \<in> dependency_closure \<V> X"
  using assms rtranclp.rtrancl_into_rtrancl
  unfolding dependency_closure_def
  by fastforce

lemma dependency_closure_least:
  assumes
    X_Y: "X \<subseteq> Y" and
    Y_closed: "\<And>x y. x \<in> Y \<Longrightarrow> depends_on \<V> x y \<Longrightarrow> y \<in> Y"
  shows "dependency_closure \<V> X \<subseteq> Y"
proof (rule subsetI)
  fix y
  assume "y \<in> dependency_closure \<V> X"

  then show "y \<in> Y"
    using X_Y Y_closed
    by (induction rule: dependency_closure_induct) auto
qed

lemma finite_dependency_closure_imp:
  assumes "finite (dependency_closure \<V> X)"
  shows "finite X"
  by (rule rev_finite_subset[OF assms subset_dependency_closure])

lemma not_depends_on_if_no_type_vars:
  assumes "\<And>\<tau>. type_vars \<tau> = {}"
  shows "\<not> depends_on \<V> x y"
  using assms
  unfolding depends_on_def
  by simp

lemma dependency_closure_if_no_type_vars:
  assumes "\<And>\<tau>. type_vars \<tau> = {}"
  shows "dependency_closure \<V> X = X"
  using not_depends_on_if_no_type_vars[OF assms]
  unfolding dependency_closure_def
  by (blast elim: converse_rtranclpE)

abbreviation welltyped_env_on where
  "welltyped_env_on X \<V> \<equiv> \<forall>x \<in> dependency_closure \<V> X. is_welltyped \<V> (x \<cdot>v id_subst)"

lemma welltyped_env_on_subset:
  assumes "X \<subseteq> dependency_closure \<V> Y" "welltyped_env_on Y \<V>"
  shows "welltyped_env_on X \<V>"
  using assms dependency_closure_mono dependency_closure_idem
  by blast

end


subsection \<open>Expressions over a typed base\<close>

text \<open>Expressions whose variables are typed in a base, e.g.\ clauses over terms. Only whether
  an expression is welltyped is given.\<close>

locale typed_substitution =
  based_substitution where subst = subst and apply_subst = apply_subst +
  base: base_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    apply_subst = apply_subst and welltyped = base_welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    base_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'base \<Rightarrow> 'ty \<Rightarrow> bool" +
  fixes
    is_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> bool"
begin

named_notation type_subst_option: base.type.subst_option
named_notation type_subst_env: base.type_subst_env

abbreviation type_preserving_on_dependencies where
  "type_preserving_on_dependencies \<V> \<sigma> \<V>' e \<equiv>
    base.welltyped_env_on (vars e) \<V> \<and>
    base.type_preserving_on (base.dependency_closure \<V> (vars e)) \<V> \<V>' \<sigma>"

named_notation type_preserving_on_dependencies: type_preserving_on_dependencies

abbreviation type_preserving_unifier where
  "type_preserving_unifier \<V> \<V>' \<upsilon> e e' \<equiv>
    base.welltyped_env_on (vars e \<union> vars e') \<V> \<and>
    base.type_preserving_on (base.dependency_closure \<V> (vars e \<union> vars e')) \<V> \<V>' \<upsilon> \<and>
    e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"

text \<open>A ground instance of an expression welltyped in \<open>\<V>\<close> is given by a grounding that preserves
  the types of its variables and their dependencies.\<close>

abbreviation is_typed_ground_instance :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> 'subst \<Rightarrow> bool" where
  "is_typed_ground_instance \<V> e \<gamma> \<equiv>
    is_welltyped \<V> e \<and> is_ground (e \<cdot> \<gamma>) \<and> \<V> \<turnstile> \<gamma> : \<V> on e"

lemma is_typed_ground_instanceI:
  assumes
    "is_welltyped \<V> e"
    "is_ground (e \<cdot> \<gamma>)"
    "base.welltyped_env_on (vars e) \<V>"
    "base.type_preserving_within (base.dependency_closure \<V> (vars e)) \<V> \<gamma>"
  shows "is_typed_ground_instance \<V> e \<gamma>"
  using assms
  by simp

lemma is_typed_ground_instanceD:
  assumes "is_typed_ground_instance \<V> e \<gamma>"
  shows
    "is_welltyped \<V> e"
    "is_ground (e \<cdot> \<gamma>)"
    "base.welltyped_env_on (vars e) \<V>"
    "base.type_preserving_within (base.dependency_closure \<V> (vars e)) \<V> \<gamma>"
  using assms
  by simp_all

sublocale generic_typed_abstract_substitution where
  type_preserving_on_dependencies = type_preserving_on_dependencies and
  type_subst_env = base.type_subst_env
  by unfold_locales

lemma type_preserving_unifier_type_preserving_on_dependencies:
  assumes "type_preserving_unifier \<V> \<V>' \<upsilon> e e'"
  shows
    "\<V> \<turnstile> \<upsilon> : \<V>' on e"
    "\<V> \<turnstile> \<upsilon> : \<V>' on e'"
  using assms
  by auto

lemma type_preserving_on_dependencies_if_ground:
  assumes "is_ground e"
  shows "\<V> \<turnstile> \<sigma> : \<V>' on e"
  using is_ground_imp[OF assms]
  by simp

end

locale all_ground_typed_substitution =
  typed_substitution +
  all_ground
begin

sublocale all_ground_substitution_action
  by unfold_locales

lemma type_preserving_on_dependencies_ground:
  "\<V> \<turnstile> \<sigma> : \<V>' on e"
  by (rule type_preserving_on_dependencies_if_ground[OF all_ground])

lemma is_typed_imgu_two_iff_all_ground:
  "is_typed_imgu \<V> \<mu> {{e, e'}} \<longleftrightarrow> e = e' \<and> \<mu> = id_subst"
  unfolding is_typed_imgu_def is_unifier_set_two_iff subst_ground
  by (auto simp: type_preserving_on_dependencies_ground dest: spec[of _ id_subst])

end

locale based_typed_substitution =
  based_substitution_all_vars_view where
    subst = subst and apply_subst = apply_subst +
  base: base_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    apply_subst = apply_subst and welltyped = base_welltyped
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    base_welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'base \<Rightarrow> 'ty \<Rightarrow> bool" +
  fixes
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)
  assumes
    base_welltyped_from_view:
      "\<And>\<V> e \<tau>. base_welltyped \<V> (from_view e) \<tau> \<longleftrightarrow> \<V> \<turnstile> e : \<tau>"
begin

sublocale base_typed_substitution_action
proof unfold_locales
  fix \<V>

  show "right_unique (welltyped \<V>)"
  proof (rule right_uniqueI)
    fix e \<tau> \<tau>'
    assume "\<V> \<turnstile> e : \<tau>" "\<V> \<turnstile> e : \<tau>'"

    then have
      "base_welltyped \<V> (from_view e) \<tau>"
      "base_welltyped \<V> (from_view e) \<tau>'"
      unfolding base_welltyped_from_view .

    then show "\<tau> = \<tau>'"
      by (rule base.right_uniqueD)
  qed
qed

lemma base_type_of_from_view: "base.type_of \<V> (from_view e) = type_of \<V> e"
  unfolding base.type_of_def type_of_def base_welltyped_from_view ..

sublocale typed_substitution where is_welltyped = is_welltyped
  by unfold_locales

sublocale generic_base_typed_abstract_substitution where
  type_preserving_on_dependencies = type_preserving_on_dependencies and
  type_subst_env = base.type_subst_env
  by unfold_locales

end

context base_typed_substitution
begin

sublocale based_typed_substitution where
  base_subst = subst and base_vars = vars and base_is_ground = is_ground and
  base_welltyped = welltyped and to_view = id and from_view = id and
  subst_to_view = subst and subst_from_view = subst and
  is_viewable = "single_sort_viewable the_sort"
  for the_sort :: 'sort
  by unfold_locales simp

end

context based_typed_substitution
begin

lemma base_is_typed_imgu_from_view:
  assumes "base.is_typed_imgu \<V> \<mu> {{from_view e, from_view e'}}"
  shows "is_typed_imgu \<V> \<mu> {{e, e'}}"
proof -

  have
    "\<forall>d \<sigma> \<V>'. \<V> \<turnstile> \<sigma> : \<V>' on d \<longrightarrow>
      \<V> \<turnstile> \<mu> : (\<V> \<cdot>\<V> \<mu>) on d"
  proof (intro allI impI)
    fix d \<sigma> \<V>'
    assume d: "\<V> \<turnstile> \<sigma> : \<V>' on d"

    show "\<V> \<turnstile> \<mu> : (\<V> \<cdot>\<V> \<mu>) on d"
      using base.is_typed_imgu_type_preserving_in_scope[OF assms, of "from_view d" \<V>' \<sigma>] d
      unfolding base_vars_from_view .
  qed

  with assms show ?thesis
    unfolding base.is_typed_imgu_def is_typed_imgu_def base_is_unifier_set_from_view
    by (simp add: base_vars_from_view)
qed

lemma is_typed_imgu_type_preserving_if_welltyped_env_on:
  assumes "is_typed_imgu \<V> \<mu> XX" "base.welltyped_env_on (vars e) \<V>"
  shows "\<V> \<turnstile> \<mu> : (\<V> \<cdot>\<V> \<mu>) on e"
proof (rule is_typed_imgu_type_preserving_in_scope[OF assms(1)])

  show "\<V> \<turnstile> id_subst : \<V> on e"
    using assms(2)
    by simp
qed

end


subsection \<open>Expressions of a single type\<close>

locale_ext base_single_typed_substitution =
  base_typed_substitution +
  vars_id_subst +
  welltyped_id_subst +
  variables_in_base_imgu +
  exists_imgu
  via based_substitution_action +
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


subsection \<open>Properties of typed substitutions\<close>

locale welltyped_dependencies =
  base_typed_substitution +
  assumes welltyped_dependency:
    "\<And>\<V> x y. depends_on \<V> x y \<Longrightarrow> is_welltyped \<V> (y \<cdot>v id_subst)"

locale base_welltyped_vars =
  welltyped_dependencies +
  assumes welltyped_vars:
    "\<And>\<V> e \<tau> x. \<V> \<turnstile> e : \<tau> \<Longrightarrow> x \<in> vars e \<Longrightarrow> is_welltyped \<V> (x \<cdot>v id_subst)"
begin

lemma welltyped_env_on_if_welltyped:
  assumes "\<V> \<turnstile> e : \<tau>"
  shows "welltyped_env_on (vars e) \<V>"
proof (rule ballI)
  fix y
  assume "y \<in> dependency_closure \<V> (vars e)"

  then show "is_welltyped \<V> (y \<cdot>v id_subst)"
    using assms welltyped_vars welltyped_dependency
    by (induction rule: dependency_closure_induct) auto
qed

end

locale is_welltyped_vars =
  typed_substitution +
  assumes is_welltyped_imp_welltyped_env_on:
    "\<And>\<V> e. is_welltyped \<V> e \<Longrightarrow> base.welltyped_env_on (vars e) \<V>"

locale_ext welltyped_vars =
  based_typed_substitution +
  base: base_welltyped_vars
  via base: base_typed_substitution
begin

lemma welltyped_vars:
  assumes "\<V> \<turnstile> e : \<tau>" "x \<in> vars e"
  shows "base.is_welltyped \<V> (x \<cdot>v id_subst)"
proof (rule base.welltyped_vars)

  show "base_welltyped \<V> (from_view e) \<tau>"
    using assms(1)
    unfolding base_welltyped_from_view .
next

  show "x \<in> base_vars (from_view e)"
    using assms(2)
    unfolding base_vars_from_view .
qed

sublocale is_welltyped_vars where is_welltyped = is_welltyped
proof (unfold_locales, intro ballI)
  fix \<V> e y
  assume e: "is_welltyped \<V> e" and y: "y \<in> base.dependency_closure \<V> (vars e)"

  from y show "base.is_welltyped \<V> (y \<cdot>v id_subst)"
    using e welltyped_vars base.welltyped_dependency
    by (induction rule: base.dependency_closure_induct) auto
qed

end

locale acyclic_dependencies =
  base_typed_substitution +
  assumes acyclic_dependencies: "\<And>\<V> x. \<not> (depends_on \<V>)\<^sup>+\<^sup>+ x x"
begin

lemma not_depends_on_self: "\<not> depends_on \<V> x x"
  using acyclic_dependencies tranclp.r_into_trancl
  by blast

lemma not_in_type_vars_if_welltyped:
  assumes "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
  shows "x \<notin> type_vars \<tau>"
  using assms not_depends_on_self
  unfolding depends_on_def
  by blast

lemma wf_dependencies:
  assumes "finite X"
  shows "wf {(y, x). x \<in> X \<and> y \<in> X \<and> depends_on \<V> x y}"
proof (rule finite_acyclic_wf)

  show "finite {(y, x). x \<in> X \<and> y \<in> X \<and> depends_on \<V> x y}"
  proof (rule finite_subset)

    show "{(y, x). x \<in> X \<and> y \<in> X \<and> depends_on \<V> x y} \<subseteq> X \<times> X"
      by blast
  next

    show "finite (X \<times> X)"
      by (rule finite_cartesian_product[OF assms assms])
  qed
next

  have "(depends_on \<V>)\<^sup>+\<^sup>+ x y"
    if "(y, x) \<in> {(y, x). x \<in> X \<and> y \<in> X \<and> depends_on \<V> x y}\<^sup>+" for x y
    using that
    by (induction rule: trancl_induct) auto

  then show "acyclic {(y, x). x \<in> X \<and> y \<in> X \<and> depends_on \<V> x y}"
    using acyclic_dependencies
    unfolding acyclic_def
    by blast
qed

lemma dependency_closed_induct:
  assumes
    finite_Z: "finite Z" and
    Z_closed: "\<And>x y. x \<in> Z \<Longrightarrow> depends_on \<V> x y \<Longrightarrow> y \<in> Z" and
    X_Z: "X \<subseteq> Z" and
    X_closed: "\<And>x y. x \<in> X \<Longrightarrow> depends_on \<V> x y \<Longrightarrow> y \<in> X" and
    base: "P X" and
    step:
      "\<And>H x. X \<subseteq> H \<Longrightarrow> H \<subseteq> Z \<Longrightarrow> (\<And>h y. h \<in> H \<Longrightarrow> depends_on \<V> h y \<Longrightarrow> y \<in> H) \<Longrightarrow>
        P H \<Longrightarrow> x \<in> Z - H \<Longrightarrow> (\<And>y. depends_on \<V> x y \<Longrightarrow> y \<in> H) \<Longrightarrow> P (insert x H)"
  shows "P Z"
proof -

  have "P Z"
    if "X \<subseteq> H" and "H \<subseteq> Z" and "\<And>h y. h \<in> H \<Longrightarrow> depends_on \<V> h y \<Longrightarrow> y \<in> H" and "P H"
    for H
    using that
  proof (induction "card (Z - H)" arbitrary: H rule: less_induct)
    case less

    show ?case
    proof (cases "H = Z")
      case True

      from less.prems(4) show ?thesis
        unfolding True .
    next
      case False

      then obtain x\<^sub>0 where "x\<^sub>0 \<in> Z - H"
        using less.prems(2)
        by blast

      with wf_dependencies[OF finite_Z, of \<V>] obtain x where
        x: "x \<in> Z - H" and
        x_min: "\<And>y. (y, x) \<in> {(y, x). x \<in> Z \<and> y \<in> Z \<and> depends_on \<V> x y} \<Longrightarrow> y \<notin> Z - H"
        by (meson wfE_min)

      have x_dependencies: "y \<in> H" if "depends_on \<V> x y" for y
        using x x_min Z_closed that
        by blast

      have "card (Z - insert x H) < card (Z - H)"
        using finite_Z x
        by (metis Diff_insert card_Diff1_less finite_Diff)

      moreover have "X \<subseteq> insert x H"
        using less.prems(1)
        by blast

      moreover have "insert x H \<subseteq> Z"
        using less.prems(2) x
        by blast

      moreover have "\<And>h y. h \<in> insert x H \<Longrightarrow> depends_on \<V> h y \<Longrightarrow> y \<in> insert x H"
        using less.prems(3) x_dependencies
        by blast

      moreover have "P (insert x H)"
        using less.prems(1-4) x x_dependencies
        by (rule step)

      ultimately show ?thesis
        by (rule less.hyps)
    qed
  qed

  with subset_refl X_Z X_closed base show ?thesis
    by meson
qed

end

locale finite_dependency_closure =
  base_typed_substitution +
  assumes finite_dependency_closure: "\<And>\<V> X. finite X \<Longrightarrow> finite (dependency_closure \<V> X)"


subsection \<open>Types without type variables\<close>

lemma welltyped_dependencies_const [locale_witness]:
  assumes
    "base_typed_substitution comp_subst id_subst is_ground type_subst type_is_ground subst vars
      apply_subst (const {}) welltyped"
  shows
    "welltyped_dependencies comp_subst id_subst is_ground type_subst type_is_ground subst vars
      apply_subst (const {}) welltyped"
proof -

  interpret base_typed_substitution comp_subst id_subst is_ground type_subst type_is_ground subst
    vars apply_subst "const {}" welltyped
    using assms .

  show ?thesis
    by unfold_locales (simp add: not_depends_on_if_no_type_vars)
qed

lemma acyclic_dependencies_const [locale_witness]:
  assumes
    "base_typed_substitution comp_subst id_subst is_ground type_subst type_is_ground subst vars
      apply_subst (const {}) welltyped"
  shows
    "acyclic_dependencies comp_subst id_subst is_ground type_subst type_is_ground subst vars
      apply_subst (const {}) welltyped"
proof -

  interpret base_typed_substitution comp_subst id_subst is_ground type_subst type_is_ground subst
    vars apply_subst "const {}" welltyped
    using assms .

  show ?thesis
    by unfold_locales (auto simp: not_depends_on_if_no_type_vars dest: tranclpD)
qed

lemma finite_dependency_closure_const [locale_witness]:
  assumes
    "base_typed_substitution comp_subst id_subst is_ground type_subst type_is_ground subst vars
      apply_subst (const {}) welltyped"
  shows
    "finite_dependency_closure comp_subst id_subst is_ground type_subst type_is_ground subst vars
      apply_subst (const {}) welltyped"
proof -

  interpret base_typed_substitution comp_subst id_subst is_ground type_subst type_is_ground subst
    vars apply_subst "const {}" welltyped
    using assms .

  show ?thesis
    by unfold_locales (simp add: dependency_closure_if_no_type_vars)
qed


subsection \<open>Stability of typing\<close>

locale typed_subst_stability =
  typed_substitution +
  generic_typed_subst_stability where
    type_preserving_on_dependencies = type_preserving_on_dependencies and
    type_subst_env = base.type_subst_env
begin

lemma is_welltyped_ground_instance:
  assumes "is_typed_ground_instance \<V> e \<gamma>"
  shows "is_welltyped \<V> (e \<cdot> \<gamma>)"
  using assms
  by (blast intro: is_welltyped_subst_stability)

end

locale typed_subst_stability_strong =
  typed_substitution +
  generic_typed_subst_stability_strong where
    type_preserving_on_dependencies = type_preserving_on_dependencies and
    type_subst_env = base.type_subst_env
begin

sublocale typed_subst_stability
  by unfold_locales

end

locale_ext base_typed_subst_stability =
  based_typed_substitution +
  base: generic_base_typed_subst_stability
  via base: generic_base_typed_abstract_substitution
begin

sublocale generic_base_typed_subst_stability where
  type_preserving_on_dependencies = type_preserving_on_dependencies and
  type_subst_env = base.type_subst_env
proof unfold_locales
  fix \<V> \<V>' e \<sigma> \<tau>
  assume
    \<sigma>: "\<V> \<turnstile> \<sigma> : \<V>' on e" and
    e: "\<V> \<turnstile> e : \<tau>"

  have "base_welltyped \<V>' (from_view e \<cdot>b \<sigma>) (\<tau> \<cdot>\<tau> \<sigma>)"
  proof (rule base.typed_subst_stability)

    show "base.type_preserving_on_dependencies \<V> \<sigma> \<V>' (from_view e)"
      using \<sigma>
      unfolding base_vars_from_view .
  next

    show "base_welltyped \<V> (from_view e) \<tau>"
      using e
      unfolding base_welltyped_from_view .
  qed

  then show "\<V>' \<turnstile> e \<cdot> \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    unfolding from_view_subst[symmetric] base_welltyped_from_view .
qed

sublocale typed_subst_stability where is_welltyped = is_welltyped
  by unfold_locales

lemma type_preserving_on_subst_compose [intro]:
  assumes
    exists_nonground: base.exists_nonground and
    \<sigma>: "base.type_preserving_on X \<V> \<V>' \<sigma>" and
    \<sigma>': "\<forall>x \<in> X. base.type_preserving_on_dependencies \<V>' \<sigma>' \<V>'' (x \<cdot>v \<sigma>)"
  shows "base.type_preserving_on X \<V> \<V>'' (\<sigma> \<odot> \<sigma>')"
proof (intro ballI allI impI)
  fix x \<tau>
  assume x: "x \<in> X" and x_welltyped: "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>"

  have "base.type_preserving_on_dependencies \<V>' \<sigma>' \<V>'' (x \<cdot>v \<sigma>)"
    using \<sigma>' x
    by blast

  moreover have "base_welltyped \<V>' (x \<cdot>v \<sigma>) (\<tau> \<cdot>\<tau> \<sigma>)"
    using \<sigma> x x_welltyped
    by blast

  ultimately have "base_welltyped \<V>'' ((x \<cdot>v \<sigma>) \<cdot>b \<sigma>') (\<tau> \<cdot>\<tau> \<sigma> \<cdot>\<tau> \<sigma>')"
    by (rule base.typed_subst_stability)

  then show "base_welltyped \<V>'' (x \<cdot>v \<sigma> \<odot> \<sigma>') (\<tau> \<cdot>\<tau> \<sigma> \<odot> \<sigma>')"
    unfolding base.comp_subst_iff[OF exists_nonground] base.type.subst_comp_subst .
qed

end

locale_ext base_typed_subst_stability_strong =
  based_typed_substitution +
  base: generic_base_typed_subst_stability_strong
  via base: generic_base_typed_abstract_substitution
begin

sublocale base_typed_subst_stability
  by unfold_locales

sublocale generic_base_typed_subst_stability_strong where
  type_preserving_on_dependencies = type_preserving_on_dependencies and
  type_subst_env = base.type_subst_env
proof unfold_locales
  fix \<V> \<V>' e \<sigma>
  assume "\<V> \<turnstile> \<sigma> : \<V>' on e"

  then have "base.type_preserving_on_dependencies \<V> \<sigma> \<V>' (from_view e)"
    unfolding base_vars_from_view .

  then have
    "base.type_of \<V>' (from_view e \<cdot>b \<sigma>) = base.type_of \<V> (from_view e) \<cdot>\<tau>? \<sigma>"
    by (rule base.typed_subst_stability_strong)

  then show "type_of \<V>' (e \<cdot> \<sigma>) = type_of \<V> e \<cdot>\<tau>? \<sigma>"
    unfolding from_view_subst[symmetric] base_type_of_from_view .
qed

sublocale typed_subst_stability_strong where is_welltyped = is_welltyped
  by unfold_locales

end


subsection \<open>Weakening and strengthening\<close>

locale replaceable_\<V> =
  typed_substitution +
  assumes is_welltyped_replace_\<V>:
    "\<And>\<V> \<V>' e. \<forall>x \<in> base.dependency_closure \<V> (vars e). \<V> x = \<V>' x \<Longrightarrow>
      is_welltyped \<V> e \<Longrightarrow> is_welltyped \<V>' e"

locale base_welltyped_weakening =
  base_typed_substitution +
  assumes
    welltyped_weakening: "\<And>\<V> \<V>' e \<tau>. \<V> \<subseteq>\<^sub>m \<V>' \<Longrightarrow> \<V> \<turnstile> e : \<tau> \<Longrightarrow> \<V>' \<turnstile> e : \<tau>" and
    welltyped_strengthening:
      "\<And>\<V> e \<tau>. \<V> \<turnstile> e : \<tau> \<Longrightarrow> \<V> |` dependency_closure \<V> (vars e) \<turnstile> e : \<tau>"
begin

text \<open>A ground expression has the same types in every environment.\<close>

lemma is_ground_replace_\<V>_welltyped:
  assumes "is_ground e"
  shows "\<V> \<turnstile> e : \<tau> \<longleftrightarrow> \<V>' \<turnstile> e : \<tau>"
proof -

  have "\<V>\<^sub>2 \<turnstile> e : \<tau>" if "\<V>\<^sub>1 \<turnstile> e : \<tau>" for \<V>\<^sub>1 \<V>\<^sub>2
  proof (rule welltyped_weakening)

    show "\<V>\<^sub>1 |` dependency_closure \<V>\<^sub>1 (vars e) \<subseteq>\<^sub>m \<V>\<^sub>2"
      using is_ground_imp[OF assms]
      by simp
  next

    show "\<V>\<^sub>1 |` dependency_closure \<V>\<^sub>1 (vars e) \<turnstile> e : \<tau>"
      using that
      by (rule welltyped_strengthening)
  qed

  then show ?thesis
    by blast
qed

text \<open>Hence the target environment of a grounding does not matter.\<close>

lemma type_preserving_on_if_grounding:
  assumes "\<forall>x \<in> X. is_ground (x \<cdot>v \<gamma>)" "type_preserving_on X \<V> \<V>' \<gamma>"
  shows "type_preserving_on X \<V> \<V>'' \<gamma>"
  using assms is_ground_replace_\<V>_welltyped
  by blast

end

locale_ext base_replaceable_\<V> =
  based_typed_substitution +
  base: base_welltyped_weakening
  via base: base_typed_substitution
begin

lemma welltyped_weakening:
  assumes "\<V> \<subseteq>\<^sub>m \<V>'" "\<V> \<turnstile> e : \<tau>"
  shows "\<V>' \<turnstile> e : \<tau>"
proof -

  have e: "base_welltyped \<V> (from_view e) \<tau>"
    using assms(2)
    unfolding base_welltyped_from_view .

  have "base_welltyped \<V>' (from_view e) \<tau>"
    using assms(1) e
    by (rule base.welltyped_weakening)

  then show ?thesis
    unfolding base_welltyped_from_view .
qed

lemma welltyped_strengthening:
  assumes "\<V> \<turnstile> e : \<tau>"
  shows "\<V> |` base.dependency_closure \<V> (vars e) \<turnstile> e : \<tau>"
proof -

  have "base_welltyped \<V> (from_view e) \<tau>"
    using assms
    unfolding base_welltyped_from_view .

  then have
    "base_welltyped (\<V> |` base.dependency_closure \<V> (base_vars (from_view e))) (from_view e) \<tau>"
    by (rule base.welltyped_strengthening)

  then show ?thesis
    unfolding base_vars_from_view base_welltyped_from_view .
qed

lemma replace_\<V>_welltyped_if:
  assumes "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V> x = \<V>' x" "\<V> \<turnstile> e : \<tau>"
  shows "\<V>' \<turnstile> e : \<tau>"
proof (rule welltyped_weakening)

  show "\<V> |` base.dependency_closure \<V> (vars e) \<subseteq>\<^sub>m \<V>'"
    using assms(1)
    by (simp add: map_le_def)

  show "\<V> |` base.dependency_closure \<V> (vars e) \<turnstile> e : \<tau>"
    using assms(2)
    by (rule welltyped_strengthening)
qed

lemma replace_\<V>_welltyped:
  assumes
    "\<forall>x \<in> base.dependency_closure \<V> (vars e) \<union> base.dependency_closure \<V>' (vars e).
      \<V> x = \<V>' x"
  shows "\<V> \<turnstile> e : \<tau> \<longleftrightarrow> \<V>' \<turnstile> e : \<tau>"
proof (rule iffI)
  assume welltyped: "\<V> \<turnstile> e : \<tau>"

  have "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V> x = \<V>' x"
    using assms
    by blast

  then show "\<V>' \<turnstile> e : \<tau>"
    using welltyped
    by (rule replace_\<V>_welltyped_if)
next
  assume welltyped: "\<V>' \<turnstile> e : \<tau>"

  have "\<forall>x \<in> base.dependency_closure \<V>' (vars e). \<V>' x = \<V> x"
    using assms
    by simp

  then show "\<V> \<turnstile> e : \<tau>"
    using welltyped
    by (rule replace_\<V>_welltyped_if)
qed

sublocale replaceable_\<V> where is_welltyped = is_welltyped
  using replace_\<V>_welltyped_if
  by unfold_locales blast

lemma replace_\<V>:
  assumes
    "\<forall>x \<in> base.dependency_closure \<V> (vars e) \<union> base.dependency_closure \<V>' (vars e).
      \<V> x = \<V>' x"
  shows "type_of \<V> e = type_of \<V>' e"
  using replace_\<V>_welltyped[OF assms]
  by (metis type_of_Some_iff type_of_iff_is_welltyped)

lemma is_ground_replace_\<V>:
  assumes "is_ground e"
  shows "type_of \<V> e = type_of \<V>' e"
proof (rule replace_\<V>)

  show
    "\<forall>x \<in> base.dependency_closure \<V> (vars e) \<union> base.dependency_closure \<V>' (vars e).
      \<V> x = \<V>' x"
    using is_ground_imp[OF assms]
    by simp
qed

lemma is_ground_replace_\<V>_welltyped:
  assumes "is_ground e"
  shows "\<V> \<turnstile> e : \<tau> \<longleftrightarrow> \<V>' \<turnstile> e : \<tau>"
  using is_ground_replace_\<V>[OF assms]
  by (metis type_of_Some_iff)

end


subsection \<open>Updates\<close>

locale typed_subst_update =
  base_typed_substitution +
  generic_subst_update where guard = exists_nonground +
  type: generic_subst_update where
    subst = type_subst and vars = type_vars and is_ground = type_is_ground and
    guard = type.exists_nonground
begin

lemma type_subst_update_not_in:
  assumes "x \<notin> type_vars \<tau>"
  shows "\<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
proof (cases "\<exists>\<tau>. \<not> type_is_ground \<tau>")
  case True

  then show ?thesis
    using assms
    by (rule type.subst_update)
next
  case False

  then show ?thesis
    by simp
qed

lemma type_preserving_on_subst_update_not_in:
  assumes
    exists_nonground: exists_nonground and
    \<sigma>: "type_preserving_on X \<V> \<V>' \<sigma>" and
    x: "x \<notin> X" and
    type_vars:
      "\<And>y \<tau>. y \<in> X \<Longrightarrow> \<V> \<turnstile> y \<cdot>v id_subst : \<tau> \<Longrightarrow> x \<in> type_vars \<tau> \<Longrightarrow>
        \<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
  shows "type_preserving_on X \<V> \<V>' (\<sigma>\<lbrakk>x := u\<rbrakk>)"
proof (intro ballI allI impI)
  fix y \<tau>
  assume y: "y \<in> X" and y_welltyped: "\<V> \<turnstile> y \<cdot>v id_subst : \<tau>"

  have "y \<noteq> x"
    using y x
    by blast

  with exists_nonground have y_update: "y \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = y \<cdot>v \<sigma>"
    by (rule subst_update_other)

  have type_update: "\<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
  proof (cases "x \<in> type_vars \<tau>")
    case True

    with y y_welltyped show ?thesis
      by (rule type_vars)
  next
    case False

    then show ?thesis
      by (rule type_subst_update_not_in)
  qed

  show "\<V>' \<turnstile> y \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> : \<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk>"
    unfolding y_update type_update
    using \<sigma> y y_welltyped
    by blast
qed

lemma type_preserving_on_subst_update_in:
  assumes
    exists_nonground: exists_nonground and
    valid: "is_valid_update x u" and
    \<sigma>: "type_preserving_on X \<V> \<V>' \<sigma>" and
    x_not_in_type: "\<And>\<tau>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow> x \<notin> type_vars \<tau>" and
    update_type: "\<And>\<tau>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow> \<V>' \<turnstile> u : \<tau> \<cdot>\<tau> \<sigma>" and
    type_vars:
      "\<And>y \<tau>. y \<in> X \<Longrightarrow> y \<noteq> x \<Longrightarrow> \<V> \<turnstile> y \<cdot>v id_subst : \<tau> \<Longrightarrow> x \<in> type_vars \<tau> \<Longrightarrow>
        \<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
  shows "type_preserving_on X \<V> \<V>' (\<sigma>\<lbrakk>x := u\<rbrakk>)"
proof (intro ballI allI impI)
  fix y \<tau>
  assume y: "y \<in> X" and y_welltyped: "\<V> \<turnstile> y \<cdot>v id_subst : \<tau>"

  show "\<V>' \<turnstile> y \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> : \<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk>"
  proof (cases "y = x")
    case y_x: True

    have x_update: "x \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = u"
      using exists_nonground valid
      by simp

    have type_update: "\<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
      using x_not_in_type[OF y_welltyped[unfolded y_x]]
      by (rule type_subst_update_not_in)

    show ?thesis
      unfolding y_x x_update type_update
      using update_type y_welltyped y_x
      by blast
  next
    case y_x: False

    with exists_nonground have y_update: "y \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = y \<cdot>v \<sigma>"
      by (rule subst_update_other)

    have type_update: "\<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := u\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
    proof (cases "x \<in> type_vars \<tau>")
      case True

      with y y_x y_welltyped show ?thesis
        by (rule type_vars)
    next
      case False

      then show ?thesis
        by (rule type_subst_update_not_in)
    qed

    show ?thesis
      unfolding y_update type_update
      using \<sigma> y y_welltyped
      by blast
  qed
qed

end

text \<open>No type depends on a variable of the view, e.g.\ on a term variable in a first-order
  polymorphic signature. This rules out types that depend on the expressions of the view.\<close>

locale view_independent_types =
  based_typed_substitution +
  assumes not_depends_on_view_var:
    "\<And>\<V> x y. is_viewable (x \<cdot>v id_subst) \<Longrightarrow> \<not> base.depends_on \<V> y x"

text \<open>Then updating a substitution at a variable of the view with an expression of the variable's
  type preserves the types.\<close>

locale_ext view_independent_typed_subst_update =
  view_independent_types +
  subst_update_view +
  base: typed_subst_update
  via base: base_typed_substitution
begin

lemma type_preserving_on_subst_update:
  assumes
    exists_nonground: exists_nonground and
    x: "is_viewable (x \<cdot>v id_subst)" and
    \<sigma>: "base.type_preserving_on X \<V> \<V>' \<sigma>" and
    e: "\<And>\<tau>. base_welltyped \<V> (x \<cdot>v id_subst) \<tau> \<Longrightarrow> \<V>' \<turnstile> e : \<tau> \<cdot>\<tau> \<sigma>"
  shows "base.type_preserving_on X \<V> \<V>' (\<sigma>\<lbrakk>x := from_view e\<rbrakk>)"
proof (rule base.type_preserving_on_subst_update_in[OF _ _ \<sigma>])

  show base.exists_nonground
    using exists_nonground base_exists_nonground_iff_exists_nonground
    by simp

  show "is_valid_update x (from_view e)"
    using is_valid_update_from_view_iff[OF exists_nonground] x
    by simp

  show "\<And>\<tau>. base_welltyped \<V> (x \<cdot>v id_subst) \<tau> \<Longrightarrow> base_welltyped \<V>' (from_view e) (\<tau> \<cdot>\<tau> \<sigma>)"
    using e
    unfolding base_welltyped_from_view .
qed (use not_depends_on_view_var[OF x] in \<open>auto simp: base.depends_on_def\<close>)

end


subsection \<open>Extending groundings\<close>

text \<open>A variable can be given every ground instance of its type under a substitution that
  preserves the types of the dependencies of the type.\<close>

locale welltyped_retyping =
  base_typed_substitution +
  assumes welltyped_retyping:
    "\<And>\<V> x \<tau> \<gamma>. exists_nonground \<Longrightarrow> \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow>
      type_preserving_within (dependency_closure \<V> (type_vars \<tau>)) \<V> \<gamma> \<Longrightarrow>
      type_is_ground (\<tau> \<cdot>\<tau> \<gamma>) \<Longrightarrow> \<V>(x \<mapsto> \<tau> \<cdot>\<tau> \<gamma>) \<turnstile> x \<cdot>v id_subst : \<tau> \<cdot>\<tau> \<gamma>"

text \<open>Groundings extend to further variables, if every variable of a ground type has a ground
  instance of its type. The instance is a valid update of the variable.\<close>

locale_ext witnessed_typed_substitution =
  typed_subst_update +
  acyclic_dependencies +
  finite_dependency_closure +
  type_vars_subset +
  finite_vars +
  type: vars_grounded_iff_is_grounding where base_is_ground = is_ground +
  base_welltyped_weakening +
  welltyped_retyping
  via type: substitution +
  assumes types_inhabited:
    "\<And>\<V> x \<tau>. exists_nonground \<Longrightarrow> \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow> type_is_ground \<tau> \<Longrightarrow>
      \<exists>\<gamma>. is_ground (x \<cdot>v \<gamma>) \<and> \<V> \<turnstile> x \<cdot>v \<gamma> : \<tau>"
begin

lemma types_witnessed:
  assumes
    exists_nonground: exists_nonground and
    x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and
    \<gamma>: "type_preserving_within (dependency_closure \<V> (type_vars \<tau>)) \<V> \<gamma>" and
    ground: "type_is_ground (\<tau> \<cdot>\<tau> \<gamma>)"
  shows "\<exists>e. is_ground e \<and> \<V> \<turnstile> e : \<tau> \<cdot>\<tau> \<gamma> \<and> is_valid_update x e"
proof -

  have "\<V>(x \<mapsto> \<tau> \<cdot>\<tau> \<gamma>) \<turnstile> x \<cdot>v id_subst : \<tau> \<cdot>\<tau> \<gamma>"
    using exists_nonground x \<gamma> ground
    by (rule welltyped_retyping)

  then obtain \<gamma>' where
    x_\<gamma>': "is_ground (x \<cdot>v \<gamma>')" and
    x_\<gamma>'_type: "\<V>(x \<mapsto> \<tau> \<cdot>\<tau> \<gamma>) \<turnstile> x \<cdot>v \<gamma>' : \<tau> \<cdot>\<tau> \<gamma>"
    using types_inhabited[OF exists_nonground] ground
    by blast

  moreover have "\<V> \<turnstile> x \<cdot>v \<gamma>' : \<tau> \<cdot>\<tau> \<gamma>"
    using x_\<gamma>'_type
    unfolding is_ground_replace_\<V>_welltyped[OF x_\<gamma>', of "\<V>(x \<mapsto> \<tau> \<cdot>\<tau> \<gamma>)" _ \<V>] .

  ultimately show ?thesis
    using is_valid_update_apply_subst[OF exists_nonground]
    by blast
qed

lemma dependency_closure_grounded:
  assumes
    grounding: "\<forall>x \<in> X. is_ground (x \<cdot>v \<gamma>)" and
    \<gamma>: "type_preserving_on (dependency_closure \<V> X) \<V> \<V>' \<gamma>"
  shows "\<forall>x \<in> dependency_closure \<V> X. is_ground (x \<cdot>v \<gamma>)"
proof (rule ballI)
  fix y
  assume "y \<in> dependency_closure \<V> X"

  then show "is_ground (y \<cdot>v \<gamma>)"
  proof (induction rule: dependency_closure_induct)
    case (base x)

    from grounding base show ?case
      by (rule bspec)
  next
    case (step y z)

    note y = step.hyps(1)

    obtain \<tau> where y_\<tau>: "\<V> \<turnstile> y \<cdot>v id_subst : \<tau>" and z: "z \<in> type_vars \<tau>"
      using step.hyps(2)
      unfolding depends_on_def
      by blast

    have "\<V>' \<turnstile> y \<cdot>v \<gamma> : \<tau> \<cdot>\<tau> \<gamma>"
      using \<gamma> y y_\<tau>
      by blast

    with step.IH have "type_vars (\<tau> \<cdot>\<tau> \<gamma>) = {}"
      by (rule type_vars_ground)

    then have "type_is_ground (\<tau> \<cdot>\<tau> \<gamma>)"
      using type.subst_id_subst type.vars_grounded_iff_is_grounding
      by (metis empty_iff)

    then show ?case
      using z
      by (rule type.vars_grounded_if_is_grounding)
  qed
qed

lemma type_preserving_on_ground_subst_extension':
  assumes
    exists_nonground: exists_nonground and
    finite_X: "finite X" and
    finite_Y: "finite Y" and
    \<gamma>_grounding: "\<forall>x \<in> dependency_closure \<V> X. is_ground (x \<cdot>v \<gamma>)" and
    \<gamma>: "type_preserving_within (dependency_closure \<V> X) \<V> \<gamma>" and
    welltyped_env: "welltyped_env_on (X \<union> Y) \<V>"
  obtains \<gamma>' where
    "\<forall>y \<in> dependency_closure \<V> (X \<union> Y). is_ground (y \<cdot>v \<gamma>')"
    "type_preserving_within (dependency_closure \<V> (X \<union> Y)) \<V> \<gamma>'"
    "\<forall>x \<in> dependency_closure \<V> X. x \<cdot>v \<gamma> = x \<cdot>v \<gamma>'"
proof -

  let ?X = "dependency_closure \<V> X" and ?Z = "dependency_closure \<V> (X \<union> Y)"

  let ?P = "\<lambda>H. \<exists>\<sigma>. (\<forall>y \<in> H. is_ground (y \<cdot>v \<sigma>)) \<and> type_preserving_within H \<V> \<sigma> \<and>
    (\<forall>x \<in> ?X. x \<cdot>v \<gamma> = x \<cdot>v \<sigma>)"

  have "?P ?Z"
  proof (rule dependency_closed_induct[of ?Z \<V> ?X ?P])

    show "finite ?Z"
      using finite_X finite_Y
      by (simp add: finite_dependency_closure)
  next
    fix x y
    assume "x \<in> ?Z" "depends_on \<V> x y"

    then show "y \<in> ?Z"
      by (rule dependency_closure_closed)
  next

    show "?X \<subseteq> ?Z"
      by (rule dependency_closure_mono[OF Un_upper1])
  next
    fix x y
    assume "x \<in> ?X" "depends_on \<V> x y"

    then show "y \<in> ?X"
      by (rule dependency_closure_closed)
  next

    show "?P ?X"
      using \<gamma>_grounding \<gamma>
      by blast
  next
    fix H x
    assume
      X_H: "?X \<subseteq> H" and
      H_closed: "\<And>h y. h \<in> H \<Longrightarrow> depends_on \<V> h y \<Longrightarrow> y \<in> H" and
      P_H: "?P H" and
      x: "x \<in> ?Z - H" and
      x_dependencies: "\<And>y. depends_on \<V> x y \<Longrightarrow> y \<in> H"

    from P_H obtain \<sigma> where
      \<sigma>_grounding: "\<forall>y \<in> H. is_ground (y \<cdot>v \<sigma>)" and
      \<sigma>: "type_preserving_within H \<V> \<sigma>" and
      \<sigma>_\<gamma>: "\<forall>y \<in> ?X. y \<cdot>v \<gamma> = y \<cdot>v \<sigma>"
      by blast

    have x_H: "x \<notin> H"
      using x
      by blast

    have "is_welltyped \<V> (x \<cdot>v id_subst)"
      using welltyped_env x
      by blast

    then obtain \<tau> where x_\<tau>: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
      by (elim exE)

    have \<tau>_H: "dependency_closure \<V> (type_vars \<tau>) \<subseteq> H"
    proof (rule dependency_closure_least)

      show "type_vars \<tau> \<subseteq> H"
        using x_\<tau> x_dependencies
        unfolding depends_on_def
        by blast
    next
      fix h y
      assume "h \<in> H" "depends_on \<V> h y"

      then show "y \<in> H"
        by (rule H_closed)
    qed

    have \<tau>_ground: "type_is_ground (\<tau> \<cdot>\<tau> \<sigma>)"
    proof (rule type.is_grounding_if_vars_grounded)

      show "\<forall>y \<in> type_vars \<tau>. is_ground (y \<cdot>v \<sigma>)"
        using \<tau>_H subset_dependency_closure \<sigma>_grounding
        by blast
    qed

    have \<sigma>_\<tau>: "type_preserving_within (dependency_closure \<V> (type_vars \<tau>)) \<V> \<sigma>"
      using \<sigma> \<tau>_H
      by (rule type_preserving_on_subset)

    obtain b where
      b_ground: "is_ground b" and b: "\<V> \<turnstile> b : \<tau> \<cdot>\<tau> \<sigma>" and b_valid: "is_valid_update x b"
      using types_witnessed[OF exists_nonground x_\<tau> \<sigma>_\<tau> \<tau>_ground]
      by blast

    have \<tau>_update: "\<tau> \<cdot>\<tau> \<sigma>\<lbrakk>x := b\<rbrakk> = \<tau> \<cdot>\<tau> \<sigma>"
      using not_in_type_vars_if_welltyped[OF x_\<tau>]
      by (rule type_subst_update_not_in)

    show "?P (insert x H)"
    proof (rule exI[of _ "\<sigma>\<lbrakk>x := b\<rbrakk>"], intro conjI)

      show "\<forall>y \<in> insert x H. is_ground (y \<cdot>v \<sigma>\<lbrakk>x := b\<rbrakk>)"
        using exists_nonground b_ground b_valid \<sigma>_grounding x_H subst_update_other
          subst_update_same
        by (metis insert_iff)
    next

      have "type_preserving_within H \<V> (\<sigma>\<lbrakk>x := b\<rbrakk>)"
      proof (rule type_preserving_on_subst_update_not_in[OF exists_nonground \<sigma> x_H])
        fix y \<tau>'
        assume "y \<in> H" "\<V> \<turnstile> y \<cdot>v id_subst : \<tau>'" "x \<in> type_vars \<tau>'"

        then have "x \<in> H"
          using H_closed
          unfolding depends_on_def
          by blast

        then show "\<tau>' \<cdot>\<tau> \<sigma>\<lbrakk>x := b\<rbrakk> = \<tau>' \<cdot>\<tau> \<sigma>"
          using x_H
          by blast
      qed

      moreover have "type_preserving_within {x} \<V> (\<sigma>\<lbrakk>x := b\<rbrakk>)"
      proof (intro ballI allI impI)
        fix y \<tau>'
        assume y: "y \<in> {x}" and y_\<tau>': "\<V> \<turnstile> y \<cdot>v id_subst : \<tau>'"

        have \<tau>': "\<tau>' = \<tau>"
          using x_\<tau> y y_\<tau>'
          by blast

        show "\<V> \<turnstile> y \<cdot>v \<sigma>\<lbrakk>x := b\<rbrakk> : \<tau>' \<cdot>\<tau> \<sigma>\<lbrakk>x := b\<rbrakk>"
          using y \<tau>' \<tau>_update b b_valid exists_nonground
          by simp
      qed

      ultimately show "type_preserving_within (insert x H) \<V> (\<sigma>\<lbrakk>x := b\<rbrakk>)"
        by blast
    next

      show "\<forall>y \<in> ?X. y \<cdot>v \<gamma> = y \<cdot>v \<sigma>\<lbrakk>x := b\<rbrakk>"
        using \<sigma>_\<gamma> X_H x_H exists_nonground subst_update_other
        by (metis subsetD)
    qed
  qed

  then show thesis
    using that
    by blast
qed

lemma type_preserving_on_ground_subst_extension:
  assumes
    \<gamma>_grounding: "\<forall>x \<in> dependency_closure \<V> (vars e). is_ground (x \<cdot>v \<gamma>)" and
    \<gamma>: "type_preserving_within (dependency_closure \<V> (vars e)) \<V> \<gamma>" and
    welltyped_env: "welltyped_env_on (vars e \<union> vars e') \<V>"
  obtains \<gamma>' where
    "\<forall>y \<in> dependency_closure \<V> (vars e \<union> vars e'). is_ground (y \<cdot>v \<gamma>')"
    "type_preserving_within (dependency_closure \<V> (vars e \<union> vars e')) \<V> \<gamma>'"
    "\<forall>x \<in> dependency_closure \<V> (vars e). x \<cdot>v \<gamma> = x \<cdot>v \<gamma>'"
proof (cases exists_nonground)
  case True

  show ?thesis
    by (rule type_preserving_on_ground_subst_extension'[OF True finite_vars finite_vars
          \<gamma>_grounding \<gamma> welltyped_env that])
next
  case False

  then show ?thesis
    using that is_ground_imp
    by simp
qed

end


subsection \<open>Renamings\<close>

locale typed_renaming =
  typed_substitution +
  assumes is_welltyped_renaming:
    "\<And>\<V> \<V>' e \<rho>. is_renaming \<rho> \<Longrightarrow> base.welltyped_env_on (vars e) \<V> \<Longrightarrow>
      \<forall>x \<in> base.dependency_closure \<V> (vars e). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho> \<Longrightarrow>
      is_welltyped \<V>' (e \<cdot> \<rho>) \<longleftrightarrow> is_welltyped \<V> e"

locale base_welltyped_renaming =
  base_typed_substitution +
  assumes welltyped_renaming:
    "\<And>\<V> \<V>' e \<rho>. is_renaming \<rho> \<Longrightarrow> welltyped_env_on (vars e) \<V> \<Longrightarrow>
      \<forall>x \<in> dependency_closure \<V> (vars e). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho> \<Longrightarrow>
      type_of \<V>' (e \<cdot> \<rho>) = type_of \<V> e \<cdot>\<tau>? \<rho>"

locale_ext base_typed_renaming =
  based_typed_substitution +
  base: base_welltyped_renaming
  via base: base_typed_substitution
begin

lemma welltyped_renaming:
  assumes
    \<rho>: "is_renaming \<rho>" and
    \<V>: "base.welltyped_env_on (vars e) \<V>" and
    rename: "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
  shows "type_of \<V>' (e \<cdot> \<rho>) = type_of \<V> e \<cdot>\<tau>? \<rho>"
proof -

  have "base.welltyped_env_on (base_vars (from_view e)) \<V>"
    using \<V>
    unfolding base_vars_from_view .

  moreover have
    "\<forall>x \<in> base.dependency_closure \<V> (base_vars (from_view e)).
      \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
    using rename
    unfolding base_vars_from_view .

  ultimately have
    "base.type_of \<V>' (from_view e \<cdot>b \<rho>) = base.type_of \<V> (from_view e) \<cdot>\<tau>? \<rho>"
    by (rule base.welltyped_renaming[OF \<rho>])

  then show ?thesis
    unfolding from_view_subst[symmetric] base_type_of_from_view .
qed

sublocale typed_renaming where is_welltyped = is_welltyped
  by unfold_locales (simp add: welltyped_renaming flip: type_of_iff_is_welltyped)

lemma welltyped_renaming_preserve:
  assumes
    "is_renaming \<rho>"
    "base.welltyped_env_on (vars e) \<V>"
    "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
    "\<V> \<turnstile> e : \<tau>"
  shows "\<V>' \<turnstile> e \<cdot> \<rho> : \<tau> \<cdot>\<tau> \<rho>"
  using welltyped_renaming[OF assms(1, 2, 3)] assms(4)
  by (simp add: type_of_Some_iff[symmetric])

end


subsection \<open>Renaming apart\<close>

locale typed_renaming_variables =
  base_typed_substitution +
  renaming_variables
begin

lemma obtain_merged_environment:
  assumes
    exists_nonground: exists_nonground and
    \<rho>: "renames_apart \<rho> V W"
  obtains \<V>\<^sub>3 where
    "\<forall>x \<in> V. \<V>\<^sub>3 x = \<V>\<^sub>1 x"
    "\<forall>x \<in> W. \<V>\<^sub>3 (rename \<rho> x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>"
proof -

  define \<V>\<^sub>3 where
    "\<V>\<^sub>3 y = (if y \<in> rename \<rho> ` W then \<V>\<^sub>2 (inv_into W (rename \<rho>) y) \<cdot>\<tau>? \<rho> else \<V>\<^sub>1 y)" for y

  have inj: "inj (rename \<rho>)"
    using exists_nonground \<rho> inj_rename
    unfolding renames_apart_def
    by blast

  show thesis
  proof (rule that)

    show "\<forall>x \<in> V. \<V>\<^sub>3 x = \<V>\<^sub>1 x"
      using \<rho> exists_nonground
      unfolding renames_apart_def \<V>\<^sub>3_def
      by auto
  next

    show "\<forall>x \<in> W. \<V>\<^sub>3 (rename \<rho> x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>"
      using inj
      unfolding \<V>\<^sub>3_def
      by (simp add: inj_on_subset)
  qed
qed

end

text \<open>Typed premises are renamed apart by renaming one of them apart and transporting its
  environment.\<close>

locale typed_renaming_apart =
  typed_renaming_variables +
  exists_renaming_apart
begin

lemma obtain_typed_renaming_apart:
  assumes
    exists_nonground: exists_nonground and
    finite_V: "finite V" and
    finite_W: "finite W"
  obtains \<rho> \<V>\<^sub>3 where
    "renames_apart \<rho> V W"
    "\<forall>x \<in> V. \<V>\<^sub>3 x = \<V>\<^sub>1 x"
    "\<forall>x \<in> W. \<V>\<^sub>3 (rename \<rho> x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>"
proof -

  obtain \<rho> where \<rho>: "renames_apart \<rho> V W"
    using exists_renaming_apart[OF finite_V finite_W]
    by blast

  moreover obtain \<V>\<^sub>3 where
    "\<forall>x \<in> V. \<V>\<^sub>3 x = \<V>\<^sub>1 x"
    "\<forall>x \<in> W. \<V>\<^sub>3 (rename \<rho> x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>"
    using exists_nonground \<rho>
    by (rule obtain_merged_environment)

  ultimately show thesis
    by (rule that)
qed

end


subsection \<open>Merged groundings\<close>

text \<open>Updating a renamed variable with the value of the original variable is valid, e.g.\ when
  renamings preserve sorts.\<close>

locale valid_renamed_updates =
  is_renaming_imp +
  generic_subst_update where guard = exists_nonground +
  assumes is_valid_update_rename:
    "\<And>\<rho> x \<sigma>. exists_nonground \<Longrightarrow> is_renaming \<rho> \<Longrightarrow> is_valid_update (rename \<rho> x) (x \<cdot>v \<sigma>)"

locale typed_merged_grounding =
  typed_renaming_variables +
  generic_subst_update where guard = exists_nonground +
  finite_dependency_closure +
  type: subst_eq where subst = type_subst and vars = type_vars and is_ground = type_is_ground
begin

lemma type_preserving_on_agree:
  assumes
    \<sigma>: "type_preserving_within (dependency_closure \<V> X) \<V> \<sigma>" and
    agree: "\<forall>x \<in> dependency_closure \<V> X. x \<cdot>v \<sigma>' = x \<cdot>v \<sigma>"
  shows "type_preserving_within (dependency_closure \<V> X) \<V> \<sigma>'"
proof (intro ballI allI impI)
  fix x \<tau>
  assume x: "x \<in> dependency_closure \<V> X" and x_\<tau>: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"

  have "\<tau> \<cdot>\<tau> \<sigma>' = \<tau> \<cdot>\<tau> \<sigma>"
  proof (rule type.subst_eq)
    fix y
    assume "y \<in> type_vars \<tau>"

    then have "y \<in> dependency_closure \<V> X"
      using x x_\<tau> dependency_closure_closed
      unfolding depends_on_def
      by blast

    then show "y \<cdot>v \<sigma>' = y \<cdot>v \<sigma>"
      using agree
      by blast
  qed

  then show "\<V> \<turnstile> x \<cdot>v \<sigma>' : \<tau> \<cdot>\<tau> \<sigma>'"
    using \<sigma> x x_\<tau> agree
    by simp
qed

lemma obtain_merged_grounding:
  assumes
    exists_nonground: exists_nonground and
    finite_W: "finite W" and
    \<rho>: "renames_apart \<rho> V W" and
    valid: "\<forall>y \<in> W. is_valid_update (rename \<rho> y) (y \<cdot>v \<gamma>\<^sub>2)"
  obtains \<gamma> where
    "\<forall>x \<in> V. x \<cdot>v \<gamma> = x \<cdot>v \<gamma>\<^sub>1"
    "\<forall>y \<in> W. y \<cdot>v \<rho> \<odot> \<gamma> = y \<cdot>v \<gamma>\<^sub>2"
proof -

  obtain \<gamma> where
    \<gamma>_W: "\<And>z. z \<in> rename \<rho> ` W \<Longrightarrow>
      is_valid_update z (inv_into W (rename \<rho>) z \<cdot>v \<gamma>\<^sub>2) \<Longrightarrow>
      z \<cdot>v \<gamma> = inv_into W (rename \<rho>) z \<cdot>v \<gamma>\<^sub>2" and
    \<gamma>: "\<And>z. z \<notin> rename \<rho> ` W \<Longrightarrow> z \<cdot>v \<gamma> = z \<cdot>v \<gamma>\<^sub>1"
    using obtain_subst_updates[OF finite_imageI[OF finite_W],
        where f = "\<lambda>z. inv_into W (rename \<rho>) z \<cdot>v \<gamma>\<^sub>2" and \<sigma> = "\<gamma>\<^sub>1"]
      exists_nonground
    by metis

  have renaming: "is_renaming \<rho>"
    using \<rho>
    unfolding renames_apart_def
    by blast

  have inj: "inj (rename \<rho>)"
    using exists_nonground renaming
    by (rule inj_rename)

  show thesis
  proof (rule that)

    show "\<forall>x \<in> V. x \<cdot>v \<gamma> = x \<cdot>v \<gamma>\<^sub>1"
    proof (rule ballI)
      fix x
      assume "x \<in> V"

      then have "x \<notin> rename \<rho> ` W"
        using \<rho> exists_nonground
        unfolding renames_apart_def
        by blast

      then show "x \<cdot>v \<gamma> = x \<cdot>v \<gamma>\<^sub>1"
        by (rule \<gamma>)
    qed
  next

    show "\<forall>y \<in> W. y \<cdot>v \<rho> \<odot> \<gamma> = y \<cdot>v \<gamma>\<^sub>2"
    proof (rule ballI)
      fix y
      assume y: "y \<in> W"

      have inv: "inv_into W (rename \<rho>) (rename \<rho> y) = y"
        using inj y
        by (simp add: inj_on_subset)

      have "y \<cdot>v \<rho> \<odot> \<gamma> = rename \<rho> y \<cdot>v id_subst \<cdot> \<gamma>"
        using exists_nonground renaming
        by (simp add: comp_subst_iff)

      also have "\<dots> = y \<cdot>v \<gamma>\<^sub>2"
        using exists_nonground y valid inv apply_subst_subst \<gamma>_W
        by simp

      finally show "y \<cdot>v \<rho> \<odot> \<gamma> = y \<cdot>v \<gamma>\<^sub>2" .
    qed
  qed
qed

lemma obtain_type_preserving_merged_grounding:
  assumes
    exists_nonground: exists_nonground and
    finite_Y: "finite Y" and
    \<rho>: "renames_apart \<rho> (dependency_closure \<V>\<^sub>1 X) (dependency_closure \<V>\<^sub>2 Y)" and
    \<gamma>\<^sub>1: "type_preserving_within (dependency_closure \<V>\<^sub>1 X) \<V>\<^sub>1 \<gamma>\<^sub>1" and
    \<gamma>\<^sub>2: "type_preserving_within (dependency_closure \<V>\<^sub>2 Y) \<V>\<^sub>2 \<gamma>\<^sub>2" and
    valid: "\<forall>y \<in> dependency_closure \<V>\<^sub>2 Y. is_valid_update (rename \<rho> y) (y \<cdot>v \<gamma>\<^sub>2)"
  obtains \<gamma> where
    "\<forall>x \<in> dependency_closure \<V>\<^sub>1 X. x \<cdot>v \<gamma> = x \<cdot>v \<gamma>\<^sub>1"
    "\<forall>y \<in> dependency_closure \<V>\<^sub>2 Y. y \<cdot>v \<rho> \<odot> \<gamma> = y \<cdot>v \<gamma>\<^sub>2"
    "type_preserving_within (dependency_closure \<V>\<^sub>1 X) \<V>\<^sub>1 \<gamma>"
    "type_preserving_within (dependency_closure \<V>\<^sub>2 Y) \<V>\<^sub>2 (\<rho> \<odot> \<gamma>)"
proof -

  obtain \<gamma> where
    \<gamma>\<^sub>1_\<gamma>: "\<forall>x \<in> dependency_closure \<V>\<^sub>1 X. x \<cdot>v \<gamma> = x \<cdot>v \<gamma>\<^sub>1" and
    \<gamma>\<^sub>2_\<gamma>: "\<forall>y \<in> dependency_closure \<V>\<^sub>2 Y. y \<cdot>v \<rho> \<odot> \<gamma> = y \<cdot>v \<gamma>\<^sub>2"
    using exists_nonground finite_dependency_closure[OF finite_Y] \<rho> valid obtain_merged_grounding
    by blast

  then show thesis
    using \<gamma>\<^sub>1 \<gamma>\<^sub>2 type_preserving_on_agree that
    by presburger
qed

end


subsection \<open>Transport of environments\<close>

text \<open>Along an inference the environment changes: premises are renamed apart, their environments
  are merged, and the typed IMGU substitutes the types. Dependency closures and type-preserving
  groundings follow these changes.\<close>

locale_ext typed_environment_transport =
  base_welltyped_weakening +
  base_welltyped_renaming +
  welltyped_id_subst +
  is_renaming_imp +
  vars_id_subst +
  type: vars_subst where subst = type_subst and vars = type_vars and is_ground = type_is_ground
  via base_substitution
begin

lemma welltyped_id_subst_if_type:
  assumes exists_nonground and "x \<in> dependency_closure \<V> X" and "welltyped_env_on X \<V>" and
    "\<V> x = Some \<tau>"
  shows "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
  using assms welltyped_id_subst_type
  by fastforce

lemma dependency_closure_subset_if_agree:
  assumes
    exists_nonground: exists_nonground and
    X: "welltyped_env_on X \<V>" and
    agree: "\<forall>x \<in> dependency_closure \<V> X. \<V>' x = \<V> x"
  shows "dependency_closure \<V>' X \<subseteq> dependency_closure \<V> X"
proof (rule dependency_closure_least[OF subset_dependency_closure])
  fix x y
  assume x: "x \<in> dependency_closure \<V> X" and "depends_on \<V>' x y"

  then obtain \<tau> where "\<V>' \<turnstile> x \<cdot>v id_subst : \<tau>" and y: "y \<in> type_vars \<tau>"
    unfolding depends_on_def
    by blast

  then have "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
    using welltyped_id_subst_if_type[OF exists_nonground x X] welltyped_id_subst_type agree x
      exists_nonground
    by metis

  with y have "depends_on \<V> x y"
    unfolding depends_on_def
    by blast

  with x show "y \<in> dependency_closure \<V> X"
    by (rule dependency_closure_closed)
qed

lemma vars_rename:
  assumes exists_nonground and "is_renaming \<rho>"
  shows "vars (x \<cdot>v \<rho>) = {rename \<rho> x}"
  using vars_id_subst[OF assms(1), of "rename \<rho> x"]
  unfolding id_subst_rename[OF assms] .

lemma dependency_closure_rename_subset:
  assumes
    exists_nonground: exists_nonground and
    \<rho>: "is_renaming \<rho>" and
    X: "welltyped_env_on X \<V>" and
    rename: "\<forall>x \<in> dependency_closure \<V> X. \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
  shows "dependency_closure \<V>' (rename \<rho> ` X) \<subseteq> rename \<rho> ` dependency_closure \<V> X"
proof (rule dependency_closure_least)

  show "rename \<rho> ` X \<subseteq> rename \<rho> ` dependency_closure \<V> X"
    using subset_dependency_closure
    by blast
next
  fix x' y
  assume "x' \<in> rename \<rho> ` dependency_closure \<V> X" "depends_on \<V>' x' y"

  then obtain x \<tau> where
    x: "x \<in> dependency_closure \<V> X" and
    "\<V>' \<turnstile> rename \<rho> x \<cdot>v id_subst : \<tau>" and
    y: "y \<in> type_vars \<tau>"
    unfolding depends_on_def
    by blast

  then have "\<V> x \<cdot>\<tau>? \<rho> = Some \<tau>"
    using welltyped_id_subst_type[OF exists_nonground] rename
    by metis

  then obtain \<tau>\<^sub>x where \<tau>\<^sub>x: "\<V> x = Some \<tau>\<^sub>x" and \<tau>: "\<tau> = \<tau>\<^sub>x \<cdot>\<tau> \<rho>"
    by blast

  obtain z where z: "z \<in> type_vars \<tau>\<^sub>x" and y_z: "y = rename \<rho> z"
    using y
    unfolding \<tau>
    by (auto simp: type.vars_subst vars_rename[OF exists_nonground \<rho>])

  have "depends_on \<V> x z"
    using welltyped_id_subst_if_type[OF exists_nonground x X \<tau>\<^sub>x] z
    unfolding depends_on_def
    by blast

  then show "y \<in> rename \<rho> ` dependency_closure \<V> X"
    using x y_z dependency_closure_closed
    by blast
qed

lemma dependency_closure_type_subst_env_subset:
  assumes
    exists_nonground: exists_nonground and
    X: "welltyped_env_on (X \<union> range_vars \<mu>) \<V>"
  shows "dependency_closure (\<V> \<cdot>\<V> \<mu>) X \<subseteq> dependency_closure \<V> (X \<union> range_vars \<mu>)"
proof (rule dependency_closure_least)

  show "X \<subseteq> dependency_closure \<V> (X \<union> range_vars \<mu>)"
    using subset_dependency_closure
    by blast
next
  fix x y
  assume x: "x \<in> dependency_closure \<V> (X \<union> range_vars \<mu>)" and "depends_on (\<V> \<cdot>\<V> \<mu>) x y"

  then obtain \<tau>' where "\<V> \<cdot>\<V> \<mu> \<turnstile> x \<cdot>v id_subst : \<tau>'" and y: "y \<in> type_vars \<tau>'"
    unfolding depends_on_def
    by blast

  then have "\<V> x \<cdot>\<tau>? \<mu> = Some \<tau>'"
    using welltyped_id_subst_type[OF exists_nonground]
    by fastforce

  then obtain \<tau> where \<tau>: "\<V> x = Some \<tau>" and \<tau>': "\<tau>' = \<tau> \<cdot>\<tau> \<mu>"
    by blast

  obtain z where z: "z \<in> type_vars \<tau>" and y_z: "y \<in> vars (z \<cdot>v \<mu>)"
    using y
    unfolding \<tau>' type.vars_subst
    by blast

  show "y \<in> dependency_closure \<V> (X \<union> range_vars \<mu>)"
  proof (cases "z \<in> subst_domain \<mu>")
    case True

    then have "y \<in> range_vars \<mu>"
      using y_z
      unfolding range_vars_def
      by blast

    then show ?thesis
      using subset_dependency_closure[of "X \<union> range_vars \<mu>" \<V>]
      by blast
  next
    case False

    then have "y = z"
      using y_z vars_id_subst[OF exists_nonground]
      unfolding subst_domain_def
      by auto

    moreover have "depends_on \<V> x z"
      using welltyped_id_subst_if_type[OF exists_nonground x X \<tau>] z
      unfolding depends_on_def
      by blast

    ultimately show ?thesis
      using x dependency_closure_closed
      by blast
  qed
qed

lemma type_preserving_on_rename:
  assumes
    exists_nonground: exists_nonground and
    \<rho>: "is_renaming \<rho>" and
    X: "welltyped_env_on X \<V>" and
    rename: "\<forall>x \<in> dependency_closure \<V> X. \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
  shows "type_preserving_on (dependency_closure \<V> X) \<V> \<V>' \<rho>"
proof (intro ballI allI impI)
  fix x \<tau>
  assume x: "x \<in> dependency_closure \<V> X" and \<tau>: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"

  have x_closure: "dependency_closure \<V> (vars (x \<cdot>v id_subst)) \<subseteq> dependency_closure \<V> X"
    using x dependency_closure_mono[of "{x}" "dependency_closure \<V> X" \<V>]
    unfolding vars_id_subst[OF exists_nonground]
    by simp

  have "type_of \<V>' (x \<cdot>v id_subst \<cdot> \<rho>) = type_of \<V> (x \<cdot>v id_subst) \<cdot>\<tau>? \<rho>"
    using X rename x_closure
    by (intro welltyped_renaming[OF \<rho>]) blast+

  then show "\<V>' \<turnstile> x \<cdot>v \<rho> : \<tau> \<cdot>\<tau> \<rho>"
    using \<tau>
    unfolding comp_subst_iff[OF exists_nonground, symmetric]
    by (simp flip: type_of_Some_iff)
qed

text \<open>A substitution absorbed by a typed IMGU \<open>\<mu>\<close>, e.g.\ a grounding of the unified expressions,
  also preserves the types of \<open>\<V> \<cdot>\<V> \<mu>\<close>.\<close>

lemma type_preserving_on_type_subst_env:
  assumes
    exists_nonground: exists_nonground and
    X: "\<forall>x \<in> X. is_welltyped \<V> (x \<cdot>v id_subst)" and
    \<sigma>: "type_preserving_within X \<V> \<sigma>" and
    \<mu>_\<sigma>: "\<mu> \<odot> \<sigma> = \<sigma>"
  shows "type_preserving_on X (\<V> \<cdot>\<V> \<mu>) \<V> \<sigma>"
proof (intro ballI allI impI)
  fix x \<tau>'
  assume x: "x \<in> X" and "\<V> \<cdot>\<V> \<mu> \<turnstile> x \<cdot>v id_subst : \<tau>'"

  then have "\<V> x \<cdot>\<tau>? \<mu> = Some \<tau>'"
    using welltyped_id_subst_type[OF exists_nonground]
    by fastforce

  then obtain \<tau> where \<tau>: "\<V> x = Some \<tau>" and \<tau>': "\<tau>' = \<tau> \<cdot>\<tau> \<mu>"
    by blast

  have "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
    using X x \<tau> welltyped_id_subst_type[OF exists_nonground]
    by fastforce

  then have "\<V> \<turnstile> x \<cdot>v \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    using \<sigma> x
    by blast

  then show "\<V> \<turnstile> x \<cdot>v \<sigma> : \<tau>' \<cdot>\<tau> \<sigma>"
    unfolding \<tau>' type.subst_comp_subst[symmetric] \<mu>_\<sigma> .
qed

text \<open>Groundings of two premises renamed apart preserve the types of the merged environment.\<close>

lemma type_preserving_on_merged_environment:
  assumes
    exists_nonground: exists_nonground and
    \<rho>: "is_renaming \<rho>" and
    X: "welltyped_env_on X \<V>\<^sub>1" and
    Y: "welltyped_env_on Y \<V>\<^sub>2" and
    agree: "\<forall>x \<in> dependency_closure \<V>\<^sub>1 X. \<V>\<^sub>3 x = \<V>\<^sub>1 x" and
    rename: "\<forall>y \<in> dependency_closure \<V>\<^sub>2 Y. \<V>\<^sub>3 (rename \<rho> y) = \<V>\<^sub>2 y \<cdot>\<tau>? \<rho>" and
    \<gamma>\<^sub>1_grounding: "\<forall>x \<in> dependency_closure \<V>\<^sub>1 X. is_ground (x \<cdot>v \<gamma>)" and
    \<gamma>\<^sub>1: "type_preserving_within (dependency_closure \<V>\<^sub>1 X) \<V>\<^sub>1 \<gamma>" and
    \<gamma>\<^sub>2_grounding: "\<forall>y \<in> dependency_closure \<V>\<^sub>2 Y. is_ground (y \<cdot>v \<rho> \<odot> \<gamma>)" and
    \<gamma>\<^sub>2: "type_preserving_within (dependency_closure \<V>\<^sub>2 Y) \<V>\<^sub>2 (\<rho> \<odot> \<gamma>)"
  shows "type_preserving_within (dependency_closure \<V>\<^sub>3 (X \<union> rename \<rho> ` Y)) \<V>\<^sub>3 \<gamma>"
proof -

  have X_closure: "dependency_closure \<V>\<^sub>3 X \<subseteq> dependency_closure \<V>\<^sub>1 X"
    using exists_nonground X agree
    by (rule dependency_closure_subset_if_agree)

  have Y_closure: "dependency_closure \<V>\<^sub>3 (rename \<rho> ` Y) \<subseteq> rename \<rho> ` dependency_closure \<V>\<^sub>2 Y"
    using exists_nonground \<rho> Y rename
    by (rule dependency_closure_rename_subset)

  have rename_\<gamma>: "rename \<rho> y \<cdot>v \<gamma> = y \<cdot>v \<rho> \<odot> \<gamma>" for y
    using
      comp_subst_iff[OF exists_nonground, of "rename \<rho> y" id_subst \<gamma>]
      comp_subst_iff[OF exists_nonground, of y \<rho> \<gamma>]
    by (simp add: id_subst_rename[OF exists_nonground \<rho>])

  have "type_preserving_on (dependency_closure \<V>\<^sub>3 X) \<V>\<^sub>3 \<V>\<^sub>1 \<gamma>"
  proof (intro ballI allI impI)
    fix x \<tau>
    assume "x \<in> dependency_closure \<V>\<^sub>3 X" "\<V>\<^sub>3 \<turnstile> x \<cdot>v id_subst : \<tau>"

    then show "\<V>\<^sub>1 \<turnstile> x \<cdot>v \<gamma> : \<tau> \<cdot>\<tau> \<gamma>"
      using
        X_closure agree \<gamma>\<^sub>1 welltyped_id_subst_type[OF exists_nonground]
        welltyped_id_subst_if_type[OF exists_nonground _ X]
      by (metis subsetD)
  qed

  moreover have "type_preserving_on (dependency_closure \<V>\<^sub>3 (rename \<rho> ` Y)) \<V>\<^sub>3 \<V>\<^sub>2 \<gamma>"
  proof (intro ballI allI impI)
    fix x' \<tau>
    assume "x' \<in> dependency_closure \<V>\<^sub>3 (rename \<rho> ` Y)" and \<tau>: "\<V>\<^sub>3 \<turnstile> x' \<cdot>v id_subst : \<tau>"

    then obtain y where y: "y \<in> dependency_closure \<V>\<^sub>2 Y" and x': "x' = rename \<rho> y"
      using Y_closure
      by blast

    then have "\<V>\<^sub>2 y \<cdot>\<tau>? \<rho> = Some \<tau>"
      using \<tau> rename welltyped_id_subst_type[OF exists_nonground]
      by metis

    then obtain \<tau>\<^sub>y where \<tau>\<^sub>y: "\<V>\<^sub>2 y = Some \<tau>\<^sub>y" and \<tau>_\<tau>\<^sub>y: "\<tau> = \<tau>\<^sub>y \<cdot>\<tau> \<rho>"
      by blast

    have "\<V>\<^sub>2 \<turnstile> y \<cdot>v \<rho> \<odot> \<gamma> : \<tau>\<^sub>y \<cdot>\<tau> \<rho> \<odot> \<gamma>"
      using \<gamma>\<^sub>2 y welltyped_id_subst_if_type[OF exists_nonground y Y \<tau>\<^sub>y]
      by blast

    then show "\<V>\<^sub>2 \<turnstile> x' \<cdot>v \<gamma> : \<tau> \<cdot>\<tau> \<gamma>"
      unfolding x' rename_\<gamma> \<tau>_\<tau>\<^sub>y type.subst_comp_subst .
  qed

  moreover have "\<forall>x \<in> dependency_closure \<V>\<^sub>3 (X \<union> rename \<rho> ` Y). is_ground (x \<cdot>v \<gamma>)"
    using X_closure Y_closure \<gamma>\<^sub>1_grounding \<gamma>\<^sub>2_grounding rename_\<gamma>
    by auto

  ultimately show ?thesis
    using
      type_preserving_on_if_grounding[of "dependency_closure \<V>\<^sub>3 X" \<gamma> \<V>\<^sub>3 \<V>\<^sub>1 \<V>\<^sub>3]
      type_preserving_on_if_grounding[of "dependency_closure \<V>\<^sub>3 (rename \<rho> ` Y)" \<gamma> \<V>\<^sub>3 \<V>\<^sub>2 \<V>\<^sub>3]
    unfolding dependency_closure_union type_preserving_on_union ball_Un
    by blast
qed

end


subsection \<open>Dependencies of the variables of types\<close>

text \<open>The variables of the type of an expression are dependencies of its variables.\<close>

locale type_vars_dependencies =
  typed_environment_transport +
  base_welltyped_vars +
  type_vars_subset
begin

lemma type_vars_subset_dependency_closure:
  assumes exists_nonground: exists_nonground and e: "\<V> \<turnstile> e : \<tau>"
  shows "type_vars \<tau> \<subseteq> dependency_closure \<V> (vars e)"
proof (rule subsetI)
  fix y
  assume "y \<in> type_vars \<tau>"

  then consider
    "y \<in> vars e" |
    x \<tau>\<^sub>x where "x \<in> vars e" "\<V> x = Some \<tau>\<^sub>x" "y \<in> type_vars \<tau>\<^sub>x"
    using type_vars_subset[OF e] ran_restrictD
    by fast

  then show "y \<in> dependency_closure \<V> (vars e)"
  proof cases
    case 1

    then show ?thesis
      using subset_dependency_closure
      by blast
  next
    case 2

    have x: "x \<in> dependency_closure \<V> (vars e)"
      using 2(1) subset_dependency_closure
      by blast

    have "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>\<^sub>x"
      using
        welltyped_id_subst_if_type[OF exists_nonground x welltyped_env_on_if_welltyped[OF e] 2(2)] .

    then show ?thesis
      using dependency_closure_closed[OF x] 2(3)
      unfolding depends_on_def
      by blast
  qed
qed

end


subsection \<open>Typed ground instances\<close>

text \<open>Expressions over a typed base with inhabited types. A typed ground instance of an instance
  under a type-preserving substitution is a typed ground instance of the expression, and a typed
  ground instance of one expression extends to further expressions.\<close>

locale_ext typed_ground_instances =
  is_welltyped_vars +
  vars_subst +
  subst_eq +
  finite_vars +
  base: typed_environment_transport +
  base: witnessed_typed_substitution +
  base: base_welltyped_vars +
  base: generic_base_typed_subst_stability
  via base: base_typed_substitution, base: generic_typed_abstract_substitution
begin

sublocale_ext base: type_vars_dependencies
  via base: base_typed_substitution
  by unfold_locales

text \<open>A type-preserving substitution maps the dependencies of variables to variables that the
  instances of the variables depend on.\<close>

lemma dependency_closure_subst_subset:
  assumes
    exists_nonground: base.exists_nonground and
    \<sigma>: "base.type_preserving_on (base.dependency_closure \<V> X) \<V> \<V>' \<sigma>"
  shows
    "base.dependency_closure \<V>' (\<Union>x \<in> base.dependency_closure \<V> X. base_vars (x \<cdot>v \<sigma>)) \<subseteq>
      base.dependency_closure \<V>' (\<Union>x \<in> X. base_vars (x \<cdot>v \<sigma>))"
    (is "_ \<subseteq> ?closure")
proof (rule base.dependency_closure_least)

  show "(\<Union>x \<in> base.dependency_closure \<V> X. base_vars (x \<cdot>v \<sigma>)) \<subseteq> ?closure"
  proof (rule UN_least)
    fix x
    assume "x \<in> base.dependency_closure \<V> X"

    then show "base_vars (x \<cdot>v \<sigma>) \<subseteq> ?closure"
    proof (induction rule: base.dependency_closure_induct)
      case (base x)

      then show ?case
        using base.subset_dependency_closure[of "\<Union>x \<in> X. base_vars (x \<cdot>v \<sigma>)" \<V>']
        by blast
    next
      case (step y z)

      obtain \<tau> where y: "base_welltyped \<V> (y \<cdot>v id_subst) \<tau>" and z: "z \<in> type_vars \<tau>"
        using step.hyps(2)
        unfolding base.depends_on_def
        by blast

      have y_\<sigma>: "base_welltyped \<V>' (y \<cdot>v \<sigma>) (\<tau> \<cdot>\<tau> \<sigma>)"
        using \<sigma> step.hyps(1) y
        by blast

      have "base_vars (z \<cdot>v \<sigma>) \<subseteq> base.dependency_closure \<V>' (base_vars (y \<cdot>v \<sigma>))"
        using z base.type_vars_subset_dependency_closure[OF exists_nonground y_\<sigma>]
        unfolding base.type.vars_subst
        by blast

      then show ?case
        using base.dependency_closure_mono[OF step.IH]
        by fastforce
    qed
  qed
next
  fix x y
  assume "x \<in> ?closure" "base.depends_on \<V>' x y"

  then show "y \<in> ?closure"
    by (rule base.dependency_closure_closed)
qed

lemma is_typed_ground_instance_subst:
  assumes
    e: "is_welltyped \<V> e" and
    \<sigma>: "\<V> \<turnstile> \<sigma> : \<V>' on e" and
    \<gamma>: "is_typed_ground_instance \<V>' (e \<cdot> \<sigma>) \<gamma>"
  shows "is_typed_ground_instance \<V> e (\<sigma> \<odot> \<gamma>)"
proof (cases base.exists_nonground)
  case False

  then show ?thesis
    using e \<sigma> \<gamma> is_ground_imp
    unfolding base_exists_nonground_iff_exists_nonground
    by auto
next
  case exists_nonground: True

  have e_\<sigma>_\<gamma>: "is_ground (e \<cdot> \<sigma> \<odot> \<gamma>)"
    using \<gamma>
    by simp

  have \<sigma>_\<gamma>: "base.type_preserving_on (base.dependency_closure \<V> (vars e)) \<V> \<V>' (\<sigma> \<odot> \<gamma>)"
  proof (intro ballI allI impI)
    fix x \<tau>
    assume x: "x \<in> base.dependency_closure \<V> (vars e)" and x_\<tau>: "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>"

    have x_\<sigma>: "base_welltyped \<V>' (x \<cdot>v \<sigma>) (\<tau> \<cdot>\<tau> \<sigma>)"
      using \<sigma> x x_\<tau>
      by blast

    have
      "base.dependency_closure \<V>' (base_vars (x \<cdot>v \<sigma>)) \<subseteq>
        base.dependency_closure \<V>' (\<Union>x \<in> base.dependency_closure \<V> (vars e). base_vars (x \<cdot>v \<sigma>))"
      using x
      by (intro base.dependency_closure_mono) blast

    also have "\<dots> \<subseteq> base.dependency_closure \<V>' (vars (e \<cdot> \<sigma>))"
      unfolding vars_subst image_image
      using \<sigma>
      by (intro dependency_closure_subst_subset[OF exists_nonground]) blast

    finally have "base.type_preserving_on_dependencies \<V>' \<gamma> \<V>' (x \<cdot>v \<sigma>)"
      using \<gamma> base.welltyped_env_on_if_welltyped[OF x_\<sigma>]
      by blast

    then have "base_welltyped \<V>' (base_subst (x \<cdot>v \<sigma>) \<gamma>) (\<tau> \<cdot>\<tau> \<sigma> \<cdot>\<tau> \<gamma>)"
      using x_\<sigma>
      by (rule base.typed_subst_stability)

    then show "base_welltyped \<V>' (x \<cdot>v \<sigma> \<odot> \<gamma>) (\<tau> \<cdot>\<tau> \<sigma> \<odot> \<gamma>)"
      unfolding base.comp_subst_iff[OF exists_nonground] base.type.subst_comp_subst .
  qed

  moreover have "\<forall>x \<in> base.dependency_closure \<V> (vars e). base_is_ground (x \<cdot>v \<sigma> \<odot> \<gamma>)"
    using base.dependency_closure_grounded[OF _ \<sigma>_\<gamma>] e_\<sigma>_\<gamma> vars_grounded_if_is_grounding
    by blast

  ultimately show ?thesis
    using e \<sigma> e_\<sigma>_\<gamma> base.type_preserving_on_if_grounding
    by blast
qed

lemma is_typed_ground_instance_subset:
  assumes "is_welltyped \<V> e" "vars e \<subseteq> vars e'" "is_typed_ground_instance \<V> e' \<gamma>"
  shows "is_typed_ground_instance \<V> e \<gamma>"
proof (intro conjI)

  show "is_welltyped \<V> e"
    using assms(1) .
next

  show "is_ground (e \<cdot> \<gamma>)"
    using assms vars_grounded_if_is_grounding
    by (blast intro: is_grounding_if_vars_grounded)
next

  show "base.welltyped_env_on (vars e) \<V>"
    using assms base.dependency_closure_mono
    by blast
next

  show "base.type_preserving_within (base.dependency_closure \<V> (vars e)) \<V> \<gamma>"
    using assms base.dependency_closure_mono
    by blast
qed

text \<open>A grounding absorbed by a substitution \<open>\<mu>\<close> gives typed ground instances in \<open>\<V> \<cdot>\<V> \<mu>\<close> of the
  expressions whose variables, together with those introduced by \<open>\<mu>\<close>, are dependencies of a
  typed ground instance.\<close>

lemma is_typed_ground_instance_type_subst_env:
  assumes
    \<gamma>: "is_typed_ground_instance \<V> e \<gamma>" and
    e': "is_welltyped (\<V> \<cdot>\<V> \<mu>) e'" and
    vars: "vars e' \<union> range_vars \<mu> \<subseteq> base.dependency_closure \<V> (vars e)" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>"
  shows "is_typed_ground_instance (\<V> \<cdot>\<V> \<mu>) e' \<gamma>"
proof (cases base.exists_nonground)
  case False

  then show ?thesis
    using e' is_ground_imp
    unfolding base_exists_nonground_iff_exists_nonground
    by auto
next
  case exists_nonground: True

  let ?X = "base.dependency_closure \<V> (vars e)"
  let ?X' = "base.dependency_closure (\<V> \<cdot>\<V> \<mu>) (vars e')"

  have X_grounding: "\<forall>x \<in> ?X. base_is_ground (x \<cdot>v \<gamma>)"
    using \<gamma> base.dependency_closure_grounded vars_grounded_if_is_grounding
    by blast

  have "base.welltyped_env_on (vars e' \<union> range_vars \<mu>) \<V>"
    using \<gamma> vars
    by (rule_tac base.welltyped_env_on_subset) blast+

  then have "?X' \<subseteq> base.dependency_closure \<V> (vars e' \<union> range_vars \<mu>)"
    by (rule base.dependency_closure_type_subst_env_subset[OF exists_nonground])

  also have "\<dots> \<subseteq> ?X"
    using base.dependency_closure_mono[OF vars, of \<V>]
    by simp

  finally have X'_X: "?X' \<subseteq> ?X" .

  have X'_grounding: "\<forall>x \<in> ?X'. base_is_ground (x \<cdot>v \<gamma>)"
    using X'_X X_grounding
    by blast

  have "base.type_preserving_on ?X' (\<V> \<cdot>\<V> \<mu>) \<V> \<gamma>"
    using \<gamma> X'_X
    by (intro base.type_preserving_on_type_subst_env[OF exists_nonground _ _ \<mu>_\<gamma>]) blast+

  then have "base.type_preserving_within ?X' (\<V> \<cdot>\<V> \<mu>) \<gamma>"
    by (rule base.type_preserving_on_if_grounding[OF X'_grounding])

  moreover have "is_ground (e' \<cdot> \<gamma>)"
    using vars X_grounding
    by (blast intro: is_grounding_if_vars_grounded)

  ultimately show ?thesis
    using e' is_welltyped_imp_welltyped_env_on
    by blast
qed

text \<open>A typed IMGU that the grounding absorbs and that introduces only dependencies of the instance
  keeps the instances of subexpressions typed in the substituted environment.\<close>

lemma is_typed_ground_instance_imgu:
  assumes
    \<gamma>: "is_typed_ground_instance \<V> e \<gamma>" and
    \<mu>_\<gamma>: "\<mu> \<odot> \<gamma> = \<gamma>" and
    range_vars: "range_vars \<mu> \<subseteq> base.dependency_closure \<V> (vars e)" and
    e': "vars e' \<subseteq> vars e" and
    e'_\<mu>: "is_welltyped (\<V> \<cdot>\<V> \<mu>) (e' \<cdot> \<mu>)"
  shows "is_typed_ground_instance (\<V> \<cdot>\<V> \<mu>) (e' \<cdot> \<mu>) \<gamma>"
proof -

  have vars: "vars (e' \<cdot> \<mu>) \<union> range_vars \<mu> \<subseteq> base.dependency_closure \<V> (vars e)"
    using vars_subst_subset[of e' \<mu>] e' range_vars base.subset_dependency_closure[of "vars e" \<V>]
    by blast

  show ?thesis
    using is_typed_ground_instance_type_subst_env[OF \<gamma> e'_\<mu> vars \<mu>_\<gamma>] .
qed

lemma obtain_typed_ground_instance_extension:
  assumes
    \<gamma>: "is_typed_ground_instance \<V> e \<gamma>" and
    e': "is_welltyped \<V> e'"
  obtains \<gamma>' where
    "is_typed_ground_instance \<V> e' \<gamma>'"
    "e \<cdot> \<gamma>' = e \<cdot> \<gamma>"
proof (cases base.exists_nonground)
  case False

  then show ?thesis
    using that e' is_ground_imp
    unfolding base_exists_nonground_iff_exists_nonground
    by auto
next
  case exists_nonground: True

  have e'_\<V>: "base.welltyped_env_on (vars e') \<V>"
    using is_welltyped_imp_welltyped_env_on[OF e'] .

  have "\<forall>x \<in> base.dependency_closure \<V> (vars e). base_is_ground (x \<cdot>v \<gamma>)"
    using \<gamma> base.dependency_closure_grounded vars_grounded_if_is_grounding
    by blast

  moreover have "base.welltyped_env_on (vars e \<union> vars e') \<V>"
    using \<gamma> e'_\<V>
    by (simp add: ball_Un)

  ultimately obtain \<gamma>' where
    \<gamma>'_grounding: "\<forall>x \<in> base.dependency_closure \<V> (vars e \<union> vars e'). base_is_ground (x \<cdot>v \<gamma>')" and
    \<gamma>': "base.type_preserving_within (base.dependency_closure \<V> (vars e \<union> vars e')) \<V> \<gamma>'" and
    \<gamma>_\<gamma>': "\<forall>x \<in> base.dependency_closure \<V> (vars e). x \<cdot>v \<gamma> = x \<cdot>v \<gamma>'"
    using
      base.type_preserving_on_ground_subst_extension'[OF exists_nonground finite_vars finite_vars]
      \<gamma>
    by blast

  show thesis
  proof (rule that)

    show "is_typed_ground_instance \<V> e' \<gamma>'"
      using \<gamma>'_grounding \<gamma>' e' e'_\<V> base.subset_dependency_closure[of "vars e'" \<V>]
      by (auto intro!: is_grounding_if_vars_grounded)
  next

    show "e \<cdot> \<gamma>' = e \<cdot> \<gamma>"
      using \<gamma>_\<gamma>' base.subset_dependency_closure subst_eq
      by (metis subsetD)
  qed
qed

end


subsection \<open>Typed IMGUs\<close>

(* TODO: Can we also prove typed versions of exists_imgu_set and exists_imgu_sets? *)
locale_ext exists_typed_imgu =
  based_typed_substitution +
  base: generic_exists_typed_imgu
  via base: generic_typed_abstract_substitution
begin

sublocale_ext generic_exists_typed_imgu
  via generic_typed_abstract_substitution
proof unfold_locales
  fix \<V> \<V>' \<upsilon> e e'
  presume
    "\<V> \<turnstile> \<upsilon> : \<V>' on e"
    "\<V> \<turnstile> \<upsilon> : \<V>' on e'"
    "is_welltyped \<V> e"
    "is_welltyped \<V> e'"
    "from_view e \<cdot>b \<upsilon> = from_view e' \<cdot>b \<upsilon>"

  then obtain \<mu> where
    "base.is_typed_imgu \<V> \<mu> {{from_view e, from_view e'}}"
    unfolding base_vars_from_view[symmetric] base_welltyped_from_view[symmetric]
    by (rule base.obtains_typed_imgu)

  then have "is_typed_imgu \<V> \<mu> {{e, e'}}"
    by (rule base_is_typed_imgu_from_view)

  then show "\<exists>\<mu>. is_typed_imgu \<V> \<mu> {{e, e'}}"
    by (rule exI)
next
  fix \<upsilon> e e'
  assume "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"

  then show "from_view e \<cdot>b \<upsilon> = from_view e' \<cdot>b \<upsilon>"
    using from_view_subst
    by metis
qed

lemma obtain_typed_imgu:
  assumes "type_preserving_unifier \<V> \<V>' \<upsilon> e e'" "is_welltyped \<V> e" "is_welltyped \<V> e'"
  obtains \<mu> where "is_typed_imgu \<V> \<mu> {{e, e'}}"
  using assms(1) obtains_typed_imgu[OF _ _ assms(2,3)]
  by auto

end

text \<open>Typed IMGUs that introduce only variables of the dependency closure of the unified
  expressions.\<close>

locale base_exists_typed_imgu_range_vars =
  base_typed_substitution +
  assumes exists_typed_imgu_range_vars:
    "\<And>\<V> \<V>' \<upsilon> e e'. type_preserving_unifier \<V> \<V>' \<upsilon> e e' \<Longrightarrow>
      is_welltyped \<V> e \<Longrightarrow> is_welltyped \<V> e' \<Longrightarrow>
      \<exists>\<mu>. is_typed_imgu \<V> \<mu> {{e, e'}} \<and> range_vars \<mu> \<subseteq> dependency_closure \<V> (vars e \<union> vars e')"
begin

sublocale_ext generic_exists_typed_imgu
  via generic_typed_abstract_substitution
proof unfold_locales
  fix \<V> \<V>' \<upsilon> e e'
  assume
    e: "\<V> \<turnstile> \<upsilon> : \<V>' on e" and
    e': "\<V> \<turnstile> \<upsilon> : \<V>' on e'" and
    welltyped: "is_welltyped \<V> e" "is_welltyped \<V> e'" and
    unifier: "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"

  have "type_preserving_unifier \<V> \<V>' \<upsilon> e e'"
    using e e' unifier
    by (simp add: ball_Un)

  then have
    "\<exists>\<mu>. is_typed_imgu \<V> \<mu> {{e, e'}} \<and>
      range_vars \<mu> \<subseteq> dependency_closure \<V> (vars e \<union> vars e')"
    using welltyped
    by (rule exists_typed_imgu_range_vars)

  then show "\<exists>\<mu>. is_typed_imgu \<V> \<mu> {{e, e'}}"
    by blast
qed

end

locale_ext exists_typed_imgu_range_vars =
  based_typed_substitution +
  base: base_exists_typed_imgu_range_vars
  via base: base_typed_substitution
begin

sublocale exists_typed_imgu
  by unfold_locales

lemma obtain_typed_imgu_range_vars:
  assumes "type_preserving_unifier \<V> \<V>' \<upsilon> e e'" "is_welltyped \<V> e" "is_welltyped \<V> e'"
  obtains \<mu> where
    "is_typed_imgu \<V> \<mu> {{e, e'}}"
    "range_vars \<mu> \<subseteq> base.dependency_closure \<V> (vars e \<union> vars e')"
proof -

  have unifier: "base.type_preserving_unifier \<V> \<V>' \<upsilon> (from_view e) (from_view e')"
    using assms(1)
    unfolding base_vars_from_view from_view_subst[symmetric]
    by simp

  have welltyped: "base.is_welltyped \<V> (from_view e)" "base.is_welltyped \<V> (from_view e')"
    using assms(2, 3)
    unfolding base_welltyped_from_view .

  obtain \<mu> where
    "base.is_typed_imgu \<V> \<mu> {{from_view e, from_view e'}}"
    "range_vars \<mu> \<subseteq> base.dependency_closure \<V> (base_vars (from_view e) \<union> base_vars (from_view e'))"
    using base.exists_typed_imgu_range_vars[OF unifier welltyped]
    by blast

  then show thesis
    using that base_is_typed_imgu_from_view
    unfolding base_vars_from_view
    by blast
qed

text \<open>A grounding that preserves the types of a scope and unifies two expressions of the scope
  absorbs a typed IMGU of them that introduces only dependencies of the scope.\<close>

lemma obtain_absorbed_typed_imgu:
  assumes
    env: "base.welltyped_env_on X \<V>" and
    \<gamma>: "base.type_preserving_within (base.dependency_closure \<V> X) \<V> \<gamma>" and
    vars: "vars e \<union> vars e' \<subseteq> X" and
    e: "is_welltyped \<V> e" and
    e': "is_welltyped \<V> e'" and
    unifier: "e \<cdot> \<gamma> = e' \<cdot> \<gamma>"
  obtains \<mu> where
    "is_typed_imgu \<V> \<mu> {{e, e'}}"
    "\<mu> \<odot> \<gamma> = \<gamma>"
    "range_vars \<mu> \<subseteq> base.dependency_closure \<V> X"
proof -

  have closure: "base.dependency_closure \<V> (vars e \<union> vars e') \<subseteq> base.dependency_closure \<V> X"
    using base.dependency_closure_mono[OF vars] .

  have \<gamma>_unifier: "type_preserving_unifier \<V> \<V> \<gamma> e e'"
    using env \<gamma> vars closure unifier
    by blast

  obtain \<mu> where
    \<mu>: "is_typed_imgu \<V> \<mu> {{e, e'}}" and
    range_vars: "range_vars \<mu> \<subseteq> base.dependency_closure \<V> (vars e \<union> vars e')"
    using obtain_typed_imgu_range_vars[OF \<gamma>_unifier e e'] .

  have "\<mu> \<odot> \<gamma> = \<gamma>"
    using is_typed_imgu_absorption[OF \<mu>, of \<gamma> \<V>] \<gamma>_unifier
    by (simp add: is_unifier_iff)

  then show thesis
    using that \<mu> range_vars closure
    by blast
qed

end


subsection \<open>Homomorphisms of typed substitutions\<close>

locale welltyped_embed =
  type_embed: injection where f = type_embed
  for
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'e \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) and
    welltyped' :: "('v \<rightharpoonup> 'ty') \<Rightarrow> 'e' \<Rightarrow> 'ty' \<Rightarrow> bool" and
    embed :: "'e \<Rightarrow> 'e'" and
    type_embed :: "'ty \<Rightarrow> 'ty'" and
    exists_nonground :: bool +
  assumes welltyped_embed_iff:
    "\<And>\<V> e \<tau>'. exists_nonground \<Longrightarrow>
      welltyped' (map_option type_embed \<circ> \<V>) (embed e) \<tau>' \<longleftrightarrow> (\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> e : \<tau>)"
begin

lemma same_type_embed_iff:
  assumes exists_nonground
  shows
    "(\<exists>\<tau>'. \<forall>e \<in> E. welltyped' (map_option type_embed \<circ> \<V>) (embed e) \<tau>') \<longleftrightarrow>
      (\<exists>\<tau>. \<forall>e \<in> E. \<V> \<turnstile> e : \<tau>)"
  using assms type_embed.inj welltyped_embed_iff
  by (metis (mono_tags, opaque_lifting) the_inv_f_f)

end

text \<open>A homomorphism of typed substitutions maps the expressions and the types of one typed base to
  those of another one, over the same variables, along one map of the substitutions. Typing is
  preserved and reflected: an image is welltyped in the image of an environment exactly with the
  images of the types of its preimage. The map of the types is injective, so expressions have a
  common type exactly if their images have one.\<close>

locale base_typed_substitution_homomorphism =
  base_substitution_homomorphism +
  base_typed_substitution +
  type: substitution_action_homomorphism where
    subst = type_subst and is_ground = type_is_ground and vars = type_vars and
    subst' = type_subst' and is_ground' = type_is_ground' and vars' = type_vars' and
    embed = type_embed +
  welltyped_embed where
    welltyped' = welltyped' and type_embed = type_embed and
    exists_nonground = exists_nonground +
  target: base_typed_substitution where
    comp_subst = comp_subst' and id_subst = id_subst' and subst = subst' and
    is_ground = is_ground' and vars = vars' and apply_subst = apply_subst' and
    type_subst = type_subst' and type_vars = type_vars' and type_is_ground = type_is_ground' and
    welltyped = welltyped'
  for type_subst' type_vars' type_is_ground' type_embed welltyped'
begin

abbreviation env_embed where
  "env_embed \<V> \<equiv> map_option type_embed \<circ> \<V>"

lemma welltyped_embed_var_iff:
  assumes exists_nonground
  shows
    "welltyped' (env_embed \<V>) (apply_subst' x id_subst') \<tau>' \<longleftrightarrow>
      (\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> x \<cdot>v id_subst : \<tau>)"
  using welltyped_embed_iff[OF assms, of \<V> "x \<cdot>v id_subst"]
  unfolding embed_var[OF assms] .

lemma depends_on_env_embed:
  assumes exists_nonground
  shows "target.depends_on (env_embed \<V>) = depends_on \<V>"
  unfolding target.depends_on_def depends_on_def welltyped_embed_var_iff[OF assms] fun_eq_iff
  by (fastforce simp: type.vars_embed)

lemma dependency_closure_env_embed:
  assumes exists_nonground
  shows "target.dependency_closure (env_embed \<V>) X = dependency_closure \<V> X"
  unfolding target.dependency_closure_def dependency_closure_def depends_on_env_embed[OF assms] ..

lemma is_welltyped_embed_var_iff:
  assumes exists_nonground
  shows
    "target.is_welltyped (env_embed \<V>) (apply_subst' x id_subst') \<longleftrightarrow>
      is_welltyped \<V> (x \<cdot>v id_subst)"
  unfolding welltyped_embed_var_iff[OF assms]
  by blast

end

text \<open>On expressions over a typed base, the homomorphism of the bases determines the types: an
  image is welltyped in the image of an environment exactly if its preimage is welltyped.\<close>

locale typed_substitution_homomorphism =
  typed_substitution +
  base: base_typed_substitution_homomorphism where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped and subst' = base_subst' and vars' = base_vars' and
    is_ground' = base_is_ground' and welltyped' = base_welltyped' and embed = base_embed +
  substitution_action_homomorphism +
  target: typed_substitution where
    comp_subst = comp_subst' and id_subst = id_subst' and is_ground = is_ground' and
    vars = vars' and subst = subst' and apply_subst = apply_subst' and
    base_subst = base_subst' and base_vars = base_vars' and base_is_ground = base_is_ground' and
    type_subst = type_subst' and type_vars = type_vars' and type_is_ground = type_is_ground' and
    base_welltyped = base_welltyped' and is_welltyped = is_welltyped'
  for base_subst' base_vars' base_is_ground' base_welltyped' base_embed is_welltyped' +
  assumes is_welltyped_embed_iff:
    "\<And>\<V> e. base.exists_nonground \<Longrightarrow>
      is_welltyped' (map_option type_embed \<circ> \<V>) (embed e) \<longleftrightarrow> is_welltyped \<V> e"

locale based_typed_substitution_homomorphism =
  based_typed_substitution +
  base: base_typed_substitution_homomorphism where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped and subst' = base_subst' and vars' = base_vars' and
    is_ground' = base_is_ground' and welltyped' = base_welltyped' and embed = base_embed +
  view_homomorphism where
    to = to_view and "from" = from_view and is_viewable = is_viewable and
    to' = to_view' and from' = from_view' and is_viewable' = is_viewable' and
    base_embed = base_embed +
  target: based_typed_substitution where
    comp_subst = comp_subst' and id_subst = id_subst' and is_ground = is_ground' and
    vars = vars' and base_subst = base_subst' and base_is_ground = base_is_ground' and
    base_vars = base_vars' and is_viewable = is_viewable' and to_view = to_view' and
    from_view = from_view' and subst_to_view = subst_to_view' and
    subst_from_view = subst_from_view' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and type_vars = type_vars' and apply_subst = apply_subst' and
    base_welltyped = base_welltyped' and welltyped = welltyped' and subst = subst'
  for base_subst' base_vars' base_is_ground' base_welltyped' base_embed to_view' from_view'
    is_viewable' is_ground' vars' subst_to_view' subst_from_view' welltyped' subst'
begin

sublocale view_action_homomorphism where
  to = to_view and "from" = from_view and is_viewable = is_viewable and
  to' = to_view' and from' = from_view' and is_viewable' = is_viewable' and
  base_action = base_subst and base_action' = base_subst' and monoid_embed = subst_embed and
  action = subst and action' = subst'
  by unfold_locales (simp_all add: from_view_subst target.from_view_subst base.embed_subst)

sublocale welltyped_embed where exists_nonground = base.exists_nonground
proof unfold_locales
  fix \<V> e \<tau>'
  assume base.exists_nonground

  then show
    "welltyped' (base.env_embed \<V>) (embed e) \<tau>' \<longleftrightarrow> (\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> e : \<tau>)"
    unfolding target.base_welltyped_from_view[symmetric] base_welltyped_from_view[symmetric]
      from_embed
    by (rule base.welltyped_embed_iff)
qed

sublocale typed_substitution_homomorphism where
  is_welltyped = is_welltyped and is_welltyped' = target.is_welltyped
proof unfold_locales
  fix e

  show "vars' (embed e) = vars e"
    unfolding target.base_vars_from_view[symmetric] base_vars_from_view[symmetric] from_embed
      base.vars_embed ..

  show "is_ground' (embed e) \<longleftrightarrow> is_ground e"
    unfolding base.view_is_ground_eq target.base.view_is_ground_eq from_embed
      base.is_ground_embed ..
next
  fix \<V> e
  assume base.exists_nonground

  then show "target.is_welltyped (base.env_embed \<V>) (embed e) \<longleftrightarrow> is_welltyped \<V> e"
    by (simp add: welltyped_embed_iff)
qed

end

context base_typed_substitution_homomorphism
begin

sublocale_ext based_typed_substitution_homomorphism where
  to_view = id and from_view = id and subst_to_view = subst and subst_from_view = subst and
  is_viewable = "single_sort_viewable the_sort" and to_view' = id and from_view' = id and
  subst_to_view' = subst' and subst_from_view' = subst' and
  is_viewable' = "single_sort_viewable the_sort"
  for the_sort :: 'sort
  via base_typed_substitution_homomorphism
  by unfold_locales simp

end


subsection \<open>Typed evaluation\<close>

locale typed_valuation =
  base_typed_substitution where
    subst = subst and vars = vars and apply_subst = apply_subst and welltyped = welltyped +
  evaluation where subst = subst and vars = vars and apply_subst = apply_subst and eval = eval
  for
    subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>\<close> 69) and
    vars :: "'base \<Rightarrow> 'v set" and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'base \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) and
    eval :: "'base \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" +
  fixes has_type :: "('v \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'ty \<Rightarrow> bool"
begin

text \<open>A typed valuation mirrors \<^term>\<open>type_preserving_on\<close>.\<close>

definition typed_valuation_on :: "'v set \<Rightarrow> ('v \<rightharpoonup> 'ty) \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> bool" where
  "typed_valuation_on X \<V> \<alpha> \<longleftrightarrow>
    (\<forall>x \<in> X. is_valid_value x (\<alpha> x) \<and> (\<forall>\<tau>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<longrightarrow> has_type \<alpha> (\<alpha> x) \<tau>))"

text \<open>The types are non-empty if the type of every variable has a value that is valid for the
  variable, under every typed valuation of the variables of the type and their dependencies. This
  is a predicate, not a law: a typed evaluation may have a type without values.\<close>

definition nonempty_types :: bool where
  "nonempty_types \<longleftrightarrow>
    (\<forall>\<V> x \<tau> \<alpha>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<longrightarrow>
      typed_valuation_on (dependency_closure \<V> (type_vars \<tau>)) \<V> \<alpha> \<longrightarrow>
      (\<exists>a. is_valid_value x a \<and> has_type \<alpha> a \<tau>))"

lemma nonempty_typesI:
  assumes
    "\<And>\<V> x \<tau> \<alpha>. \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow>
      typed_valuation_on (dependency_closure \<V> (type_vars \<tau>)) \<V> \<alpha> \<Longrightarrow>
      \<exists>a. is_valid_value x a \<and> has_type \<alpha> a \<tau>"
  shows nonempty_types
  using assms
  by (simp add: nonempty_types_def)

lemma nonempty_typesD:
  assumes
    nonempty_types
    "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
    "typed_valuation_on (dependency_closure \<V> (type_vars \<tau>)) \<V> \<alpha>"
  obtains a where "is_valid_value x a" "has_type \<alpha> a \<tau>"
  using assms nonempty_types_def
  by blast

end

text \<open>A typed valuation whose types are non-empty.\<close>

locale nonempty_typed_valuation =
  typed_valuation +
  assumes nonempty_types: nonempty_types

text \<open>A typed evaluation: a substitution of a type commutes with the evaluation, and the value of
  a welltyped expression has its type.\<close>

locale typed_evaluation =
  typed_valuation +
  assumes
    has_type_subst:
      "\<And>\<V> x \<tau> \<sigma> \<alpha> a. exists_nonground \<Longrightarrow> \<V> \<turnstile> x \<cdot>v id_subst : \<tau> \<Longrightarrow>
        (\<And>x. x \<in> type_vars (\<tau> \<cdot>\<tau> \<sigma>) \<Longrightarrow> is_valid_value x (\<alpha> x)) \<Longrightarrow>
        has_type \<alpha> a (\<tau> \<cdot>\<tau> \<sigma>) \<longleftrightarrow> has_type (\<lambda>x. eval (x \<cdot>v \<sigma>) \<alpha>) a \<tau>" and
    eval_welltyped:
      "\<And>\<V> e \<tau> \<alpha>. exists_nonground \<Longrightarrow> \<V> \<turnstile> e : \<tau> \<Longrightarrow>
        typed_valuation_on (dependency_closure \<V> (vars e)) \<V> \<alpha> \<Longrightarrow>
        has_type \<alpha> (eval e \<alpha>) \<tau>"

text \<open>A typed evaluation of the target of a homomorphism restricts to the source: an expression has
  the value of its image, and a value has a type if it has the image of the type. The restriction
  is a typed evaluation.\<close>

locale_ext typed_evaluation_restriction =
  base_typed_substitution_homomorphism +
  target: typed_evaluation
  via target: base_typed_substitution
begin

definition restrict_eval where
  "restrict_eval e = eval (embed e)"

definition restrict_has_type where
  "restrict_has_type \<alpha> a \<tau> = has_type \<alpha> a (type_embed \<tau>)"

sublocale restrict: typed_valuation where eval = restrict_eval and has_type = restrict_has_type
proof unfold_locales
  fix x \<alpha>
  assume exists_nonground "is_valid_value x (\<alpha> x)"

  then show "restrict_eval (x \<cdot>v id_subst) \<alpha> = \<alpha> x"
    using target.eval_var[OF target_exists_nonground]
    unfolding restrict_eval_def
    by (simp add: embed_var)
next
  fix e \<sigma> \<alpha>
  assume valid: "\<And>x. x \<in> vars (e \<cdot> \<sigma>) \<Longrightarrow> is_valid_value x (\<alpha> x)"

  have
    "eval (embed e) (\<lambda>x. eval (apply_subst' x (subst_embed \<sigma>)) \<alpha>) =
      eval (embed e) (\<lambda>x. eval (embed (x \<cdot>v \<sigma>)) \<alpha>)"
    by
      (cases exists_nonground)
      (auto simp: is_ground_imp vars_embed apply_subst_embed intro: target.eval_cong)

  then show "restrict_eval (e \<cdot> \<sigma>) \<alpha> = restrict_eval e (\<lambda>x. restrict_eval (x \<cdot>v \<sigma>) \<alpha>)"
    using target.eval_subst[of "embed e" "subst_embed \<sigma>" \<alpha>, folded embed_subst]  valid
    unfolding restrict_eval_def
    by (simp add: vars_embed)
next

  show "restrict_eval e \<alpha> = restrict_eval e \<alpha>'" if "\<And>x. x \<in> vars e \<Longrightarrow> \<alpha> x = \<alpha>' x" for e \<alpha> \<alpha>'
    using that
    unfolding restrict_eval_def
    by (auto intro: target.eval_cong simp: vars_embed)
next
  fix x \<sigma> \<alpha>
  assume
    exists_nonground: exists_nonground and
    valid: "\<And>y. y \<in> vars (x \<cdot>v \<sigma>) \<Longrightarrow> is_valid_value y (\<alpha> y)"

  show "is_valid_value x (restrict_eval (x \<cdot>v \<sigma>) \<alpha>)"
    using
      valid
      target.is_valid_value_eval[
        OF target_exists_nonground[OF exists_nonground], of x "subst_embed \<sigma>" \<alpha>]
    unfolding restrict_eval_def apply_subst_embed[OF exists_nonground]
    by (simp add: vars_embed)
qed

lemma typed_valuation_on_restrict_iff:
  assumes exists_nonground
  shows "restrict.typed_valuation_on X \<V> \<alpha> \<longleftrightarrow> target.typed_valuation_on X (env_embed \<V>) \<alpha>"
  unfolding restrict.typed_valuation_on_def target.typed_valuation_on_def
    welltyped_embed_var_iff[OF assms] restrict_has_type_def
  by fast

text \<open>The restriction is a typed evaluation: its laws are those of the evaluation at the
  images.\<close>

sublocale_ext restrict: typed_evaluation
  via restrict: typed_valuation
proof unfold_locales

  show
    "restrict_has_type \<alpha> a (\<tau> \<cdot>\<tau> \<sigma>) \<longleftrightarrow>
      restrict_has_type (\<lambda>y. restrict_eval (y \<cdot>v \<sigma>) \<alpha>) a \<tau>"
    if
      exists_nonground: exists_nonground and
      x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and
      valid: "\<And>y. y \<in> type_vars (\<tau> \<cdot>\<tau> \<sigma>) \<Longrightarrow> is_valid_value y (\<alpha> y)"
    for \<V> x \<tau> \<sigma> \<alpha> a
  proof -

    have "welltyped' (env_embed \<V>) (apply_subst' x id_subst') (type_embed \<tau>)"
      using x welltyped_embed_var_iff[OF exists_nonground]
      by fast

    then show ?thesis
      using
        valid
        target.has_type_subst[
          OF target_exists_nonground[OF exists_nonground],
          of "env_embed \<V>" x "type_embed \<tau>" "subst_embed \<sigma>" \<alpha> a,
          folded type.embed_subst, unfolded apply_subst_embed[OF exists_nonground]]
      unfolding restrict_has_type_def restrict_eval_def
      by (simp add: type.vars_embed)
  qed
next

  show "restrict_has_type \<alpha> (restrict_eval e \<alpha>) \<tau>"
    if
      exists_nonground: exists_nonground and
      e: "\<V> \<turnstile> e : \<tau>" and
      typed: "restrict.typed_valuation_on (dependency_closure \<V> (vars e)) \<V> \<alpha>"
    for \<V> e \<tau> \<alpha>
  proof -

    have "welltyped' (env_embed \<V>) (embed e) (type_embed \<tau>)"
      using e welltyped_embed_iff[OF exists_nonground]
      by fast

    moreover have
      "target.typed_valuation_on
        (target.dependency_closure (env_embed \<V>) (vars' (embed e))) (env_embed \<V>) \<alpha>"
      using typed
      unfolding typed_valuation_on_restrict_iff[OF exists_nonground]
        dependency_closure_env_embed[OF exists_nonground] vars_embed .

    ultimately show ?thesis
      unfolding restrict_has_type_def restrict_eval_def
      by (rule target.eval_welltyped[OF target_exists_nonground[OF exists_nonground]])
  qed
qed

lemma nonempty_types_restrict:
  assumes exists_nonground: exists_nonground and nonempty: target.nonempty_types
  shows restrict.nonempty_types
proof (rule restrict.nonempty_typesI)
  fix \<V> x \<tau> \<alpha>
  assume
    x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and
    typed: "restrict.typed_valuation_on (dependency_closure \<V> (type_vars \<tau>)) \<V> \<alpha>"

  have "welltyped' (env_embed \<V>) (apply_subst' x id_subst') (type_embed \<tau>)"
    using x welltyped_embed_var_iff[OF exists_nonground]
    by fast

  moreover have
    "target.typed_valuation_on
      (target.dependency_closure (env_embed \<V>) (type_vars' (type_embed \<tau>))) (env_embed \<V>) \<alpha>"
    using typed
    unfolding
      typed_valuation_on_restrict_iff[OF exists_nonground]
      dependency_closure_env_embed[OF exists_nonground] type.vars_embed .

  ultimately obtain a where "is_valid_value x a" "has_type \<alpha> a (type_embed \<tau>)"
    using target.nonempty_typesD[OF nonempty]
    by blast

  then show "\<exists>a. is_valid_value x a \<and> restrict_has_type \<alpha> a \<tau>"
    unfolding restrict_has_type_def
    by blast
qed

end

text \<open>A typed evaluation of the target expands a typed evaluation of the source, if its
  restriction is the evaluation of the source. With variables, the types of the source are then
  non-empty if those of the target are.\<close>

locale typed_evaluation_expansion =
  typed_evaluation_restriction +
  fixes source_eval source_has_type
  assumes
    restrict_eval_eq: "restrict_eval = source_eval" and
    restrict_has_type_eq: "restrict_has_type = source_has_type"
begin

sublocale_ext source: typed_evaluation where eval = source_eval and has_type = source_has_type
  via base_typed_substitution
  unfolding restrict_eval_eq[symmetric] restrict_has_type_eq[symmetric]
  by unfold_locales

lemma nonempty_types_if_target_nonempty_types:
  assumes exists_nonground target.nonempty_types
  shows source.nonempty_types
  using nonempty_types_restrict[OF assms]
  unfolding restrict_eval_eq restrict_has_type_eq .

end

text \<open>Two typed valuations of the same expressions agree if a typed valuation of the first is one
  of the second on the dependencies of variables with types, and the evaluations have the same
  value under a valuation whose values are valid for the second.\<close>

locale typed_evaluation_agreement =
  typed_valuation where subst = subst and eval = eval +
  other: typed_valuation where
    subst = subst and eval = other_eval and is_valid_value = other_is_valid_value and
    has_type = other_has_type
  for
    subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>\<close> 69) and
    eval :: "'base \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" and
    other_eval :: "'base \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" and
    other_is_valid_value other_has_type +
  assumes
    typed_valuation_on_other:
      "\<And>X \<V> \<alpha>. welltyped_env_on X \<V> \<Longrightarrow> typed_valuation_on (dependency_closure \<V> X) \<V> \<alpha> \<Longrightarrow>
        other.typed_valuation_on (dependency_closure \<V> X) \<V> \<alpha>" and
    eval_other:
      "\<And>e \<alpha>. (\<And>x. x \<in> vars e \<Longrightarrow> other_is_valid_value x (\<alpha> x)) \<Longrightarrow> eval e \<alpha> = other_eval e \<alpha>"

end
