theory Typed_Substitution_Lifting
  imports
    Typed_Substitution
    Substitution_Lifting
begin


section \<open>Liftings of Typed Substitutions\<close>

text \<open>The variables of a lifted expression are those of its sub-expressions, so a substitution
  preserves their types and dependencies if it does so for the sub-expressions.\<close>

locale typed_vars_lifting =
  base: base_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  based_substitution_lifting +
  sub: typed_substitution where
    subst = sub_subst and vars = sub_vars and is_ground = sub_is_ground and
    is_welltyped = sub_is_welltyped
  for sub_is_welltyped
begin

lemma type_preserving_on_dependencies_iff:
  "base.welltyped_env_on (vars e) \<V> \<and>
    base.type_preserving_on (base.dependency_closure \<V> (vars e)) \<V> \<V>' \<sigma> \<longleftrightarrow>
    (\<forall>s \<in> to_set e. sub.type_preserving_on_dependencies \<V> \<sigma> \<V>' s)"
  unfolding vars_def
  by auto

text \<open>A substitution that preserves the types of the sub-expressions whose variables are
  welltyped preserves the types of the lifted expressions whose variables are welltyped.\<close>

lemma type_preserving_on_dependencies_if_sub:
  assumes
    sub: "\<And>s. base.welltyped_env_on (sub_vars s) \<V> \<Longrightarrow>
      sub.type_preserving_on_dependencies \<V> \<sigma> \<V>' s" and
    e: "base.welltyped_env_on (vars e) \<V>"
  shows
    "base.welltyped_env_on (vars e) \<V> \<and>
      base.type_preserving_on (base.dependency_closure \<V> (vars e)) \<V> \<V>' \<sigma>"
  unfolding type_preserving_on_dependencies_iff
proof (rule ballI, rule sub)
  fix s
  assume "s \<in> to_set e"

  then show "base.welltyped_env_on (sub_vars s) \<V>"
    using e base.dependency_closure_mono[of "sub_vars s" "vars e" \<V>]
    unfolding vars_def
    by blast
qed

end

text \<open>A lifted expression is welltyped if all its sub-expressions are welltyped.\<close>

locale typed_substitution_lifting = typed_vars_lifting
begin

definition is_welltyped where
  "is_welltyped \<V> e \<longleftrightarrow> (\<forall>sub \<in> to_set e. sub_is_welltyped \<V> sub)"

sublocale typed_substitution where
  vars = vars and is_ground = is_ground and is_welltyped = is_welltyped
  by unfold_locales

named_notation type_preserving_on_dependencies: type_preserving_on_dependencies

end

text \<open>A combination of sub-expressions in a magma is welltyped if all its parts are.\<close>

locale natural_magma_typed_substitution_lifting =
  typed_substitution_lifting +
  natural_magma
begin

lemma is_welltyped_add [simp]:
  "is_welltyped \<V> (add sub e) \<longleftrightarrow> sub_is_welltyped \<V> sub \<and> is_welltyped \<V> e"
  unfolding is_welltyped_def
  by simp

lemma is_welltyped_plus [simp]:
  "is_welltyped \<V> (plus e e') \<longleftrightarrow> is_welltyped \<V> e \<and> is_welltyped \<V> e'"
  unfolding is_welltyped_def
  by auto

end

locale natural_magma_with_empty_typed_substitution_lifting =
  natural_magma_typed_substitution_lifting +
  natural_magma_with_empty
begin

lemma is_welltyped_empty [simp]: "is_welltyped \<V> empty"
  unfolding is_welltyped_def
  by simp

end

locale all_ground_typed_substitution_lifting =
  typed_substitution_lifting +
  all_ground_lifting
begin

sublocale_ext all_ground_typed_substitution
  via typed_substitution
  by unfold_locales

end

locale_ext typed_subst_stability_lifting =
  typed_substitution_lifting +
  sub: typed_subst_stability
  via sub: typed_substitution \<mapsto> typed_substitution
begin

sublocale_ext typed_subst_stability
  via typed_substitution
proof unfold_locales
  fix \<V> \<V>' e \<sigma>
  assume "\<V> \<turnstile> \<sigma> : \<V>' on e" "is_welltyped \<V> e"

  then have "sub_is_welltyped \<V>' (s \<cdot>\<^sub>s \<sigma>)" if "s \<in> to_set e" for s
    using that
    unfolding vars_def is_welltyped_def
    by (intro sub.is_welltyped_subst_stability) auto

  then show "is_welltyped \<V>' (e \<cdot> \<sigma>)"
    unfolding is_welltyped_def
    by simp
qed

end

locale_ext typed_subst_stability_strong_lifting =
  typed_substitution_lifting +
  sub: typed_subst_stability_strong
  via sub: typed_substitution \<mapsto> typed_substitution
begin

sublocale_ext typed_subst_stability_strong
  via typed_substitution
proof unfold_locales
  fix \<V> \<V>' e \<sigma>
  assume \<sigma>: "\<V> \<turnstile> \<sigma> : \<V>' on e"

  have "sub_is_welltyped \<V>' (s \<cdot>\<^sub>s \<sigma>) \<longleftrightarrow> sub_is_welltyped \<V> s" if "s \<in> to_set e" for s
    using \<sigma> that
    unfolding vars_def
    by (intro sub.is_welltyped_subst_stability_iff) auto

  then show "is_welltyped \<V>' (e \<cdot> \<sigma>) \<longleftrightarrow> is_welltyped \<V> e"
    unfolding is_welltyped_def
    by simp
qed

end

locale_ext replaceable_\<V>_lifting =
  typed_substitution_lifting +
  sub: replaceable_\<V>
  via sub: typed_substitution \<mapsto> typed_substitution
begin

sublocale_ext replaceable_\<V>
  via typed_substitution
proof unfold_locales
  fix \<V> \<V>' e
  assume
    \<V>_\<V>': "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V> x = \<V>' x" and
    welltyped: "is_welltyped \<V> e"

  have "sub_is_welltyped \<V>' s" if s: "s \<in> to_set e" for s
  proof (rule sub.is_welltyped_replace_\<V>)

    show "\<forall>x \<in> base.dependency_closure \<V> (sub_vars s). \<V> x = \<V>' x"
      using \<V>_\<V>' s base.dependency_closure_mono[of "sub_vars s" "vars e" \<V>]
      unfolding vars_def
      by blast
  next

    show "sub_is_welltyped \<V> s"
      using welltyped s
      unfolding is_welltyped_def
      by blast
  qed

  then show "is_welltyped \<V>' e"
    unfolding is_welltyped_def
    by simp
qed

end

locale_ext is_welltyped_vars_lifting =
  typed_substitution_lifting +
  sub: is_welltyped_vars
  via sub: typed_substitution \<mapsto> typed_substitution
begin

sublocale_ext is_welltyped_vars
  via typed_substitution
proof unfold_locales
  fix \<V> e
  assume "is_welltyped \<V> e"

  then show "base.welltyped_env_on (vars e) \<V>"
    using sub.is_welltyped_imp_welltyped_env_on
    unfolding is_welltyped_def vars_def
    by auto
qed

end

locale_ext typed_renaming_lifting =
  typed_substitution_lifting +
  sub: typed_renaming
  via sub: typed_substitution \<mapsto> typed_substitution
begin

sublocale_ext typed_renaming
  via typed_substitution
proof unfold_locales
  fix \<V> \<V>' e \<rho>
  assume
    \<rho>: "base.is_renaming \<rho>" and
    \<V>: "base.welltyped_env_on (vars e) \<V>" and
    rename: "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"

  have "sub_is_welltyped \<V>' (s \<cdot>\<^sub>s \<rho>) \<longleftrightarrow> sub_is_welltyped \<V> s" if "s \<in> to_set e" for s
    using \<V> rename that
    unfolding vars_def
    by (intro sub.is_welltyped_renaming[OF \<rho>]) auto

  then show "is_welltyped \<V>' (e \<cdot> \<rho>) \<longleftrightarrow> is_welltyped \<V> e"
    unfolding is_welltyped_def
    by simp
qed

end


section \<open>Liftings of typed substitution homomorphisms\<close>

text \<open>An expression is welltyped in the image of an environment exactly if its sub-expressions
  are, and for homogeneous liftings exactly if they have a common type.\<close>

locale typed_substitution_homomorphism_lifting =
  substitution_action_homomorphism_lifting +
  typed_substitution_lifting +
  sub: typed_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and vars = sub_vars and
    subst' = sub_subst' and is_ground' = sub_is_ground' and vars' = sub_vars' and
    embed = sub_embed and is_welltyped = sub_is_welltyped and
    is_welltyped' = sub_is_welltyped' +
  target: typed_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and apply_subst = apply_subst' and
    type_vars = type_vars' and sub_subst = sub_subst' and sub_is_ground = sub_is_ground' and
    sub_vars = sub_vars' and to_set = to_set' and subst = subst' and base_subst = base_subst' and
    base_is_ground = base_is_ground' and base_vars = base_vars' and
    base_welltyped = base_welltyped' and sub_is_welltyped = sub_is_welltyped'
  for sub_is_welltyped'
begin

sublocale typed_substitution_homomorphism where
  subst = subst and is_ground = is_ground and vars = vars and subst' = subst' and
  is_ground' = target.is_ground and vars' = target.vars and is_welltyped = is_welltyped and
  is_welltyped' = target.is_welltyped
  by
    unfold_locales
    (auto simp: is_welltyped_def target.is_welltyped_def to_set'_embed sub.is_welltyped_embed_iff)

end


section \<open>Homogeneous liftings\<close>

text \<open>A lifted expression is welltyped if all its sub-expressions have the same type, e.g.\ both
  sides of an equation.\<close>

locale homogeneous_typed_substitution_lifting =
  base: base_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  based_substitution_lifting +
  sub: based_typed_substitution where
    subst = sub_subst and vars = sub_vars and is_ground = sub_is_ground and
    welltyped = sub_welltyped
  for sub_welltyped
begin

definition is_welltyped where
  "is_welltyped \<V> e \<longleftrightarrow> (\<exists>\<tau>. \<forall>sub \<in> to_set e. sub_welltyped \<V> sub \<tau>)"

sublocale typed_vars_lifting where sub_is_welltyped = sub.is_welltyped
  by unfold_locales

sublocale typed_substitution where
  vars = vars and is_ground = is_ground and is_welltyped = is_welltyped
  by unfold_locales

named_notation type_preserving_on_dependencies: type_preserving_on_dependencies

end

locale_ext homogeneous_typed_subst_stability_lifting =
  homogeneous_typed_substitution_lifting +
  sub: base_typed_subst_stability
  via sub: based_typed_substitution
begin

sublocale_ext typed_subst_stability
  via typed_substitution
  by unfold_locales (fastforce simp: is_welltyped_def vars_def)

end

locale_ext homogeneous_replaceable_\<V>_lifting =
  homogeneous_typed_substitution_lifting +
  sub: base_replaceable_\<V>
  via sub: based_typed_substitution
begin

sublocale_ext replaceable_\<V>
  via typed_substitution
proof unfold_locales
  fix \<V> \<V>' e
  assume
    \<V>_\<V>': "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V> x = \<V>' x" and
    "is_welltyped \<V> e"

  then obtain \<tau> where \<tau>: "\<forall>s \<in> to_set e. sub_welltyped \<V> s \<tau>"
    unfolding is_welltyped_def
    by blast

  have "sub_welltyped \<V>' s \<tau>" if s: "s \<in> to_set e" for s
  proof (rule sub.replace_\<V>_welltyped_if)

    show "\<forall>x \<in> base.dependency_closure \<V> (sub_vars s). \<V> x = \<V>' x"
      using \<V>_\<V>' s base.dependency_closure_mono[of "sub_vars s" "vars e" \<V>]
      unfolding vars_def
      by blast
  next

    show "sub_welltyped \<V> s \<tau>"
      using \<tau> s
      by blast
  qed

  then show "is_welltyped \<V>' e"
    unfolding is_welltyped_def
    by blast
qed

end

locale_ext homogeneous_is_welltyped_vars_lifting =
  homogeneous_typed_substitution_lifting +
  sub: welltyped_vars
  via sub: based_typed_substitution
begin

sublocale_ext is_welltyped_vars
  via typed_substitution
proof unfold_locales
  fix \<V> e
  assume "is_welltyped \<V> e"

  then show "base.welltyped_env_on (vars e) \<V>"
    using sub.is_welltyped_imp_welltyped_env_on
    unfolding is_welltyped_def vars_def
    by fastforce
qed

end

locale_ext homogeneous_typed_renaming_lifting =
  homogeneous_typed_substitution_lifting +
  sub: base_typed_renaming
  via sub: based_typed_substitution
begin

sublocale_ext typed_renaming
  via typed_substitution
proof unfold_locales
  fix \<V> \<V>' e \<rho>
  assume
    \<rho>: "base.is_renaming \<rho>" and
    \<V>: "base.welltyped_env_on (vars e) \<V>" and
    rename: "\<forall>x \<in> base.dependency_closure \<V> (vars e). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"

  obtain \<rho>' where \<rho>': "\<rho> \<odot> \<rho>' = id_subst"
    using \<rho>
    unfolding base.is_renaming_def
    by blast

  have type_of: "sub.type_of \<V>' (s \<cdot>\<^sub>s \<rho>) = sub.type_of \<V> s \<cdot>\<tau>? \<rho>" if "s \<in> to_set e" for s
    using \<V> rename that
    unfolding vars_def
    by (intro sub.welltyped_renaming[OF \<rho>]) auto

  have forward: "sub_welltyped \<V>' (s \<cdot>\<^sub>s \<rho>) (\<tau> \<cdot>\<tau> \<rho>)"
    if "s \<in> to_set e" and "sub_welltyped \<V> s \<tau>" for s \<tau>
    using type_of[OF that(1)] that(2)
    by (simp flip: sub.type_of_Some_iff)

  have backward: "sub_welltyped \<V> s (\<tau> \<cdot>\<tau> \<rho>')"
    if "s \<in> to_set e" and "sub_welltyped \<V>' (s \<cdot>\<^sub>s \<rho>) \<tau>" for s \<tau>
    using type_of[OF that(1)] that(2)
    by (auto simp: \<rho>' simp flip: sub.type_of_Some_iff base.type.subst_comp_subst)

  show "is_welltyped \<V>' (e \<cdot> \<rho>) \<longleftrightarrow> is_welltyped \<V> e"
    using forward backward
    unfolding is_welltyped_def
    by simp blast
qed

end

locale homogeneous_typed_substitution_homomorphism_lifting =
  substitution_action_homomorphism_lifting +
  homogeneous_typed_substitution_lifting +
  sub: based_typed_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and vars = sub_vars and
    subst' = sub_subst' and is_ground' = sub_is_ground' and vars' = sub_vars' and
    embed = sub_embed and welltyped = sub_welltyped and welltyped' = sub_welltyped' +
  target: homogeneous_typed_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and apply_subst = apply_subst' and
    type_vars = type_vars' and sub_subst = sub_subst' and sub_is_ground = sub_is_ground' and
    sub_vars = sub_vars' and to_set = to_set' and subst = subst' and base_subst = base_subst' and
    base_is_ground = base_is_ground' and base_vars = base_vars' and
    is_viewable = is_viewable' and to_view = to_view' and from_view = from_view' and
    subst_to_view = subst_to_view' and subst_from_view = subst_from_view' and
    base_welltyped = base_welltyped' and sub_welltyped = sub_welltyped'
  for sub_welltyped'
begin

sublocale typed_substitution_homomorphism where
  subst = subst and is_ground = is_ground and vars = vars and subst' = subst' and
  is_ground' = target.is_ground and vars' = target.vars and is_welltyped = is_welltyped and
  is_welltyped' = target.is_welltyped
  by
    unfold_locales
    (auto simp: is_welltyped_def target.is_welltyped_def to_set'_embed sub.same_type_embed_iff)

end

end
