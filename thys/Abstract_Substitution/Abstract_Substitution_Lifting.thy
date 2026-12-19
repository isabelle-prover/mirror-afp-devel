theory Abstract_Substitution_Lifting
  imports
    Monoid_Action.Element_Lifting
    Monoid_Action.View_Lifting
    Monoid_Action.Natural_Magma_Functor
    Abstract_Substitution
begin

locale_ext abstract_substitution_lifting =
  sub: abstract_substitution where
    subst = sub_subst and is_ground = sub_is_ground +
  natural_functor where map = subst and to_set = to_set +
  nonempty_to_set where to_set = to_set
  for
    sub_subst :: "'sub \<Rightarrow> 'subst \<Rightarrow> 'sub" (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_is_ground :: "'sub \<Rightarrow> bool" and
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    to_set :: "'expr \<Rightarrow> 'sub set"
  via sub.comp_subst: right_monoid_action \<mapsto> elements: right_monoid_action
begin

lemma subst_in_to_set_subst [intro]:
  assumes "sub \<in> to_set e"
  shows "sub \<cdot>\<^sub>s \<sigma> \<in> to_set (e \<cdot> \<sigma>)"
   using assms
   by simp

sublocale is_ground_lifting .

sublocale abstract_substitution where subst = "(\<cdot>)" and is_ground = is_ground
proof unfold_locales
  fix e
  assume "is_ground e"

  then show "\<forall>\<sigma>. e \<cdot> \<sigma> = e"
    unfolding is_ground_def
    by simp
qed

lemma exists_nonground_iff_sub_exists_nonground: "exists_nonground \<longleftrightarrow> sub.exists_nonground"
  using exists_nonempty to_set_map is_ground_def
  by (metis exists_functor)

lemma lift_exists_nonground:
  assumes "P sub.exists_nonground"
  shows "P exists_nonground"
  using assms
  unfolding exists_nonground_iff_sub_exists_nonground .

lemma ground_subst_iff_sub_ground_subst [simp]: "is_ground_subst \<gamma> \<longleftrightarrow> sub.is_ground_subst \<gamma>"
proof (unfold is_ground_subst_def sub.is_ground_subst_def, intro iffI allI)
  fix sub
  assume all_ground: "\<forall>e. is_ground (e \<cdot> \<gamma>)"

  show "sub_is_ground (sub \<cdot>\<^sub>s \<gamma>)"
  proof (rule ccontr)
    assume sub_not_ground: "\<not>sub_is_ground (sub \<cdot>\<^sub>s \<gamma>)"

    then obtain e where "sub \<in> to_set e"
      using exists_functor
      by blast

    then have "\<not>is_ground (e \<cdot> \<gamma>)"
      using sub_not_ground to_set_map is_ground_def
      by blast

    then show False
      using all_ground
      by blast
  qed
next
  fix expr
  assume "\<forall>sub. sub_is_ground (sub \<cdot>\<^sub>s \<gamma>)"

  then show "is_ground (expr \<cdot> \<gamma>)"
    using to_set_map is_ground_def
    by auto
qed

lemma to_set_is_ground [intro]:
  assumes "sub \<in> to_set e" "is_ground e"
  shows "sub_is_ground sub"
  using assms is_ground_def
  by blast

lemma to_set_is_ground_subst:
  assumes "sub \<in> to_set e" "is_ground (e \<cdot> \<gamma>)"
  shows "sub_is_ground (sub \<cdot>\<^sub>s \<gamma>)"
  using assms subst_in_to_set_subst
  by blast

lemma subst_empty:
  assumes "to_set e' = {}"
  shows "e \<cdot> \<sigma> = e' \<longleftrightarrow> e = e'"
  using assms to_set_map subst_in_to_set_subst
  by force

lemma empty_is_ground:
  assumes "to_set e = {}"
  shows "is_ground e"
  using assms is_ground_def
  by simp

lemma to_set_subset_is_ground:
  assumes "to_set e' \<subseteq> to_set e" "is_ground e"
  shows "is_ground e'"
  using assms is_ground_def
  by auto

end

locale exists_ground_subst_lifting =
  abstract_substitution_lifting +
  sub: exists_ground_subst where subst = sub_subst and is_ground = sub_is_ground
begin

sublocale exists_ground_subst where is_ground = is_ground
proof unfold_locales

  show "\<exists>\<gamma>. is_ground_subst \<gamma>"
    by (simp add: sub.exists_ground_subst)
qed

end

locale all_ground_lifting =
  abstract_substitution_lifting +
  sub: all_ground where subst = sub_subst and is_ground = sub_is_ground
begin

sublocale all_ground where is_ground = is_ground
  using sub.all_ground
  by unfold_locales (simp add: is_ground_def)

end

locale abstract_substitution_monoid_view_lifting =
  abstract_substitution_monoid +
  view_lifting where
    id = id_subst and id' = id_subst and
    comp = comp_subst and comp' = comp_subst and comp_to_from = comp_subst and
    comp_from_to = comp_subst and comp_a_to = comp_subst and comp_to_b = comp_subst and
    comp_b_from = comp_subst and comp_from_a = comp_subst and to_arrow = id_subst and
    from_arrow = id_subst and
    map = subst and map' = subst' and map_to = subst_to and map_from = subst_from and
    "apply" = sub_subst and apply' = sub_subst' and apply_to = sub_subst_to and
    apply_from = sub_subst_from
  for
    subst subst' subst_to subst_from
    sub_subst sub_subst' sub_subst_to sub_subst_from

text \<open>The assumptions of the grounding lifting on the expressions themselves: they are a functor
  over their elements with a conversion to the ground expressions. Of the elements, only their
  conversion is assumed. This is what is left to show for a functor whose elements are already
  known to have a grounding, e.g.\ when liftings are stacked.\<close>

locale grounding_functor =
  natural_functor where
    map = subst and to_set = to_set and comp = comp_subst and id = id_subst and
    "apply" = sub_subst +
  nonempty_to_set where to_set = to_set +
  is_ground_lifting where to_set = to_set and sub_is_ground = sub_is_ground +
  ground: abstract_substitution_monoid_view_lifting where
    subst = subst and sub_subst = sub_subst and to_set = to_set and
    sub_to = sub_to_ground and sub_from = sub_from_ground and
    sub_is_viewable = sub_is_ground and is_viewable = is_ground and
    sub_subst' = sub_ground_subst and subst' = ground_subst and
    subst_to = subst_to_ground and subst_from = subst_from_ground and
    sub_subst_to = sub_subst_to_ground and sub_subst_from = sub_subst_from_ground and
    to_set' = ground_to_set
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    to_set :: "'expr \<Rightarrow> 'sub set" and
    sub_subst :: "'sub \<Rightarrow> 'subst \<Rightarrow> 'sub" (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_is_ground :: "'sub \<Rightarrow> bool" and
    sub_to_ground :: "'sub \<Rightarrow> 'sub\<^sub>G" and
    sub_from_ground :: "'sub\<^sub>G \<Rightarrow> 'sub" and
    sub_subst_to_ground sub_subst_from_ground and
    subst_to_ground :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr\<^sub>G" and
    subst_from_ground :: "'expr\<^sub>G \<Rightarrow> 'subst \<Rightarrow> 'expr" and
    ground_to_set :: "'expr\<^sub>G \<Rightarrow> 'sub\<^sub>G set" and
    sub_ground_subst ground_subst
begin

abbreviation to_ground where
  "to_ground \<equiv> ground.to"

lemmas to_ground_def = ground.to_def

abbreviation from_ground where
  "from_ground \<equiv> ground.from"

lemmas from_ground_def = ground.from_def

end

locale grounding_lifting =
  abstract_substitution_lifting where
    id_subst = "id_subst :: 'subst" and to_set = to_set and sub_is_ground = sub_is_ground +
  sub: generic_grounding where
    subst = sub_subst and is_ground = sub_is_ground and
    to_ground = sub_to_ground and from_ground = sub_from_ground and
    subst_to_ground = sub_subst_to_ground and subst_from_ground = sub_subst_from_ground and
    ground_subst = sub_ground_subst +
  grounding_functor where
    to_set = to_set and sub_is_ground = sub_is_ground and
    sub_to_ground = sub_to_ground and sub_from_ground = sub_from_ground and
    sub_subst_to_ground = sub_subst_to_ground and
    sub_subst_from_ground = sub_subst_from_ground and
    subst_to_ground = subst_to_ground and
    sub_ground_subst = sub_ground_subst
  for
    sub_is_ground :: "'sub \<Rightarrow> bool" and
    to_set :: "'expr \<Rightarrow> 'sub set" and
    sub_to_ground :: "'sub \<Rightarrow> 'sub\<^sub>G" and
    sub_from_ground :: "'sub\<^sub>G \<Rightarrow> 'sub" and
    sub_subst_to_ground sub_subst_from_ground and
    subst_to_ground :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr\<^sub>G" and
    sub_ground_subst
begin

sublocale_ext generic_grounding
  via ground: arrow_view
  by unfold_locales

end

locale based_abstract_substitution_lifting =
  abstract_substitution_lifting +
  sub: based_abstract_substitution where is_ground = sub_is_ground and subst = sub_subst
begin

sublocale based_abstract_substitution where is_ground = is_ground
  using exists_nonground_iff_sub_exists_nonground sub.base_exists_nonground_iff_exists_nonground
  by unfold_locales auto

end

locale natural_magma_abstract_substitution_lifting =
  abstract_substitution_lifting +
  natural_magma
begin

lemma is_ground_plus [simp]: "is_ground (plus e e') \<longleftrightarrow> is_ground e \<and> is_ground e'"
  unfolding is_ground_def
  by auto

lemma is_ground_add [simp]: "is_ground (add sub e) \<longleftrightarrow> sub_is_ground sub \<and> is_ground e"
  unfolding is_ground_def
  by auto

end

locale natural_magma_with_empty_abstract_substitution_lifting =
  natural_magma_abstract_substitution_lifting +
  natural_magma_with_empty
begin

lemmas empty_magma_is_ground [simp] = empty_is_ground[OF to_set_empty]

lemma magma_subst_empty [simp]:
  "empty \<cdot> \<sigma> = empty"
  "e \<cdot> \<sigma> = empty \<longleftrightarrow> e = empty"
  using subst_empty
  by auto

end

locale natural_magma_grounding_lifting =
  grounding_lifting +
  natural_magma_abstract_substitution_lifting where
    subst = subst and sub_subst = sub_subst  +
  ground: natural_magma where
    to_set = ground_to_set and plus = plus_ground and wrap = wrap_ground and add = add_ground
  for plus_ground wrap_ground add_ground +
  assumes
    to_ground_plus [simp]:
      "\<And>e e'. to_ground (plus e e') = plus_ground (to_ground e) (to_ground e')" and
    wrap_from_ground:
      "\<And>sub. from_ground (wrap_ground sub) = wrap (sub_from_ground sub)" and
    wrap_to_ground:
      "\<And>sub. to_ground (wrap sub) = wrap_ground (sub_to_ground sub)"
begin

sublocale_ext plus: grounding_operation where operation = plus and ground_operation = plus_ground
  via generic_grounding, ground: view \<mapsto> left: view
  by unfold_locales simp_all

lemmas from_ground_plus = plus.from_ground_operation

lemma from_ground_add [simp]:
  "from_ground (add_ground sub e) = add (sub_from_ground sub) (from_ground e)"
  unfolding ground.add_def add_def from_ground_plus
  using wrap_from_ground
  by presburger

lemma to_ground_add [simp]:
  "to_ground (add sub e) = add_ground (sub_to_ground sub) (to_ground e)"
  unfolding ground.add_def add_def
  using from_ground_add wrap_to_ground to_ground_plus
  by presburger

lemma ground_add:
  assumes "from_ground e = add sub e'"
  shows "e = add_ground (sub_to_ground sub) (to_ground e')"
  using assms
  by (metis ground.to_from to_ground_add)

end

locale natural_magma_with_empty_grounding_lifting =
  natural_magma_grounding_lifting +
  natural_magma_with_empty_abstract_substitution_lifting where
    subst = subst and sub_subst = sub_subst +
  ground: natural_magma_with_empty where
  to_set = ground_to_set and plus = plus_ground and wrap = wrap_ground and add = add_ground and
  empty = empty_ground
  for empty_ground +
  assumes to_ground_empty [simp]: "to_ground empty = empty_ground"
begin

lemma from_ground_empty [simp]: "from_ground empty_ground = empty"
  using empty_magma_is_ground to_ground_empty ground.from_to
  by blast

lemma to_ground_empty' [simp]: "to_ground e = empty_ground \<longleftrightarrow> e = empty"
  using
    ground.to_eq ground.to_set_empty to_ground_empty empty_is_ground
    ground.from_to ground.to_set'_map_to to_ground_def
  unfolding to_ground_def
  by (metis image_is_empty)

lemma from_ground_empty' [simp]: "from_ground e = empty \<longleftrightarrow> e = empty_ground"
  using from_ground_empty ground.from_def ground.from_eq
  by fast

end

locale abstract_substitution_homomorphism_lifting =
  abstract_substitution_lifting +
  sub: abstract_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and subst' = sub_subst' and
    is_ground' = sub_is_ground' and embed = sub_embed +
  target: abstract_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and sub_subst = sub_subst' and
    sub_is_ground = sub_is_ground' and subst = subst' and to_set = to_set' +
  natural_functor_homomorphism where
    comp = comp_subst and id = id_subst and "apply" = sub_subst and map = subst and
    to_set = to_set and comp' = comp_subst' and id' = id_subst' and apply' = sub_subst' and
    map' = subst' and to_set' = to_set' and sub_embed = sub_embed
  for sub_subst' sub_is_ground' sub_embed subst' to_set'
begin

sublocale natural_functor_action_homomorphism where
  comp = comp_subst and id = id_subst and "apply" = sub_subst and map = subst and
  to_set = to_set and comp' = comp_subst' and id' = id_subst' and apply' = sub_subst' and
  map' = subst' and to_set' = to_set' and monoid_embed = subst_embed
  by unfold_locales

sublocale abstract_substitution_homomorphism where
  subst = subst and is_ground = is_ground and subst' = subst' and is_ground' = target.is_ground
  by
    unfold_locales
    (auto simp: is_ground_def target.is_ground_def to_set'_embed sub.is_ground_embed)

end


subsection \<open>Composition of abstract substitution liftings\<close>

locale grounding_lifting_composition =
  sub: grounding_lifting where
    sub_subst = sub_sub_subst and sub_is_ground = sub_sub_is_ground and
    subst = sub_subst and to_set = sub_to_set and
    sub_to_ground = sub_sub_to_ground and sub_from_ground = sub_sub_from_ground and
    sub_subst_to_ground = sub_sub_subst_to_ground and
    sub_subst_from_ground = sub_sub_subst_from_ground and
    sub_ground_subst = sub_sub_ground_subst and
    subst_to_ground = sub_subst_to_ground and subst_from_ground = sub_subst_from_ground and
    ground_to_set = sub_ground_to_set and ground_subst = sub_ground_subst +
  grounding_lifting where
    sub_subst = sub_subst and sub_is_ground = sub.is_ground and
    sub_to_ground = sub.to_ground and sub_from_ground = sub.from_ground and
    sub_subst_to_ground = sub_subst_to_ground and sub_subst_from_ground = sub_subst_from_ground and
    sub_ground_subst = sub_ground_subst
  for
    sub_sub_subst sub_sub_is_ground and
    sub_subst (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_to_set sub_sub_to_ground sub_sub_from_ground
    sub_sub_subst_to_ground sub_sub_subst_from_ground sub_sub_ground_subst
    sub_subst_to_ground sub_subst_from_ground sub_ground_to_set sub_ground_subst
begin

sublocale_ext natural_functor_composition where "apply" = sub_sub_subst
  via natural_functor
  by unfold_locales

sublocale nonempty_to_set_composition sub_to_set to_set
  by unfold_locales

sublocale_ext conditional_natural_functor_conversion_composition
  via
    ground: conditional_natural_functor_conversion \<mapsto> conditional_natural_functor_conversion,
    sub.ground: conditional_natural_functor_conversion \<mapsto> sub: conditional_natural_functor_conversion
  by unfold_locales

sublocale composition: is_ground_lifting where
  to_set = composed_to_set and sub_is_ground = sub_sub_is_ground
  by unfold_locales

lemma composed_is_ground_eq: "composition.is_ground = is_ground"
  unfolding composition.is_ground_def is_ground_def
  by (simp add: sub.is_ground_def)

sublocale_ext composition.ground: conditional_natural_functor_conversion where
  is_convertible = composition.is_ground
  via composition: conditional_natural_functor_conversion
  unfolding composed_is_ground_eq
  by unfold_locales

sublocale_ext composition: grounding_lifting where
  sub_to_ground = sub_sub_to_ground and sub_from_ground = sub_sub_from_ground
  via composition: conditional_natural_functor_conversion
  by unfold_locales

end

end
