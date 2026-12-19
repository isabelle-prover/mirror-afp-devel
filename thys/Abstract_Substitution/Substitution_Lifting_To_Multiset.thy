theory Substitution_Lifting_To_Multiset
  imports
    Monoid_Action.Natural_Functor_To_Multiset
    Substitution_Lifting
    Endomap_Abstract_Substitution_Lifting
begin


section \<open>Liftings with multisets of elements\<close>


subsection \<open>Encoded liftings\<close>

text \<open>The multisets of the elements of an endomap functor and of its ground functor are those of
  their natural functors. Their laws are stated once, in @{locale natural_functor_to_multiset}:
  restating them in the endomap form under the same names would clash with the lifted laws below
  in every interpretation.\<close>

locale endomap_grounding_lifting_to_multiset =
  endomap_grounding_lifting +
  endomap: natural_functor_to_multiset where
    comp = "(\<circ>>)" and id = Fun.id and "apply" = fun_apply and map = "fun_map map" and
    to_set = to_set +
  ground.endomap: natural_functor_to_multiset where
    comp = "(\<circ>>)" and id = Fun.id and "apply" = fun_apply and map = "fun_map ground_map" and
    to_set = ground_to_set and to_mset = ground_to_mset
  for ground_to_mset +
  assumes
    ground_to_mset_map_to_ground:
      "\<And>f e. ground_to_mset (map_to_ground f e) = image_mset f (to_mset e)" and
    to_mset_map_from_ground:
      "\<And>f e. to_mset (map_from_ground f e) = image_mset f (ground_to_mset e)"
begin

sublocale_ext natural_functor_to_multiset
  via encoded: natural_functor
  by unfold_locales (unfold subst_def, simp_all add: endomap.to_mset_to_set endomap.to_mset_map)

sublocale_ext ground: conditional_natural_functor_conversion_to_multiset where
  to_mset' = ground_to_mset
  via ground.encoded: conditional_natural_functor_conversion
  by
    unfold_locales
    (unfold ground.subst'_def ground.subst_to_def ground.subst_from_def,
      simp_all add:
        ground.endomap.to_mset_to_set ground.endomap.to_mset_map ground_to_mset_map_to_ground
        to_mset_map_from_ground)

end


subsection \<open>Composed liftings\<close>

locale_ext grounding_lifting_composition_to_multiset =
  grounding_lifting_composition +
  sub: conditional_natural_functor_conversion_to_multiset where
    "apply" = sub_sub_subst and map = sub_subst and to_set = sub_to_set and
    to_mset = sub_to_mset and apply' = sub_sub_ground_subst and map' = sub_ground_subst and
    to_set' = sub_ground_to_set and to_mset' = sub_ground_to_mset and
    map_to = sub_subst_to_ground and map_from = sub_subst_from_ground and
    apply_to = sub_sub_subst_to_ground and apply_from = sub_sub_subst_from_ground and
    element_is_convertible = sub_sub_is_ground and is_convertible = sub.is_ground +
  conditional_natural_functor_conversion_to_multiset where to_mset' = ground_to_mset
  for sub_to_mset sub_ground_to_mset ground_to_mset
  via ground: conditional_natural_functor_conversion
begin

sublocale_ext conditional_natural_functor_conversion_to_multiset_composition where
  sub_to_mset' = sub_ground_to_mset and to_mset' = ground_to_mset
  via conditional_natural_functor_conversion_composition
  by unfold_locales

sublocale composition: is_ground_lifting composed_to_set sub_sub_is_ground
  by unfold_locales

sublocale_ext composition.ground: conditional_natural_functor_conversion_to_multiset where
  is_convertible = composition.is_ground
  via composition: conditional_natural_functor_conversion_to_multiset
  unfolding composed_is_ground_eq
  by unfold_locales

end


subsection \<open>Multisets\<close>

locale grounding_lifting_to_multiset =
  endomap_grounding_lifting where
    map = image_mset and ground_map = image_mset and
    map_to_ground = image_mset and map_from_ground = image_mset and
    to_set = set_mset and ground_to_set = set_mset
begin

text \<open>Multisets are their own multisets of elements.\<close>

sublocale_ext endomap_grounding_lifting_to_multiset where
  to_mset = "\<lambda>x. x" and ground_to_mset = "\<lambda>x. x"
  via endomap_grounding_lifting
  by unfold_locales simp_all

sublocale_ext natural_magma_with_empty_grounding_lifting where
  plus = "(+)" and wrap = "\<lambda>l. {#l#}" and add = add_mset and plus_ground = "(+)" and
  wrap_ground = "\<lambda>l. {#l#}" and add_ground = add_mset and empty = "{#}" and empty_ground = "{#}"
  via grounding_lifting
  by unfold_locales (simp_all add: to_ground_eq from_ground_eq)

lemma submset_is_ground:
  assumes "C' \<subseteq># C" "is_ground C"
  shows "is_ground C'"
  using assms mset_subset_eqD
  unfolding is_ground_def
  by fast

lemma subst_remove1_mset [simp]:
  assumes "l \<in># C"
  shows "(C - {#l#}) \<cdot> \<sigma> = C \<cdot> \<sigma> - {#l \<cdot>\<^sub>s \<sigma>#}"
proof -

  obtain C' where "C = add_mset l C'"
    using assms multi_member_split
    by metis

  then show ?thesis
    unfolding subst_def
    by simp
qed

lemma from_ground_view_remove1_mset [simp]:
  "from_ground (C\<^sub>G - {#l\<^sub>G#}) = from_ground C\<^sub>G - {#sub_from_ground l\<^sub>G#}"
  unfolding from_ground_eq
  by (simp add: image_mset_remove1_mset sub.inj_from)

lemma sub_from_ground_in_mset:
  assumes "is_ground C" "l\<^sub>G \<in># to_ground C"
  shows "sub_from_ground l\<^sub>G \<in># C"
  using assms ground.sub_in_to_set'
  by auto

text \<open>An element of a grounding is the instance of an element of the multiset.\<close>

lemma obtain_from_to_ground_add_mset:
  assumes "is_ground (C \<cdot> \<gamma>)" "to_ground (C \<cdot> \<gamma>) = add_mset l\<^sub>G C\<^sub>G"
  obtains l C' where
    "C = add_mset l C'" "l \<cdot>\<^sub>s \<gamma> = sub_from_ground l\<^sub>G" "to_ground (C' \<cdot> \<gamma>) = C\<^sub>G"
proof -

  obtain l where l: "l \<in># C" and l_\<gamma>: "l \<cdot>\<^sub>s \<gamma> = sub_from_ground l\<^sub>G"
    using sub_from_ground_in_mset[OF assms(1), of l\<^sub>G] assms(2)
    unfolding subst_def
    by auto

  then obtain C' where C: "C = add_mset l C'"
    using multi_member_split
    by metis

  show thesis
    using that[OF C l_\<gamma>] assms(2) l_\<gamma>
    unfolding C subst_def
    by simp
qed

end

locale substitution_action_lifting_to_multiset =
  endomap_abstract_substitution_lifting where map = image_mset and to_set = set_mset +
  substitution_action_lifting where subst = subst and to_set = set_mset
begin

lemma submset_vars_subset:
  assumes "C' \<subseteq># C"
  shows "vars C' \<subseteq> vars C"
  using assms to_set_subset_vars_subset set_mset_mono
  by blast

sublocale natural_magma_functor_substitution_action_lifting where
  subst = subst and to_set = set_mset and
  plus = "(+)" and wrap = "\<lambda>l. {#l#}" and add = add_mset
  by unfold_locales (simp_all add: subst_def)

sublocale_ext natural_magma_with_empty_substitution_action_lifting where empty = "{#}"
  via natural_magma_substitution_action_lifting
  by unfold_locales

end


subsection \<open>Sizes of lifted expressions\<close>

locale_ext generalization_size_lifting =
  based_substitution_lifting +
  natural_functor_to_multiset +
  sub: generalization_size where expr_size = sub_expr_size
  for sub_expr_size
  via natural_functor, sub: based_substitution_action \<mapsto> based_substitution_action
begin

definition expr_size where
  "expr_size e = \<Sum>\<^sub># (image_mset sub_expr_size (to_mset e))"

lemma expr_size_subst_sum:
  "expr_size (e \<cdot> \<sigma>) = \<Sum>\<^sub># (image_mset (\<lambda>sub. sub_expr_size (sub \<cdot>\<^sub>s \<sigma>)) (to_mset e))"
  unfolding expr_size_def to_mset_map multiset.map_comp comp_def ..

sublocale generalization_size where vars = vars and is_ground = is_ground and expr_size = expr_size
proof unfold_locales
  fix e \<sigma>

  show "expr_size e \<le> expr_size (e \<cdot> \<sigma>)"
    unfolding expr_size_subst_sum
    by (simp add: expr_size_def sub.expr_size_subst sum_mset_mono)
next
  fix e \<sigma> x
  assume expr_size: "expr_size (e \<cdot> \<sigma>) = expr_size e" and x: "x \<in> vars e"

  then obtain sub where sub: "sub \<in># to_mset e" and x_sub: "x \<in> sub_vars sub"
    unfolding vars_def to_mset_to_set[symmetric]
    by blast

  obtain M where M: "to_mset e = add_mset sub M"
    using multi_member_split[OF sub]
    by blast

  have "sub_expr_size (sub \<cdot>\<^sub>s \<sigma>) = sub_expr_size sub"
  proof (rule ccontr)
    assume "sub_expr_size (sub \<cdot>\<^sub>s \<sigma>) \<noteq> sub_expr_size sub"

    then have "sub_expr_size sub < sub_expr_size (sub \<cdot>\<^sub>s \<sigma>)"
      using sub.expr_size_subst[of sub \<sigma>]
      by simp

    moreover have
      "\<Sum>\<^sub># (image_mset sub_expr_size M) \<le> \<Sum>\<^sub># (image_mset (\<lambda>sub. sub_expr_size (sub \<cdot>\<^sub>s \<sigma>)) M)"
      by (rule sum_mset_mono) (rule sub.expr_size_subst)

    ultimately have "expr_size e < expr_size (e \<cdot> \<sigma>)"
      unfolding expr_size_subst_sum
      unfolding expr_size_def M
      by simp

    then show False
      using expr_size
      by simp
  qed

  then show "sub.base.is_Var (x \<cdot>v \<sigma>)"
    using sub.is_Var_if_expr_size_subst x_sub
    by blast
next
  fix e

  have "card (vars e) \<le> \<Sum>\<^sub># (image_mset (\<lambda>sub. card (sub_vars sub)) (to_mset e))"
    unfolding vars_def to_mset_to_set[symmetric]
    by (rule card_Union_le_sum_mset)

  also have "\<dots> \<le> expr_size e"
    unfolding expr_size_def
    by (rule sum_mset_mono) (rule sub.card_vars_le_expr_size)

  finally show "card (vars e) \<le> expr_size e" .
qed

end

end
