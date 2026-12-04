theory Grounded_Multiset_Extension
  imports
    Grounded_Order
    Multiset_Extension
    Monoid_Action.Natural_Functor_To_Multiset
    Transitive_Closure_Extra
    Abstract_Substitution.Substitution_Lifting
    Maximal_Element
begin


section \<open>Grounded Multiset Extensions\<close>

locale substitution_multiset_extension =
  sub: strict_order where less = "(\<prec>) :: 'sub \<Rightarrow> 'sub \<Rightarrow> bool" +
  abstract_substitution_lifting where to_set = "to_set :: 'expr \<Rightarrow> 'sub set" +
  multiset_extension where to_mset = to_mset +
  natural_functor_to_multiset where
    comp = comp_subst and id = id_subst and "apply" = sub_subst and
    map = subst and to_mset = to_mset +
  injection where f = to_mset
  for
    to_mset :: "'expr \<Rightarrow> 'sub multiset"
begin

named_notation less_eq: sub.less_eq

lemma less_eq_if_all_less_eq:
  assumes "\<forall>sub \<in># to_mset e. sub \<cdot>\<^sub>s \<sigma>' \<preceq> sub \<cdot>\<^sub>s \<sigma>"
  shows "e \<cdot> \<sigma>' \<preceq>\<^sub>m e \<cdot> \<sigma>"
  using multp_image_less_eq_if_all_less_eq[OF sub.asymp sub.transp assms] inj
  unfolding multiset_extension_def inj_def
  by (auto simp: to_mset_map)

lemma less_if_all_less_eq_ex_less:
  assumes
    "\<forall>sub \<in># to_mset e. sub \<cdot>\<^sub>s \<sigma>' \<preceq> sub \<cdot>\<^sub>s \<sigma>"
    "\<exists>sub \<in># to_mset e. sub \<cdot>\<^sub>s \<sigma>' \<prec> sub \<cdot>\<^sub>s \<sigma>"
  shows
    "e \<cdot> \<sigma>' \<prec>\<^sub>m e \<cdot> \<sigma>"
  using multp_image_less_if_all_less_eq_ex_less[OF sub.asymp sub.transp assms]
  unfolding multiset_extension_def to_mset_map .

text \<open>The maximal elements of an expression.\<close>

sublocale maximal_element where less = "(\<prec>)"
  by unfold_locales

end

locale grounded_multiset_extension =
  grounding_lifting where
    id_subst = "id_subst :: 'subst" and to_set = "to_set :: 'expr \<Rightarrow> 'sub set" and
    ground_to_set = ground_to_set and sub_subst = sub_subst +
  substitution_multiset_extension where to_mset = to_mset +
    ground: conditional_natural_functor_conversion_to_multiset where
    comp = comp_subst and id = id_subst and "apply" = sub_subst and
    map = subst and to_set = to_set and to_mset = to_mset and
    comp' = comp_subst and id' = id_subst and apply' = sub_ground_subst and
    map' = ground_subst and to_set' = ground_to_set and to_mset' = ground_to_mset and
    map_to = subst_to_ground and map_from = subst_from_ground and
    apply_to = sub_subst_to_ground and apply_from = sub_subst_from_ground and
    comp_to_from = comp_subst and comp_from_to = comp_subst and
    comp_a_to = comp_subst and comp_to_b = comp_subst and
    comp_b_from = comp_subst and comp_from_a = comp_subst and
    element_is_convertible = sub_is_ground and is_convertible = is_ground +
  sub: grounded_order where
    less = "(\<prec>)" and subst = sub_subst and is_ground = sub_is_ground and
    to_ground = sub_to_ground and from_ground = sub_from_ground and
    subst_to_ground = sub_subst_to_ground and subst_from_ground = sub_subst_from_ground and
    ground_subst = sub_ground_subst
  for
    to_mset :: "'expr \<Rightarrow> 'sub multiset" and
    ground_to_set :: "'expr\<^sub>G \<Rightarrow> 'sub\<^sub>G set" and
    ground_to_mset :: "'expr\<^sub>G \<Rightarrow> 'sub\<^sub>G multiset"
begin

lemmas to_mset_from_ground =
  ground.to_mset_map_from[of _ id_subst, folded from_ground_def, unfolded sub.from_arrow_eq]

lemmas ground_to_mset_to_ground =
  ground.to_mset'_map_to[of _ id_subst, folded to_ground_def, unfolded sub.to_arrow_eq]

sublocale ground: multiset_extension where
  less = "(\<prec>\<^sub>G)" and to_mset = ground_to_mset
  by unfold_locales

named_notation less_m_G: ground.multiset_extension

sublocale_ext grounded_order where less = "(\<prec>\<^sub>m)" and less\<^sub>G = ground.multiset_extension
  via generic_grounding
proof unfold_locales
  fix e\<^sub>G e\<^sub>G'

  show "e\<^sub>G \<prec>\<^sub>m\<^sub>G e\<^sub>G' \<longleftrightarrow> from_ground e\<^sub>G \<prec>\<^sub>m from_ground e\<^sub>G'"
    unfolding
      multiset_extension_def ground.multiset_extension_def to_mset_from_ground sub.less\<^sub>G_iff
    using multp_image_mset_image_mset_iff[OF sub.transp sub.inj_from]
    by blast
qed

text \<open>The ground expressions are the expressions whose elements are ground.\<close>

lemma range_from_ground_eq: "range from_ground = {e. set_mset (to_mset e) \<subseteq> range sub_from_ground}"
  using from_ground_def sub.range_from ground.range_from to_mset_to_set
  unfolding is_ground_def
  by auto

text \<open>The maximal elements of a ground expression are those of the expression.\<close>

abbreviation ground_is_maximal :: "'sub\<^sub>G \<Rightarrow> 'expr\<^sub>G \<Rightarrow> bool" where
  "ground_is_maximal s\<^sub>G e\<^sub>G \<equiv> sub.restriction.is_maximal_in_mset (ground_to_mset e\<^sub>G) s\<^sub>G"

abbreviation ground_is_strictly_maximal :: "'sub\<^sub>G \<Rightarrow> 'expr\<^sub>G \<Rightarrow> bool" where
  "ground_is_strictly_maximal s\<^sub>G e\<^sub>G \<equiv>
    sub.restriction.is_strictly_maximal_in_mset (ground_to_mset e\<^sub>G) s\<^sub>G"

lemma ground_is_maximal_iff_is_maximal [simp]:
  "ground_is_maximal s\<^sub>G e\<^sub>G \<longleftrightarrow> is_maximal (sub_from_ground s\<^sub>G) (from_ground e\<^sub>G)"
  unfolding
    sub.restriction.is_maximal_in_mset_iff sub.is_maximal_in_mset_iff
    to_mset_from_ground sub.less\<^sub>G_iff
  by (auto simp: inj_image_mem_iff[OF sub.inj_from])

lemma ground_is_strictly_maximal_iff_is_strictly_maximal [simp]:
  "ground_is_strictly_maximal s\<^sub>G e\<^sub>G \<longleftrightarrow>
    is_strictly_maximal (sub_from_ground s\<^sub>G) (from_ground e\<^sub>G)"
  unfolding
    sub.restriction.is_strictly_maximal_in_mset_iff sub.is_strictly_maximal_in_mset_iff
    to_mset_from_ground image_mset_remove1_mset[OF sub.inj_from] sub.less_eq\<^sub>G_iff
  by (auto simp: inj_image_mem_iff[OF sub.inj_from])

lemma to_ground_is_maximal [simp]:
  assumes "sub_is_ground s" "is_ground e"
  shows "ground_is_maximal (sub_to_ground s) (to_ground e) \<longleftrightarrow> is_maximal s e"
  using assms
  by simp

lemma to_ground_is_strictly_maximal [simp]:
  assumes "sub_is_ground s" "is_ground e"
  shows "ground_is_strictly_maximal (sub_to_ground s) (to_ground e) \<longleftrightarrow> is_strictly_maximal s e"
  using assms
  by simp

text \<open>A maximal element of a grounding is the instance of an element of the expression.\<close>

lemma obtain_maximal_in_grounding:
  assumes "is_ground (e \<cdot> \<gamma>)" "ground_is_maximal s\<^sub>G (to_ground (e \<cdot> \<gamma>))"
  obtains s where
    "s \<in># to_mset e" "s \<cdot>\<^sub>s \<gamma> = sub_from_ground s\<^sub>G" "is_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
proof -

  have s\<^sub>G: "is_maximal (sub_from_ground s\<^sub>G) (e \<cdot> \<gamma>)"
    using assms
    by simp

  obtain s where s: "s \<in># to_mset e" and s_\<gamma>: "s \<cdot>\<^sub>s \<gamma> = sub_from_ground s\<^sub>G"
    using is_maximal_in_to_mset[OF s\<^sub>G]
    unfolding to_mset_map
    by auto

  show thesis
    using that[OF s s_\<gamma>] s\<^sub>G
    unfolding s_\<gamma> .
qed

lemma obtain_strictly_maximal_in_grounding:
  assumes "is_ground (e \<cdot> \<gamma>)" "ground_is_strictly_maximal s\<^sub>G (to_ground (e \<cdot> \<gamma>))"
  obtains s where
    "s \<in># to_mset e" "s \<cdot>\<^sub>s \<gamma> = sub_from_ground s\<^sub>G"
    "is_strictly_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
proof -

  have s\<^sub>G: "is_strictly_maximal (sub_from_ground s\<^sub>G) (e \<cdot> \<gamma>)"
    using assms
    by simp

  obtain s where s: "s \<in># to_mset e" and s_\<gamma>: "s \<cdot>\<^sub>s \<gamma> = sub_from_ground s\<^sub>G"
    using is_strictly_maximal_in_to_mset[OF s\<^sub>G]
    unfolding to_mset_map
    by auto

  show thesis
    using that[OF s s_\<gamma>] s\<^sub>G
    unfolding s_\<gamma> .
qed

end


subsection \<open>Total on ground expressions\<close>

locale ground_total_multiset_extension =
  grounded_multiset_extension +
  sub: total_strict_order_restriction where lift = sub_from_ground and less\<^sub>r = "(\<prec>\<^sub>G)"
begin

sublocale_ext sub: ground_total_order
  via sub: grounded_order
  by unfold_locales

sublocale_ext ground_total_order
  via grounded_order
proof unfold_locales

  interpret restricted: restricted_total_multiset_extension where
    restriction = "range sub_from_ground"
    by unfold_locales

  show "totalp_on (range from_ground) (\<prec>\<^sub>m)"
    unfolding range_from_ground_eq
    by (rule restricted.totalp)
qed

text \<open>A ground expression has at most one maximal element.\<close>

lemma unique_maximal_in_ground:
  assumes
    e_is_ground: "is_ground e" and
    s_is_maximal: "is_maximal s e" and
    s'_is_maximal: "is_maximal s' e"
  shows "s = s'"
proof (rule ccontr)
  assume s_s': "s \<noteq> s'"

  have s_in_e: "s \<in># to_mset e" and s'_in_e: "s' \<in># to_mset e"
    using is_maximal_in_to_mset s_is_maximal s'_is_maximal
    by blast+

  then have "sub_is_ground s" "sub_is_ground s'"
    using e_is_ground
    unfolding is_ground_def to_mset_to_set[symmetric]
    by blast+

  moreover have "\<not> s \<prec> s'" "\<not> s' \<prec> s"
    using s_is_maximal s'_is_maximal s_in_e s'_in_e s_s'
    unfolding sub.is_maximal_in_mset_iff
    by auto

  ultimately show False
    using sub.not_less_eq s_s'
    unfolding reflclp_iff
    by blast
qed

lemma unique_strictly_maximal_in_ground:
  assumes
    "is_ground e"
    "is_strictly_maximal s e"
    "is_strictly_maximal s' e"
  shows
    "s = s'"
  using assms unique_maximal_in_ground
  by blast

end


subsection \<open>Well-founded on ground expressions\<close>

locale_ext ground_wellfounded_multiset_extension =
  grounded_multiset_extension +
  sub: ground_wellfounded_order
  via sub: grounded_order
begin

sublocale ground: wellfounded_multiset_extension where
  less = "(\<prec>\<^sub>G)" and to_mset = ground_to_mset
  by unfold_locales

sublocale_ext ground_wellfounded_order
  via grounded_order
proof unfold_locales

  interpret restricted: restricted_wellfounded_multiset_extension where
    restriction = "range sub_from_ground"
    by unfold_locales

  show "wfp_on (range from_ground) (\<prec>\<^sub>m)"
    unfolding range_from_ground_eq
    by (rule restricted.wfp)
qed

end


subsection \<open>Stable under grounding substitutions\<close>

locale_ext ground_stable_multiset_extension =
  grounded_multiset_extension +
  sub: ground_stable_order
  via sub: grounded_order
begin

sublocale_ext ground_stable_order
  via grounded_order
proof unfold_locales
  fix e\<^sub>1 e\<^sub>2 \<gamma>

  assume grounding: "is_ground (e\<^sub>1 \<cdot> \<gamma>)" "is_ground (e\<^sub>2 \<cdot> \<gamma>)" and less: "e\<^sub>1 \<prec>\<^sub>m e\<^sub>2"

  show "e\<^sub>1 \<cdot> \<gamma> \<prec>\<^sub>m e\<^sub>2 \<cdot> \<gamma>"
  proof (
      unfold multiset_extension_def to_mset_map,
      rule multp_map_strong[OF sub.transp _ less[unfolded multiset_extension_def]],
      rule monotone_onI)
    fix sub\<^sub>1 sub\<^sub>2

    assume "sub\<^sub>1 \<in># to_mset e\<^sub>1 + to_mset e\<^sub>2" "sub\<^sub>2 \<in># to_mset e\<^sub>1 + to_mset e\<^sub>2" "sub\<^sub>1 \<prec> sub\<^sub>2"

    then show "sub\<^sub>1 \<cdot>\<^sub>s \<gamma> \<prec> sub\<^sub>2 \<cdot>\<^sub>s \<gamma>"
      using grounding sub.ground_subst_stability is_ground_def
      by (metis Un_iff set_mset_union subst_in_to_set_subst to_mset_to_set)
  qed
qed

text \<open>The maximal elements of an expression are found among the maximal elements of its
  groundings.\<close>

lemma obtain_maximal:
  assumes
    not_empty: "to_mset e \<noteq> {#}" and
    grounding: "is_ground (e \<cdot> \<gamma>)"
  obtains s
  where "is_maximal s e" "is_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
proof-

  have grounding_not_empty: "to_mset (e \<cdot> \<gamma>) \<noteq> {#}"
    using not_empty
    by (simp add: to_mset_map)

  obtain s\<^sub>\<gamma> where s\<^sub>\<gamma>_is_maximal: "is_maximal s\<^sub>\<gamma> (e \<cdot> \<gamma>)"
    using sub.ex_maximal_in_mset[OF grounding_not_empty]
    by blast

  obtain s where s_in_e: "s \<in># to_mset e" and s\<^sub>\<gamma>: "s\<^sub>\<gamma> = s \<cdot>\<^sub>s \<gamma>"
    using is_maximal_in_to_mset[OF s\<^sub>\<gamma>_is_maximal]
    unfolding to_mset_map
    by auto

  show ?thesis
  proof (cases "is_maximal s e")
    case True

    with s\<^sub>\<gamma>_is_maximal that show ?thesis
      unfolding s\<^sub>\<gamma>
      by blast
  next
    case False

    then obtain s' where s'_in_e: "s' \<in># to_mset e" and s_less_s': "s \<prec> s'"
      using s_in_e
      unfolding sub.is_maximal_in_mset_iff
      by blast

    have "s \<cdot>\<^sub>s \<gamma> \<prec> s' \<cdot>\<^sub>s \<gamma>"
      using sub.ground_subst_stability[OF _ _ s_less_s'] grounding s_in_e s'_in_e
      unfolding to_mset_to_set
      by (meson to_set_is_ground_subst)

    then have False
      using s\<^sub>\<gamma>_is_maximal s'_in_e
      unfolding s\<^sub>\<gamma> sub.is_maximal_in_mset_iff to_mset_map
      by auto

    then show ?thesis ..
  qed
qed

lemma obtain_strictly_maximal:
  assumes
    grounding: "is_ground (e \<cdot> \<gamma>)" and
    ground_strictly_maximal: "is_strictly_maximal s\<^sub>G (e \<cdot> \<gamma>)"
  obtains s where "is_strictly_maximal s e" "s\<^sub>G = s \<cdot>\<^sub>s \<gamma>"
proof-

  obtain s where s_in_e: "s \<in># to_mset e" and s\<^sub>G: "s\<^sub>G = s \<cdot>\<^sub>s \<gamma>"
    using is_strictly_maximal_in_to_mset[OF ground_strictly_maximal]
    unfolding to_mset_map
    by auto

  show ?thesis
  proof (cases "is_strictly_maximal s e")
    case True

    show ?thesis
      using that[OF True s\<^sub>G] .
  next
    case False

    then obtain s' where s'_in_e: "s' \<in># to_mset e - {#s#}" and s_less_eq_s': "s \<preceq> s'"
      using s_in_e
      unfolding sub.is_strictly_maximal_in_mset_iff
      by blast

    have "s \<cdot>\<^sub>s \<gamma> \<preceq> s' \<cdot>\<^sub>s \<gamma>"
      using
        sub.less_eq.ground_subst_stability[OF _ _ s_less_eq_s'] grounding s_in_e
        in_diffD[OF s'_in_e]
      unfolding to_mset_to_set
      by (meson to_set_is_ground_subst)

    moreover have "s' \<cdot>\<^sub>s \<gamma> \<in># to_mset (e \<cdot> \<gamma>) - {#s \<cdot>\<^sub>s \<gamma>#}"
    proof -

      obtain M where "to_mset e = add_mset s M"
        using multi_member_split[OF s_in_e]
        by blast

      then show ?thesis
        using s'_in_e
        unfolding to_mset_map
        by auto
    qed

    ultimately have False
      using ground_strictly_maximal
      unfolding s\<^sub>G sub.is_strictly_maximal_in_mset_iff
      by blast

    then show ?thesis ..
  qed
qed

lemma is_maximal_if_grounding_is_maximal:
  assumes
    s_in_e: "s \<in># to_mset e" and
    grounding: "is_ground (e \<cdot> \<gamma>)" and
    s_grounding_is_maximal: "is_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
  shows "is_maximal s e"
proof (rule ccontr)
  assume "\<not> is_maximal s e"

  then obtain s' where s_less_s': "s \<prec> s'" and s'_in_e: "s' \<in># to_mset e"
    using s_in_e
    unfolding sub.is_maximal_in_mset_iff
    by blast

  have "s \<cdot>\<^sub>s \<gamma> \<prec> s' \<cdot>\<^sub>s \<gamma>"
    using sub.ground_subst_stability[OF _ _ s_less_s'] grounding s_in_e s'_in_e
    unfolding to_mset_to_set
    by (meson to_set_is_ground_subst)

  then show False
    using s_grounding_is_maximal s'_in_e
    unfolding sub.is_maximal_in_mset_iff to_mset_map
    by auto
qed

lemma is_strictly_maximal_if_grounding_is_strictly_maximal:
  assumes
    s_in_e: "s \<in># to_mset e" and
    grounding: "is_ground (e \<cdot> \<gamma>)" and
    s_grounding_is_strictly_maximal: "is_strictly_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
  shows "is_strictly_maximal s e"
proof -

  have "is_maximal s e"
    using
      is_maximal_if_grounding_is_maximal[OF s_in_e grounding]
      sub.is_maximal_in_mset_if_is_strictly_maximal_in_mset[OF s_grounding_is_strictly_maximal]
    by blast

  moreover have "s \<notin># to_mset e - {#s#}"
  proof
    assume "s \<in># to_mset e - {#s#}"

    moreover obtain M where "to_mset e = add_mset s M"
      using multi_member_split[OF s_in_e]
      by blast

    ultimately have "s \<cdot>\<^sub>s \<gamma> \<in># to_mset (e \<cdot> \<gamma>) - {#s \<cdot>\<^sub>s \<gamma>#}"
      unfolding to_mset_map
      by auto

    then show False
      using s_grounding_is_strictly_maximal
      unfolding sub.is_strictly_maximal_in_mset_iff
      by blast
  qed

  ultimately show ?thesis
    unfolding sub.is_strictly_maximal_in_mset_iff sub.is_maximal_in_mset_iff reflclp_iff
    by (metis in_diffD)
qed

text \<open>Maximality in a grounding carries over to every instance whose substitution the grounding
  absorbs.\<close>

lemma is_maximal_subst_if_grounding_is_maximal:
  assumes
    "s \<in># to_mset e"
    "is_ground (e \<cdot> \<gamma>)"
    "is_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
    "\<sigma> \<odot> \<gamma> = \<gamma>"
  shows "is_maximal (s \<cdot>\<^sub>s \<sigma>) (e \<cdot> \<sigma>)"
proof (rule is_maximal_if_grounding_is_maximal[of "s \<cdot>\<^sub>s \<sigma>" "e \<cdot> \<sigma>" \<gamma>])

  show "s \<cdot>\<^sub>s \<sigma> \<in># to_mset (e \<cdot> \<sigma>)"
    using assms(1)
    unfolding to_mset_map
    by simp

  show "is_ground (e \<cdot> \<sigma> \<cdot> \<gamma>)" "is_maximal (s \<cdot>\<^sub>s \<sigma> \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<sigma> \<cdot> \<gamma>)"
    using assms(2, 3)
    unfolding subst_comp_subst[symmetric] sub.subst_comp_subst[symmetric] assms(4)
    by simp_all
qed

lemma is_strictly_maximal_subst_if_grounding_is_strictly_maximal:
  assumes
    "s \<in># to_mset e"
    "is_ground (e \<cdot> \<gamma>)"
    "is_strictly_maximal (s \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<gamma>)"
    "\<sigma> \<odot> \<gamma> = \<gamma>"
  shows "is_strictly_maximal (s \<cdot>\<^sub>s \<sigma>) (e \<cdot> \<sigma>)"
proof (rule is_strictly_maximal_if_grounding_is_strictly_maximal[of "s \<cdot>\<^sub>s \<sigma>" "e \<cdot> \<sigma>" \<gamma>])

  show "s \<cdot>\<^sub>s \<sigma> \<in># to_mset (e \<cdot> \<sigma>)"
    using assms(1)
    unfolding to_mset_map
    by simp

  show "is_ground (e \<cdot> \<sigma> \<cdot> \<gamma>)" "is_strictly_maximal (s \<cdot>\<^sub>s \<sigma> \<cdot>\<^sub>s \<gamma>) (e \<cdot> \<sigma> \<cdot> \<gamma>)"
    using assms(2, 3)
    unfolding subst_comp_subst[symmetric] sub.subst_comp_subst[symmetric] assms(4)
    by simp_all
qed

end

text \<open>The multiset extension of an order that is stable under grounding substitutions and total and
  well-founded on ground expressions.\<close>

locale ground_stable_total_wellfounded_multiset_extension =
  ground_stable_multiset_extension +
  ground_total_multiset_extension +
  ground_wellfounded_multiset_extension


subsection \<open>Substitution update stability\<close>

locale subst_update_stable_multiset_extension =
  generic_subst_update_lifting where apply_subst = apply_subst +
  grounded_multiset_extension +
  sub: subst_update_stable_order where
    vars = sub_vars and subst = sub_subst and is_ground = sub_is_ground and
    apply_subst = apply_subst
  for apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69)
begin

sublocale based_substitution_lifting
  by unfold_locales

sublocale_ext subst_update_stable_order
  via strict_order, based_substitution
proof unfold_locales
  fix u x \<gamma> e

  assume
    u_is_valid: "is_valid_update x u" and
    u_is_ground: "base_is_ground u" and
    u_less: "base_less u (x \<cdot>v \<gamma>)" and
    grounding: "is_ground (e \<cdot> \<gamma>)" and
    x: "x \<in> vars e"

  show "e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk> \<prec>\<^sub>m e \<cdot> \<gamma>"
  proof (rule less_if_all_less_eq_ex_less)

    show "\<forall>sub \<in># to_mset e. sub \<cdot>\<^sub>s \<gamma>\<lbrakk>x := u\<rbrakk> \<preceq> sub \<cdot>\<^sub>s \<gamma>"
      using sub.subst_update_stability[OF u_is_valid u_is_ground u_less] grounding x
      unfolding vars_def
      by (metis sub.all_subst_ident_if_ground sub.le_less sub.subst_update to_mset_to_set
          to_set_is_ground_subst)

    then show "\<exists>sub \<in># to_mset e. sub \<cdot>\<^sub>s \<gamma>\<lbrakk>x := u\<rbrakk> \<prec> sub \<cdot>\<^sub>s \<gamma>"
      using sub.subst_update_stability[OF u_is_valid u_is_ground u_less] grounding x
      unfolding vars_def is_ground_def
      by (metis UN_iff subst_in_to_set_subst to_mset_to_set)
  qed
qed

end

end
