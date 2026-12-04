theory Natural_Functor
  imports
    Monoid_Action
    Const_Function
    Locale_Witness
    Locale_Ext
begin

locale natural_functor =
  elements: right_monoid_action comp id "apply" +
  right_monoid_action comp id map
  for
    comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    id :: 'f and
    "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    map :: "'b \<Rightarrow> 'f \<Rightarrow> 'b" +
  fixes
    to_set :: "'b \<Rightarrow> 'a set"
  assumes
    to_set_map [simp]: "\<And>b f. to_set (map b f) = (\<lambda>a. apply a f) ` to_set b" and
    map_cong0: "\<And>b f g. (\<And>a. a \<in> to_set b \<Longrightarrow> apply a f = apply a g) \<Longrightarrow> map b f = map b g"
begin

lemmas map_comp = action_compatibility
lemmas map_id = action_neutral

lemma map_cong:
  assumes "b = b'" "\<And>a. a \<in> to_set b' \<Longrightarrow> apply a f = apply a g"
  shows "map b f = map b' g"
  using assms(1,2) map_cong0
  by blast

lemma map_id_cong [simp]:
  assumes "\<And>a. a \<in> to_set b \<Longrightarrow> apply a f = a"
  shows "map b f = b"
  using assms map_cong0 map_id elements.action_neutral
  by metis

lemma to_set_empty_map [simp]:
  assumes "to_set b = {}"
  shows "map b f = b"
  using assms map_id_cong empty_iff
  by fast

lemma map_in_to_set:
  assumes "map b f = b" "a \<in> to_set b"
  shows "apply a f \<in> to_set b"
  using assms(1,2) to_set_map image_eqI
  by metis

lemma to_set_map_not_ident:
  assumes "a \<in> to_set b" "apply a f \<notin> to_set b"
  shows "map b f \<noteq> b"
  using assms(1,2) map_in_to_set
  by blast

lemma map_inverse:
  assumes "\<And>a. a \<in> to_set b \<Longrightarrow> apply (apply a f) g = a"
  shows "map (map b f) g = b"
  by (metis assms elements.action_compatibility action_compatibility
      map_id_cong)

end

text \<open>Constant actions form a natural functor, e.g.\ substitutions acting on ground expressions.
  This is a witness rather than a sublocale of \<^locale>\<open>monoid\<close>: as a sublocale it would export
  simp rules with a free \<open>to_set\<close> head and rename existing facts of every monoid instance.\<close>

lemma const_natural_functor [locale_witness]:
  fixes comp id
  assumes "monoid comp id"
  shows "natural_functor comp id const const to_set"
proof -

  interpret monoid comp id
    using assms .

  show ?thesis
    by unfold_locales auto
qed

text \<open>Every element is the only element of some container, e.g.\ the image of a constant map
  over a nonempty container.\<close>

locale singleton_to_set =
  fixes to_set :: "'expr \<Rightarrow> 'sub set"
  assumes exists_singleton:
    "\<And>sub. \<exists>e. to_set e = {sub}"

locale nonempty_to_set =
  fixes to_set
  assumes exists_functor [intro]: "\<And>a. \<exists>b. a \<in> to_set b"
begin

lemma exists_nonempty: "\<exists>b. to_set b \<noteq> {}"
  using exists_functor
  by fast

end

locale finite_to_set =
  fixes to_set :: "'b \<Rightarrow> 'a set"
  assumes finite_to_set [intro]: "\<And>b. finite (to_set b)"

text \<open>The elements of a container of containers are the elements of its containers.\<close>

locale to_set_composition =
  fixes
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    to_set :: "'c \<Rightarrow> 'b set"
begin

abbreviation composed_to_set :: "'c \<Rightarrow> 'a set" where
  "composed_to_set c \<equiv> \<Union>(sub_to_set ` to_set c)"

end

locale singleton_to_set_composition =
  to_set_composition +
  sub: singleton_to_set sub_to_set +
  singleton_to_set to_set
begin

sublocale composition: singleton_to_set composed_to_set
proof unfold_locales
  fix a

  obtain b where "sub_to_set b = {a}"
    using sub.exists_singleton
    by blast

  moreover obtain c where "to_set c = {b}"
    using exists_singleton
    by blast

  ultimately have "composed_to_set c = {a}"
    by simp

  then show "\<exists>c. composed_to_set c = {a}" ..
qed

end

locale nonempty_to_set_composition =
  to_set_composition +
  sub: nonempty_to_set sub_to_set +
  nonempty_to_set to_set
begin

sublocale composition: nonempty_to_set composed_to_set
  using sub.exists_functor exists_functor
  by unfold_locales fast

end

locale finite_to_set_composition =
  to_set_composition +
  sub: finite_to_set sub_to_set +
  finite_to_set to_set
begin

sublocale composition: finite_to_set composed_to_set
  by unfold_locales (simp add: sub.finite_to_set finite_to_set)

end

locale conditional_natural_functor_conversion =
  natural_functor +
  functor': natural_functor where
    comp = comp' and id = id' and "apply" = apply' and map = map' and to_set = to_set' +
  elements: conditional_right_monoid_action_conversion where
    comp' = comp' and id' = id' and apply' = apply' and is_convertible = element_is_convertible
  for
    comp' :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    id' :: 'g and
    apply' :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" and
    map' :: "'d \<Rightarrow> 'g \<Rightarrow> 'd" and
    to_set' :: "'d \<Rightarrow> 'b set" and
    element_is_convertible +
  fixes
    map_to :: "'c \<Rightarrow> 'to \<Rightarrow> 'd" and
    map_from :: "'d \<Rightarrow> 'from \<Rightarrow> 'c" and
    is_convertible :: "'c \<Rightarrow> bool"
  assumes
    to_set'_map_to [simp]:
      "\<And>c t. to_set' (map_to c t) = (\<lambda>a. apply_to a t) ` to_set c" and
    to_set_map_from [simp]:
      "\<And>d f. to_set (map_from d f) = (\<lambda>b. apply_from b f) ` to_set' d" and
    map_to_cong0:
      "\<And>c t u. (\<And>a. a \<in> to_set c \<Longrightarrow> apply_to a t = apply_to a u) \<Longrightarrow> map_to c t = map_to c u" and
    map_from_cong0:
      "\<And>d f g. (\<And>b. b \<in> to_set' d \<Longrightarrow> apply_from b f = apply_from b g) \<Longrightarrow>
        map_from d f = map_from d g" and
    map_from_map_to_if [simp]:
      "\<And>c t f. is_convertible c \<Longrightarrow> map_from (map_to c t) f = map c (comp_to_from t f)" and
    map_to_map_from [simp]:
      "\<And>d f t. map_to (map_from d f) t = map' d (comp_from_to f t)" and
    map_to_map_if [simp]:
      "\<And>c e t. is_convertible c \<Longrightarrow> map_to (map c e) t = map_to c (comp_a_to e t)" and
    map'_map_to_if [simp]:
      "\<And>c t e. is_convertible c \<Longrightarrow> map' (map_to c t) e = map_to c (comp_to_b t e)" and
    map_from_map' [simp]:
      "\<And>d e f. map_from (map' d e) f = map_from d (comp_b_from e f)" and
    map_map_from [simp]:
      "\<And>d f e. map (map_from d f) e = map_from d (comp_from_a f e)" and
    is_convertible_to_set:
      "\<And>c a. is_convertible c \<Longrightarrow> a \<in> to_set c \<Longrightarrow> element_is_convertible a" and
    is_convertible_map_from:
      "\<And>b f. (\<And>x. element_is_convertible (apply_from x f)) \<Longrightarrow> is_convertible (map_from b f)"
begin

lemma map_from_map_to_cong:
  assumes "is_convertible c" "\<And>a. a \<in> to_set c \<Longrightarrow> apply a e = apply_from (apply_to a t) f"
  shows "map_from (map_to c t) f = map c e"
  unfolding map_from_map_to_if[OF assms(1)]
  using assms(2) is_convertible_to_set[OF assms(1)]
  by (auto intro!: map_cong0 simp: elements.apply_comp_to_from_if)

lemma map_to_map_from_cong:
  assumes "\<And>b. b \<in> to_set' d \<Longrightarrow> apply' b e = apply_to (apply_from b f) t"
  shows "map_to (map_from d f) t = map' d e"
  unfolding map_to_map_from
  using assms
  by (auto intro!: functor'.map_cong0 simp: elements.apply_comp_from_to)

text \<open>The maps form a conversion of monoid actions, so that a functor can serve as the elements
  of the next one. Its laws are the simplification rules above read backwards.\<close>

sublocale conditional_right_monoid_action_conversion where
  "apply" = map and apply' = map' and apply_to = map_to and apply_from = map_from
  by unfold_locales auto

end

locale natural_functor_conversion =
  conditional_natural_functor_conversion where
    is_convertible = "\<lambda>_. True" and element_is_convertible = "\<lambda>_. True" +
  elements: right_monoid_action_conversion
begin

lemmas map_from_map_to [simp] = map_from_map_to_if[OF TrueI]
lemmas map_to_map [simp] = map_to_map_if[OF TrueI]
lemmas map'_map_to [simp] = map'_map_to_if[OF TrueI]

end

text \<open>Composition of natural functors over a shared monoid: the outer functor's element
  action is the sub-functor's container map, so the composed functor needs no new map ---
  only the composed element set.\<close>

locale natural_functor_composition =
  sub: natural_functor where map = sub_map and to_set = sub_to_set +
  natural_functor where "apply" = sub_map and map = map and to_set = to_set +
  to_set_composition sub_to_set to_set
  for
    sub_map :: "'b \<Rightarrow> 'f \<Rightarrow> 'b" and
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    map :: "'c \<Rightarrow> 'f \<Rightarrow> 'c" and
    to_set :: "'c \<Rightarrow> 'b set"
begin

sublocale composition: natural_functor comp id "apply" map composed_to_set
proof unfold_locales

  show "composed_to_set (map b f) = (\<lambda>a. apply a f) ` composed_to_set b" for b f
    by auto
next
  fix b f g
  assume a: "\<And>a. a \<in> composed_to_set b \<Longrightarrow> apply a f = apply a g"

  show "map b f = map b g"
  proof (rule map_cong0)

    show "sub_map b' f = sub_map b' g" if "b' \<in> to_set b" for b'
    proof (rule sub.map_cong0)

      show "apply a' f = apply a' g" if "a' \<in> sub_to_set b'" for a'
        using a that \<open>b' \<in> to_set b\<close>
        by blast
    qed
  qed
qed

end

locale_ext conditional_natural_functor_conversion_composition =
  sub: conditional_natural_functor_conversion where
    map = sub_map and to_set = sub_to_set and
    map' = sub_map' and to_set' = sub_to_set' and
    map_to = sub_map_to and map_from = sub_map_from and
    element_is_convertible = sub_element_is_convertible and
    is_convertible = sub_is_convertible +
  conditional_natural_functor_conversion where
    map = map and to_set = to_set and map' = map' and to_set' = to_set' and
    map_to = map_to and map_from = map_from
  for
    sub_element_is_convertible :: "'a \<Rightarrow> bool" and
    sub_is_convertible :: "'b \<Rightarrow> bool" and
    sub_map :: "'b \<Rightarrow> 'f \<Rightarrow> 'b" and
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    sub_map' :: "'b' \<Rightarrow> 'g \<Rightarrow> 'b'" and
    sub_to_set' :: "'b' \<Rightarrow> 'a' set" and
    sub_map_to :: "'b \<Rightarrow> 'to \<Rightarrow> 'b'" and
    sub_map_from :: "'b' \<Rightarrow> 'from \<Rightarrow> 'b" and
    map :: "'c \<Rightarrow> 'f \<Rightarrow> 'c" and
    to_set :: "'c \<Rightarrow> 'b set" and
    map' :: "'c' \<Rightarrow> 'g \<Rightarrow> 'c'" and
    to_set' :: "'c' \<Rightarrow> 'b' set" and
    map_to :: "'c \<Rightarrow> 'to \<Rightarrow> 'c'" and
    map_from :: "'c' \<Rightarrow> 'from \<Rightarrow> 'c"
  via
    sub: conditional_right_monoid_action_conversion \<mapsto>
      elements: conditional_right_monoid_action_conversion
begin

sublocale natural_functor_composition
  by unfold_locales

sublocale_ext functor': natural_functor_composition where
  "apply" = apply' and sub_to_set = sub_to_set'
  via functor': natural_functor \<mapsto> natural_functor
  by unfold_locales

sublocale composition: conditional_natural_functor_conversion where
  to_set = composed_to_set and to_set' = functor'.composed_to_set and
  element_is_convertible = sub_element_is_convertible
proof unfold_locales

  show "functor'.composed_to_set (map_to c t) = (\<lambda>a. apply_to a t) ` composed_to_set c"
    for c t
    by auto
next

  show "composed_to_set (map_from d f) = (\<lambda>b. apply_from b f) ` functor'.composed_to_set d"
    for d f
    by auto
next
  fix c t u
  assume a: "\<And>a. a \<in> composed_to_set c \<Longrightarrow> apply_to a t = apply_to a u"

  show "map_to c t = map_to c u"
  proof (rule map_to_cong0)

    show "sub_map_to b' t = sub_map_to b' u" if "b' \<in> to_set c" for b'
    proof (rule sub.map_to_cong0)

      show "apply_to a' t = apply_to a' u" if "a' \<in> sub_to_set b'" for a'
        using a that \<open>b' \<in> to_set c\<close>
        by blast
    qed
  qed
next
  fix d f g
  assume a: "\<And>b. b \<in> functor'.composed_to_set d \<Longrightarrow> apply_from b f = apply_from b g"

  show "map_from d f = map_from d g"
  proof (rule map_from_cong0)

    show "sub_map_from b' f = sub_map_from b' g" if "b' \<in> to_set' d" for b'
    proof (rule sub.map_from_cong0)

      show "apply_from a' f = apply_from a' g" if "a' \<in> sub_to_set' b'" for a'
        using a that \<open>b' \<in> to_set' d\<close>
        by blast
    qed
  qed
next
  fix c e t

  assume "is_convertible c"

  then show "map_to (map c e) t = map_to c (comp_a_to e t)"
    by (rule map_to_map_if)
next
  fix d f t

  show "map_to (map_from d f) t = map' d (comp_from_to f t)"
    by (rule map_to_map_from)
next
  fix c t e
  assume "is_convertible c"

  then show "map' (map_to c t) e = map_to c (comp_to_b t e)"
    by (rule map'_map_to_if)
next
  fix d e f

  show "map_from (map' d e) f = map_from d (comp_b_from e f)"
    by (rule map_from_map')
next
  fix c t f
  assume "is_convertible c"

  then show "map_from (map_to c t) f = map c (comp_to_from t f)"
    by (rule map_from_map_to_if)
next
  fix d f e

  show "map (map_from d f) e = map_from d (comp_from_a f e)"
    by (rule map_map_from)
next
  fix c a
  assume "is_convertible c" "a \<in> composed_to_set c"

  then show "sub_element_is_convertible a"
    using is_convertible_to_set sub.is_convertible_to_set
    by fastforce
next
  fix b f
  assume "\<And>x. sub_element_is_convertible (apply_from x f)"

  then show "is_convertible (map_from b f)"
    using is_convertible_map_from sub.is_convertible_map_from
    by presburger
qed

end

locale_ext natural_functor_conversion_composition =
  sub: natural_functor_conversion where
    map = sub_map and to_set = sub_to_set and
    map' = sub_map' and to_set' = sub_to_set' and
    map_to = sub_map_to and map_from = sub_map_from +
  natural_functor_conversion where
    map = map and to_set = to_set and map' = map' and to_set' = to_set' and
    map_to = map_to and map_from = map_from
  for
    sub_map :: "'b \<Rightarrow> 'f \<Rightarrow> 'b" and
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    sub_map' :: "'b' \<Rightarrow> 'g \<Rightarrow> 'b'" and
    sub_to_set' :: "'b' \<Rightarrow> 'a' set" and
    sub_map_to :: "'b \<Rightarrow> 'to \<Rightarrow> 'b'" and
    sub_map_from :: "'b' \<Rightarrow> 'from \<Rightarrow> 'b" and
    map :: "'c \<Rightarrow> 'f \<Rightarrow> 'c" and
    to_set :: "'c \<Rightarrow> 'b set" and
    map' :: "'c' \<Rightarrow> 'g \<Rightarrow> 'c'" and
    to_set' :: "'c' \<Rightarrow> 'b' set" and
    map_to :: "'c \<Rightarrow> 'to \<Rightarrow> 'c'" and
    map_from :: "'c' \<Rightarrow> 'from \<Rightarrow> 'c"
  via
    sub: conditional_right_monoid_action_conversion \<mapsto>
      elements: conditional_right_monoid_action_conversion
begin

sublocale conditional_natural_functor_conversion_composition where
  sub_element_is_convertible = "\<lambda>_. True" and
  sub_is_convertible = "\<lambda>_. True" and
  is_convertible = "\<lambda>_. True"
  by unfold_locales

sublocale composition: natural_functor_conversion where
  to_set = composed_to_set and to_set' = functor'.composed_to_set
  by unfold_locales

sublocale_ext composition': natural_functor_conversion where
  apply_to = apply_from and apply_from = apply_to and comp_to_from = comp_from_to and
  comp_from_to = comp_to_from and comp_a_to = comp_b_from and comp_to_b = comp_from_a and
  comp_b_from = comp_a_to and comp_from_a = comp_to_b and map_to = map_from and map_from = map_to
  via
    composition: natural_functor \<mapsto> functor': natural_functor,
    functor'.composition: natural_functor \<mapsto> natural_functor
  using
    sub.elements.apply_comp_from_to sub.elements.apply_comp_to_from sub.elements.apply_comp_b_from
    sub.elements.apply_comp_from_a sub.elements.apply_comp_a_to sub.elements.apply_comp_to_b
    composition.to_set_map_from composition.to_set'_map_to composition.map_from_cong0
    composition.map_to_cong0 composition.map_to_map_from  composition.map_from_map_to
    composition.map_from_map' composition.map_map_from composition.map_to_map
    composition.map'_map_to
  by unfold_locales presburger+

end

end
