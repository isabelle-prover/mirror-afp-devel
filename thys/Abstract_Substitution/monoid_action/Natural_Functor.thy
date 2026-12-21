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


subsection \<open>Morphisms of natural functors\<close>

text \<open>A morphism of natural functors maps the containers of one natural functor to those of
  another one, along the arrows of a morphism of the actions on their elements: the elements of the
  image of a container are the images of its elements, and the map of the containers commutes with
  the arrows. It goes one way; a conversion is a morphism each way. The conditional form only
  speaks of the convertible containers.\<close>

locale conditional_natural_functor_morphism =
  natural_functor +
  target: natural_functor where
    comp = comp' and id = id' and "apply" = apply' and map = map' and to_set = to_set' +
  elements: conditional_right_monoid_action_morphism where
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
    is_convertible :: "'c \<Rightarrow> bool"
  assumes
    to_set'_map_to: "\<And>c t. to_set' (map_to c t) = (\<lambda>a. apply_to a t) ` to_set c" and
    map_to_cong0:
      "\<And>c t u. (\<And>a. a \<in> to_set c \<Longrightarrow> apply_to a t = apply_to a u) \<Longrightarrow> map_to c t = map_to c u" and
    map_to_map_if:
      "\<And>c e t. is_convertible c \<Longrightarrow> map_to (map c e) t = map_to c (comp_a_to e t)" and
    map'_map_to_if:
      "\<And>c t e. is_convertible c \<Longrightarrow> map' (map_to c t) e = map_to c (comp_to_b t e)" and
    is_convertible_to_set:
      "\<And>c a. is_convertible c \<Longrightarrow> a \<in> to_set c \<Longrightarrow> element_is_convertible a"
begin

text \<open>The maps form a morphism of monoid actions, so that a functor can serve as the elements of
  the next one.\<close>

sublocale conditional_right_monoid_action_morphism where
  "apply" = map and apply' = map' and apply_to = map_to
  by unfold_locales (simp_all add: map_to_map_if map'_map_to_if)

end

locale natural_functor_morphism =
  conditional_natural_functor_morphism where
    is_convertible = "\<lambda>_. True" and element_is_convertible = "\<lambda>_. True"
begin

lemmas map_to_map = map_to_map_if[OF TrueI]
lemmas map'_map_to = map'_map_to_if[OF TrueI]

end


subsection \<open>Homomorphisms of natural functors\<close>

text \<open>A homomorphism of natural functors maps the containers of one natural functor to those of
  another one, along a map of the elements: the elements of the image of a container are the images
  of its elements, and the map of the containers commutes with a pair of arrows, if the map of the
  elements commutes with them on the elements of the container. The arrows are not mapped: an arrow
  of the target need not come from one of the source. The conditional form only speaks of the
  compatible pairs of arrows, e.g.\ those that keep sorts.\<close>

locale conditional_natural_functor_homomorphism =
  natural_functor where
    comp = comp and id = id and "apply" = "apply" and map = map and to_set = to_set +
  target: natural_functor where
    comp = comp' and id = id' and "apply" = apply' and map = map' and to_set = to_set'
  for
    comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    id :: 'f and
    "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    map :: "'b \<Rightarrow> 'f \<Rightarrow> 'b" and
    to_set :: "'b \<Rightarrow> 'a set" and
    comp' :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    id' :: 'g and
    apply' :: "'c \<Rightarrow> 'g \<Rightarrow> 'c" and
    map' :: "'d \<Rightarrow> 'g \<Rightarrow> 'd" and
    to_set' :: "'d \<Rightarrow> 'c set" +
  fixes
    sub_embed :: "'a \<Rightarrow> 'c" and
    embed :: "'b \<Rightarrow> 'd" and
    is_compatible :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
  assumes
    to_set'_embed: "\<And>b. to_set' (embed b) = sub_embed ` to_set b" and
    embed_map_if:
      "\<And>b f g. is_compatible f g \<Longrightarrow>
        (\<And>a. a \<in> to_set b \<Longrightarrow> sub_embed (apply a f) = apply' (sub_embed a) g) \<Longrightarrow>
        embed (map b f) = map' (embed b) g"

locale natural_functor_homomorphism =
  conditional_natural_functor_homomorphism where is_compatible = "\<lambda>_ _. True"
begin

lemmas embed_map = embed_map_if[OF TrueI]

end

text \<open>Every arrow of a morphism of natural functors is a homomorphism. For the natural functors of
  the BNFs the arrows are the functions between the elements, so their maps at every function are
  homomorphisms.\<close>

context natural_functor_morphism
begin

sublocale arrow: natural_functor_homomorphism where
  sub_embed = "\<lambda>a. apply_to a t" and embed = "\<lambda>c. map_to c t"
  for t
proof unfold_locales

  show "to_set' (map_to c t) = (\<lambda>a. apply_to a t) ` to_set c" for c
    by (rule to_set'_map_to)
next

  show "map_to (map c f) t = map' (map_to c t) g"
    if "\<And>a. a \<in> to_set c \<Longrightarrow> apply_to (apply a f) t = apply' (apply_to a t) g"
    for c f g
  proof -

    have "apply_to a (comp_a_to f t) = apply_to a (comp_to_b t g)" if "a \<in> to_set c" for a
      using that \<open>\<And>a. a \<in> to_set c \<Longrightarrow> apply_to (apply a f) t = apply' (apply_to a t) g\<close>
      by (simp add: elements.apply_comp_a_to_if elements.apply_comp_to_b_if)

    then have "map_to c (comp_a_to f t) = map_to c (comp_to_b t g)"
      by (rule map_to_cong0)

    then show ?thesis
      by (simp add: map_to_map map'_map_to)
  qed
qed

end

text \<open>Over a homomorphism of the actions on the elements, a homomorphism of natural functors is a
  homomorphism of the actions on the containers.\<close>

locale natural_functor_action_homomorphism =
  natural_functor_homomorphism +
  elements: right_action_homomorphism where
    action = "apply" and action' = apply' and embed = sub_embed
begin

sublocale right_action_homomorphism where action = map and action' = map' and embed = embed
  by unfold_locales (simp add: embed_map elements.embed_action)

end


subsection "Conversions of natural functors"

text \<open>A conversion is a morphism each way, with the round trips. The way back converts every
  container.\<close>

locale conditional_natural_functor_conversion =
  conditional_natural_functor_morphism where
    comp = comp and id = id and "apply" = "apply" and map = map and to_set = to_set and
    comp' = comp' and id' = id' and apply' = apply' and map' = map' and to_set' = to_set' and
    element_is_convertible = element_is_convertible +
  elements: conditional_right_monoid_action_conversion where
    comp = comp and id = id and "apply" = "apply" and comp' = comp' and id' = id' and
    apply' = apply' and apply_from = apply_from and comp_b_from = comp_b_from and
    comp_from_a = comp_from_a and is_convertible = element_is_convertible +
  "from": conditional_natural_functor_morphism where
    comp = comp' and id = id' and "apply" = apply' and map = map' and to_set = to_set' and
    comp' = comp and id' = id and apply' = "apply" and map' = map and to_set' = to_set and
    element_is_convertible = "\<lambda>_. True" and apply_to = apply_from and
    comp_a_to = comp_b_from and comp_to_b = comp_from_a and map_to = map_from and
    is_convertible = "\<lambda>_. True"
  for
    comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    id :: 'f and
    "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    map :: "'c \<Rightarrow> 'f \<Rightarrow> 'c" and
    to_set :: "'c \<Rightarrow> 'a set" and
    comp' :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    id' :: 'g and
    apply' :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" and
    map' :: "'d \<Rightarrow> 'g \<Rightarrow> 'd" and
    to_set' :: "'d \<Rightarrow> 'b set" and
    element_is_convertible :: "'a \<Rightarrow> bool" and
    apply_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    comp_b_from :: "'g \<Rightarrow> 'from \<Rightarrow> 'from" and
    comp_from_a :: "'from \<Rightarrow> 'f \<Rightarrow> 'from" and
    map_from :: "'d \<Rightarrow> 'from \<Rightarrow> 'c" +
  assumes
    map_from_map_to_if [simp]:
      "\<And>c t f. is_convertible c \<Longrightarrow> map_from (map_to c t) f = map c (comp_to_from t f)" and
    map_to_map_from [simp]:
      "\<And>d f t. map_to (map_from d f) t = map' d (comp_from_to f t)" and
    is_convertible_map_from:
      "\<And>b f. (\<And>x. element_is_convertible (apply_from x f)) \<Longrightarrow> is_convertible (map_from b f)"
begin

declare to_set'_map_to [simp] map_to_map_if [simp] map'_map_to_if [simp]

lemmas to_set_map_from [simp] = from.to_set'_map_to
lemmas map_from_cong0 = from.map_to_cong0
lemmas map_from_map' [simp] = from.map_to_map_if[OF TrueI]
lemmas map_map_from [simp] = from.map'_map_to_if[OF TrueI]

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
  by (auto intro!: target.map_cong0 simp: elements.apply_comp_from_to)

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

sublocale natural_functor_morphism
  by intro_locales

declare map_to_map [simp] map'_map_to [simp]

lemmas map_from_map_to [simp] = map_from_map_to_if[OF TrueI]

end


subsection \<open>Compositions of natural functors\<close>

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

text \<open>The composition of two morphisms of natural functors: the inner one is the morphism of the
  elements of the outer one.\<close>

locale_ext conditional_natural_functor_morphism_composition =
  sub: conditional_natural_functor_morphism where
    map = sub_map and to_set = sub_to_set and map' = sub_map' and to_set' = sub_to_set' and
    map_to = sub_map_to and element_is_convertible = sub_element_is_convertible and
    is_convertible = sub_is_convertible +
  conditional_natural_functor_morphism where
    map = map and to_set = to_set and map' = map' and to_set' = to_set' and map_to = map_to
  for
    sub_element_is_convertible :: "'a \<Rightarrow> bool" and
    sub_is_convertible :: "'b \<Rightarrow> bool" and
    sub_map :: "'b \<Rightarrow> 'f \<Rightarrow> 'b" and
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    sub_map' :: "'b' \<Rightarrow> 'g \<Rightarrow> 'b'" and
    sub_to_set' :: "'b' \<Rightarrow> 'a' set" and
    sub_map_to :: "'b \<Rightarrow> 'to \<Rightarrow> 'b'" and
    map :: "'c \<Rightarrow> 'f \<Rightarrow> 'c" and
    to_set :: "'c \<Rightarrow> 'b set" and
    map' :: "'c' \<Rightarrow> 'g \<Rightarrow> 'c'" and
    to_set' :: "'c' \<Rightarrow> 'b' set" and
    map_to :: "'c \<Rightarrow> 'to \<Rightarrow> 'c'"
  via
    sub: conditional_right_monoid_action_morphism \<mapsto>
      elements: conditional_right_monoid_action_morphism
begin

sublocale natural_functor_composition
  by unfold_locales

sublocale_ext target: natural_functor_composition where
  "apply" = apply' and sub_to_set = sub_to_set'
  via target: natural_functor \<mapsto> natural_functor
  by unfold_locales

sublocale composition: conditional_natural_functor_morphism where
  to_set = composed_to_set and to_set' = target.composed_to_set and
  element_is_convertible = sub_element_is_convertible
proof unfold_locales

  show "target.composed_to_set (map_to c t) = (\<lambda>a. apply_to a t) ` composed_to_set c"
    for c t
    by (auto simp: to_set'_map_to sub.to_set'_map_to)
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
  fix c e t
  assume "is_convertible c"

  then show "map_to (map c e) t = map_to c (comp_a_to e t)"
    by (rule map_to_map_if)
next
  fix c t e
  assume "is_convertible c"

  then show "map' (map_to c t) e = map_to c (comp_to_b t e)"
    by (rule map'_map_to_if)
next
  fix c a
  assume "is_convertible c" "a \<in> composed_to_set c"

  then show "sub_element_is_convertible a"
    using is_convertible_to_set sub.is_convertible_to_set
    by fastforce
qed

end

text \<open>The composition of two conversions is the composition of their morphisms each way, with the
  round trips.\<close>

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

sublocale conditional_natural_functor_morphism_composition
  by unfold_locales

sublocale "from": conditional_natural_functor_morphism_composition where
  comp = comp' and id = id' and "apply" = apply' and comp' = comp and id' = id and
  apply' = "apply" and apply_to = apply_from and comp_a_to = comp_b_from and
  comp_to_b = comp_from_a and sub_element_is_convertible = "\<lambda>_. True" and
  sub_is_convertible = "\<lambda>_. True" and sub_map = sub_map' and sub_to_set = sub_to_set' and
  sub_map' = sub_map and sub_to_set' = sub_to_set and sub_map_to = sub_map_from and
  map = map' and to_set = to_set' and map' = map and to_set' = to_set and map_to = map_from and
  is_convertible = "\<lambda>_. True"
  by unfold_locales

sublocale composition: conditional_natural_functor_conversion where
  to_set = composed_to_set and to_set' = target.composed_to_set and
  element_is_convertible = sub_element_is_convertible
proof unfold_locales
  fix c t f
  assume "is_convertible c"

  then show "map_from (map_to c t) f = map c (comp_to_from t f)"
    by (rule map_from_map_to_if)
next
  fix d f t

  show "map_to (map_from d f) t = map' d (comp_from_to f t)"
    by (rule map_to_map_from)
next
  fix b f
  assume "\<And>x. sub_element_is_convertible (apply_from x f)"

  then show "is_convertible (map_from b f)"
    using is_convertible_map_from sub.is_convertible_map_from
    by presburger
qed

end

end
