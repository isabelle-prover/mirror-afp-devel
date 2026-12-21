theory Endomap_Natural_Functor
  imports
    Natural_Functor
begin

locale_ext endomap_natural_functor =
  natural_functor where map = "fun_map map" and to_set = to_set
  for
    map :: "('a \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> 'b" and
    to_set :: "'b \<Rightarrow> 'a set"
  via registered fun_action: right_monoid_action \<mapsto> elements: right_monoid_action
begin

declare map_comp[symmetric, simp] map_id[unfolded id_def, simp]

end

lemma singleton_to_set_from_nonempty_endomap [locale_witness]:
  fixes map :: "('a \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> 'b"
  assumes "endomap_natural_functor map to_set" "nonempty_to_set to_set"
  shows "singleton_to_set to_set"
proof -

  interpret endomap_natural_functor map to_set
    using assms(1) .

  interpret nonempty_to_set to_set
    using assms(2) .

  show ?thesis
  proof unfold_locales
    fix a

    obtain b where "a \<in> to_set b"
      using exists_functor ..

    then have "to_set (map (\<lambda>_. a) b) = {a}"
      by auto

    then show "\<exists>e. to_set e = {a}"
      by (rule exI)
  qed
qed

text \<open>Functions convert their arguments by application, for any convertibility.\<close>

global_interpretation fun_conversion: conditional_right_monoid_action_conversion where
  comp = "(\<circ>>)" and id = id and "apply" = fun_apply and
  comp' = "(\<circ>>)" and id' = id and apply' = fun_apply and
  apply_to = fun_apply and apply_from = fun_apply and
  comp_to_from = "(\<circ>>)" and comp_from_to = "(\<circ>>)" and comp_a_to = "(\<circ>>)" and
  comp_to_b = "(\<circ>>)" and comp_b_from = "(\<circ>>)" and comp_from_a = "(\<circ>>)" and
  is_convertible = is_convertible
  for is_convertible
  by unfold_locales auto

text \<open>A morphism of endomap functors converts along functions between the elements.\<close>

locale_ext conditional_endomap_natural_functor_morphism =
  endomap_natural_functor +
  target: endomap_natural_functor where map = map' and to_set = to_set' +
  conditional_natural_functor_morphism where
    comp = "(\<circ>>)" and id = id and "apply" = fun_apply and apply_to = fun_apply and
    comp_a_to = "(\<circ>>)" and comp_to_b = "(\<circ>>)" and map = "fun_map map" and
    map' = "fun_map map'" and to_set' = to_set' and map_to = "fun_map map_to"
  for
    map' :: "('a' \<Rightarrow> 'a') \<Rightarrow> 'b' \<Rightarrow> 'b'" and
    to_set' :: "'b' \<Rightarrow> 'a' set" and
    map_to :: "('a \<Rightarrow> 'a') \<Rightarrow> 'b \<Rightarrow> 'b'"
  via registered fun_action: right_monoid_action \<mapsto> target.elements: right_monoid_action

locale endomap_natural_functor_morphism =
  conditional_endomap_natural_functor_morphism where
    is_convertible = "\<lambda>_. True" and element_is_convertible = "\<lambda>_. True"
begin

sublocale_ext natural_functor_morphism
  via conditional_natural_functor_morphism
  by unfold_locales

end

locale_ext conditional_endomap_natural_functor_conversion =
  conditional_endomap_natural_functor_morphism +
  conditional_natural_functor_conversion where
    comp = "(\<circ>>)" and id = id and "apply" = fun_apply and apply_to = fun_apply and
    apply_from = fun_apply and comp_to_from = "(\<circ>>)" and comp_from_to = "(\<circ>>)" and
    comp_a_to = "(\<circ>>)" and comp_to_b = "(\<circ>>)" and comp_b_from = "(\<circ>>)" and comp_from_a = "(\<circ>>)" and
    map = "fun_map map" and map' = "fun_map map'" and to_set' = to_set' and
    map_to = "fun_map map_to" and map_from = "fun_map map_from"
  for map_from :: "('a' \<Rightarrow> 'a) \<Rightarrow> 'b' \<Rightarrow> 'b"
  via registered fun_action: right_monoid_action \<mapsto> target.elements: right_monoid_action

locale endomap_natural_functor_conversion =
  conditional_endomap_natural_functor_conversion where
    is_convertible = "\<lambda>_. True" and element_is_convertible = "\<lambda>_. True"
begin

sublocale endomap_natural_functor_morphism
  by intro_locales

sublocale_ext natural_functor_conversion
  via conditional_natural_functor_conversion
  by unfold_locales

end

context endomap_natural_functor_conversion
begin

interpretation single_sorted: conditional_endomap_natural_functor_conversion where
  is_convertible = "\<lambda>b. const the_sort b = the_sort" and
  element_is_convertible = "\<lambda>a. const the_sort' a = the_sort'"
  for the_sort :: 'sort and the_sort' :: 'sort'
  by unfold_locales (auto intro: map_to_cong0 map_from_cong0)

lemmas conditional_endomap_natural_functor_conversion_const =
  single_sorted.conditional_endomap_natural_functor_conversion_axioms

end

declare
  endomap_natural_functor_conversion.conditional_endomap_natural_functor_conversion_const
    [locale_witness]


subsection \<open>Composition\<close>

text \<open>The composition of endomap functors maps the elements of the inner functor inside the
  elements of the outer one, and its elements are those of the inner functor in the elements of the
  outer one.\<close>

locale endomap_natural_functor_composition =
  sub: endomap_natural_functor where map = sub_map and to_set = sub_to_set +
  endomap_natural_functor where map = map +
  to_set_composition where sub_to_set = sub_to_set
  for
    sub_map :: "('a \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> 'b" and
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    map :: "('b \<Rightarrow> 'b) \<Rightarrow> 'c \<Rightarrow> 'c"
begin

abbreviation composed_map :: "('a \<Rightarrow> 'a) \<Rightarrow> 'c \<Rightarrow> 'c" where
  "composed_map f \<equiv> map (sub_map f)"

sublocale composition: endomap_natural_functor composed_map composed_to_set
proof unfold_locales
  fix c and f g :: "'a \<Rightarrow> 'a"

  show "composed_map (g \<circ> f) c = composed_map g (composed_map f c)"
    by (simp add: comp_def)
next
  fix c

  have "sub_map id = id"
    by (rule ext) simp

  then show "composed_map id c = c"
    by simp
next
  fix c and f :: "'a \<Rightarrow> 'a"

  show "composed_to_set (composed_map f c) = f ` composed_to_set c"
    by auto
next
  fix c and f g :: "'a \<Rightarrow> 'a"
  assume "\<And>a. a \<in> composed_to_set c \<Longrightarrow> f a = g a"

  then show "composed_map f c = composed_map g c"
    by (auto intro!: map_cong0 sub.map_cong0)
qed

end

locale endomap_natural_functor_conversion_composition =
  sub: endomap_natural_functor_conversion where
    map = sub_map and to_set = sub_to_set and map' = sub_map' and to_set' = sub_to_set' and
    map_to = sub_map_to and map_from = sub_map_from +
  endomap_natural_functor_conversion where
    map = map and map' = map'
  for
    sub_map :: "('a \<Rightarrow> 'a) \<Rightarrow> 'b \<Rightarrow> 'b" and
    sub_to_set :: "'b \<Rightarrow> 'a set" and
    sub_map' :: "('a' \<Rightarrow> 'a') \<Rightarrow> 'b' \<Rightarrow> 'b'" and
    sub_to_set' :: "'b' \<Rightarrow> 'a' set" and
    sub_map_to :: "('a \<Rightarrow> 'a') \<Rightarrow> 'b \<Rightarrow> 'b'" and
    sub_map_from :: "('a' \<Rightarrow> 'a) \<Rightarrow> 'b' \<Rightarrow> 'b" and
    map :: "('b \<Rightarrow> 'b) \<Rightarrow> 'c \<Rightarrow> 'c" and
    map' :: "('b' \<Rightarrow> 'b') \<Rightarrow> 'c' \<Rightarrow> 'c'"
begin

sublocale endomap_natural_functor_composition
  by unfold_locales

sublocale target: endomap_natural_functor_composition where
  sub_map = sub_map' and sub_to_set = sub_to_set' and map = map' and to_set = to_set'
  by unfold_locales

sublocale composition: endomap_natural_functor_conversion where
  map = composed_map and to_set = composed_to_set and
  map' = target.composed_map and to_set' = target.composed_to_set and
  map_to = "\<lambda>f. map_to (sub_map_to f)" and map_from = "\<lambda>f. map_from (sub_map_from f)"
  by
    unfold_locales
    (auto simp: comp_def
      intro!: map_to_cong0 map_from_cong0 sub.map_to_cong0 sub.map_from_cong0)

end

end
