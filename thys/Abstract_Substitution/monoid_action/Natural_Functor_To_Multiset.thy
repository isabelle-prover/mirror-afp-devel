theory Natural_Functor_To_Multiset
  imports
    Multiset_Extra
    Natural_Magma_Functor
    BNF_Setup
begin


section \<open>Natural functors to multisets\<close>

text \<open>A natural functor whose elements are also counted: the multiset of the elements of a
  container has the container's set of elements and is mapped along with it.\<close>

locale natural_functor_to_multiset = natural_functor where to_set = to_set
  for
    to_mset :: "'b \<Rightarrow> 'a multiset" and
    to_set :: "'b \<Rightarrow> 'a set" +
  assumes
    to_mset_to_set: "\<And>b. set_mset (to_mset b) = to_set b" and
    to_mset_map: "\<And>b f. to_mset (map b f) = image_mset (\<lambda>a. apply a f) (to_mset b)"

locale conditional_natural_functor_conversion_to_multiset =
  natural_functor_to_multiset where to_set = to_set +
  functor': natural_functor_to_multiset where
    comp = comp' and id = id' and "apply" = apply' and map = map' and
    to_set = to_set' and to_mset = to_mset' +
  conditional_natural_functor_conversion where
    to_set = to_set and to_set' = to_set' and map_to = map_to and map_from = map_from
  for
    to_set :: "'c \<Rightarrow> 'a set" and
    to_mset' :: "'d \<Rightarrow> 'b multiset" and
    to_set' :: "'d \<Rightarrow> 'b set" and
    map_to :: "'c \<Rightarrow> 'to \<Rightarrow> 'd" and
    map_from :: "'d \<Rightarrow> 'from \<Rightarrow> 'c" +
  assumes
    to_mset'_map_to:
      "\<And>c t. to_mset' (map_to c t) = image_mset (\<lambda>a. apply_to a t) (to_mset c)" and
    to_mset_map_from:
      "\<And>d f. to_mset (map_from d f) = image_mset (\<lambda>b. apply_from b f) (to_mset' d)"

locale natural_functor_conversion_to_multiset =
  conditional_natural_functor_conversion_to_multiset where
    is_convertible = "\<lambda>_. True" and element_is_convertible = "\<lambda>_. True"
begin

sublocale natural_functor_conversion
  by unfold_locales

end


subsection \<open>Multisets\<close>

global_interpretation multiset_functor: natural_magma_with_empty where
  to_set = set_mset and plus = "(+)" and wrap = "\<lambda>l. {#l#}" and add = add_mset and empty = "{#}"
  by unfold_locales simp_all

global_interpretation multiset_functor: natural_magma_functor where
  map = "fun_map image_mset" and to_set = set_mset and plus = "(+)" and wrap = "\<lambda>l. {#l#}" and
  add = add_mset and comp = "(\<circ>>)" and id = id and "apply" = fun_apply
  by unfold_locales (simp_all add: multiset.map_comp cong: image_mset_cong)

global_interpretation id_natural_functor_multiset: natural_functor_to_multiset where
  comp = "(\<circ>>)" and id = id and "apply" = fun_apply and
  map = "fun_map image_mset" and to_set = set_mset and to_mset = "\<lambda>x. x"
  by unfold_locales (simp_all add: multiset.map_comp cong: image_mset_cong)

global_interpretation id_natural_functor_multiset: natural_functor_conversion_to_multiset where
  comp = "(\<circ>>)" and comp_to_from = "(\<circ>>)" and comp_from_to = "(\<circ>>)" and comp' = "(\<circ>>)" and
  comp_a_to = "(\<circ>>)" and comp_to_b = "(\<circ>>)" and comp_b_from = "(\<circ>>)" and
  comp_from_a = "(\<circ>>)" and id = id and id' = id and
  "apply" = fun_apply and apply_from = fun_apply and apply_to = fun_apply and apply' = fun_apply and
  map = "fun_map image_mset" and map' = "fun_map image_mset" and
  map_to = "fun_map image_mset" and map_from = "fun_map image_mset" and
  to_set = set_mset and to_set' = set_mset and
  to_mset = "\<lambda>x. x" and to_mset' = "\<lambda>x. x"
  by unfold_locales (simp_all add: multiset.map_comp cong: image_mset_cong)

natural_functor_interpretations multiset


subsection \<open>Composition\<close>

locale natural_functor_to_multiset_composition =
  natural_functor_composition +
  sub: natural_functor_to_multiset where
    map = sub_map and to_set = sub_to_set and to_mset = sub_to_mset +
  natural_functor_to_multiset where
    "apply" = sub_map and map = map and to_set = to_set
  for sub_to_mset
begin

abbreviation composed_to_mset where
  "composed_to_mset c \<equiv> \<Sum>\<^sub># (image_mset sub_to_mset (to_mset c))"

sublocale composition: natural_functor_to_multiset where
  to_set = composed_to_set and to_mset = composed_to_mset
proof unfold_locales
  fix c

  show "set_mset (composed_to_mset c) = composed_to_set c"
    by (auto simp: sub.to_mset_to_set to_mset_to_set[symmetric])
next
  fix c f

  show "composed_to_mset (map c f) = image_mset (\<lambda>a. apply a f) (composed_to_mset c)"
    by (simp add: to_mset_map sub.to_mset_map image_mset_sum_mset multiset.map_comp comp_def)
qed

end

locale conditional_natural_functor_conversion_to_multiset_composition =
  conditional_natural_functor_conversion_composition +
  sub: conditional_natural_functor_conversion_to_multiset where
    map = sub_map and to_set = sub_to_set and to_mset = sub_to_mset and
    map' = sub_map' and to_set' = sub_to_set' and to_mset' = sub_to_mset' and
    map_to = sub_map_to and map_from = sub_map_from and
    element_is_convertible = sub_element_is_convertible and
    is_convertible = sub_is_convertible +
  conditional_natural_functor_conversion_to_multiset where
    "apply" = sub_map and apply' = sub_map' and
    apply_to = sub_map_to and apply_from = sub_map_from and
    map = map and to_set = to_set and
    map' = map' and to_set' = to_set' and
    map_to = map_to and map_from = map_from and
    element_is_convertible = sub_is_convertible
  for sub_to_mset sub_to_mset'
begin

sublocale natural_functor_to_multiset_composition
  by unfold_locales

sublocale_ext functor': natural_functor_to_multiset_composition where
  sub_to_mset = sub_to_mset' and to_mset = to_mset'
  via functor': natural_functor_composition
  by unfold_locales

sublocale_ext composition: conditional_natural_functor_conversion_to_multiset where
  to_mset = composed_to_mset and to_mset' = functor'.composed_to_mset
  via composition: conditional_natural_functor_conversion
  by
    unfold_locales
    (simp_all add:
      to_mset'_map_to to_mset_map_from sub.to_mset'_map_to sub.to_mset_map_from
      image_mset_sum_mset multiset.map_comp comp_def)

end

end
