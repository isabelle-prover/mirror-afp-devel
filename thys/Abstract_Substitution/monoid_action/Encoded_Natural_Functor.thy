theory Encoded_Natural_Functor
  imports
    Encoded_Monoid_Action
    Natural_Functor
begin

locale functor_encoding =
  fixes
    map :: "'a \<Rightarrow> 'g \<Rightarrow> 'a" and
    encode :: "'f \<Rightarrow> 'g"
begin

definition encoded_map where
  "encoded_map a f \<equiv> map a (encode f)"

end

locale encoded_natural_functor =
  natural_functor +
  encoded.elements: right_monoid_action_encoding
begin

sublocale functor_encoding
  by unfold_locales

sublocale encoded: natural_functor where
  comp = encoded_comp and id = encoded_id and "apply" = encoded_apply and map = encoded_map
proof unfold_locales
  fix a f g

  show "encoded_map a (encoded_comp f g) = encoded_map (encoded_map a f) g"
  unfolding encoded_map_def
  using
    elements.action_compatibility encoded.elements.apply_encode
    encoded.elements.action_compatibility map_cong0
    action_compatibility
  by metis
qed (auto simp: encoded_map_def encoded.elements.apply_encode intro: map_cong0)

end

locale functor_conversion_encoding =
  fixes
    map_to :: "'a \<Rightarrow> 'to' \<Rightarrow> 'b" and
    map_from :: "'b \<Rightarrow> 'from' \<Rightarrow> 'a" and
    encode_to :: "'to \<Rightarrow> 'to'" and
    encode_from :: "'from \<Rightarrow> 'from'"
begin

definition encoded_map_to where
  "encoded_map_to c t \<equiv> map_to c (encode_to t)"

definition encoded_map_from where
  "encoded_map_from d f \<equiv> map_from d (encode_from f)"

end

locale conditional_encoded_natural_functor_conversion =
  conditional_natural_functor_conversion +
  encoded_natural_functor +
  functor': encoded_natural_functor where
    comp = comp' and id = id' and "apply" = apply' and
    map = map' and to_set = to_set' and
    encoded_comp = encoded_comp' and encoded_id = encoded_id' and
    encoded_apply = encoded_apply' and encode = encode' +
  conversion_encoding +
  encoded.elements: conditional_right_monoid_action_conversion where
    is_convertible = element_is_convertible and
    "apply" = encoded_apply and apply' = encoded_apply' and
    apply_to = encoded_apply_to and apply_from = encoded_apply_from and
    comp = encoded_comp and comp' = encoded_comp' and
    id = encoded_id and id' = encoded_id' and
    comp_to_from = encoded_comp_to_from and
    comp_from_to = encoded_comp_from_to and
    comp_a_to = encoded_comp_a_to and
    comp_to_b = encoded_comp_to_b and
    comp_b_from = encoded_comp_b_from and
    comp_from_a = encoded_comp_from_a +
  functor_conversion_encoding
  for
    encoded_comp' encoded_id' encoded_apply' encode'
    encoded_comp_to_from encoded_comp_from_to encoded_comp_a_to encoded_comp_to_b
    encoded_comp_b_from encoded_comp_from_a
begin

sublocale_ext encoded: conditional_natural_functor_conversion where
  map = encoded_map and map' = functor'.encoded_map and map_to = encoded_map_to and
  map_from = encoded_map_from
  via
    encoded.elements: conditional_right_monoid_action_conversion \<mapsto>
      elements: conditional_right_monoid_action_conversion
  by
    unfold_locales
    (auto
      simp: is_convertible_map_from functor'.encoded.elements.apply_encode
      functor'.encoded_map_def encoded.elements.apply_encode encoded_map_def
      is_convertible_to_set encoded_map_to_def to.apply_encode encoded_map_from_def
      from.apply_encode
      elements.apply_comp_to_from_if elements.apply_comp_from_to elements.apply_comp_a_to_if
      elements.apply_comp_to_b_if elements.apply_comp_b_from elements.apply_comp_from_a
      encoded.elements.apply_comp_to_from_if encoded.elements.apply_comp_from_to
      encoded.elements.apply_comp_a_to_if encoded.elements.apply_comp_to_b_if
      encoded.elements.apply_comp_b_from encoded.elements.apply_comp_from_a
      intro!: map_cong0 map_to_cong0 map_from_cong0 functor'.map_cong0)

end

locale encoded_natural_functor_conversion =
  conditional_encoded_natural_functor_conversion where
    is_convertible = "\<lambda>_. True" and element_is_convertible = "\<lambda>_. True"
begin

sublocale natural_functor_conversion
  by unfold_locales

sublocale_ext encoded: natural_functor_conversion
  via encoded: conditional_natural_functor_conversion
  by unfold_locales

end

text \<open>Composition of encodings: when the arrows of a functor lift the arrows of the functor of
  its elements, then the lifted encoding encodes the encoded map of the elements. This is the
  encoding part of the composition of encoded functors, without any assumption on the functor of
  the elements.\<close>

locale encoding_composition =
  sub: functor_encoding where map = sub_map and encode = sub_encode +
  sub: action_encoding where encoded_apply = sub_map and "apply" = "apply" and encode = lift
  for
    sub_map :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    sub_encode :: "'s \<Rightarrow> 'f" and
    "apply" :: "'a \<Rightarrow> 'g \<Rightarrow> 'a" and
    lift :: "'f \<Rightarrow> 'g"
begin

sublocale action_encoding where
  encoded_apply = sub.encoded_map and "apply" = "apply" and encode = "\<lambda>s. lift (sub_encode s)"
  by unfold_locales (simp add: sub.encoded_map_def sub.apply_encode)

end

locale conversion_encoding_composition =
  sub: functor_conversion_encoding where
    map_to = sub_map_to and map_from = sub_map_from and
    encode_to = sub_encode_to and encode_from = sub_encode_from +
  sub: conversion_encoding where
    encoded_apply_to = sub_map_to and apply_to = apply_to and encode_to = lift_to and
    encoded_apply_from = sub_map_from and apply_from = apply_from and encode_from = lift_from
  for
    sub_map_to :: "'a \<Rightarrow> 'to \<Rightarrow> 'b" and
    sub_map_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    sub_encode_to :: "'s \<Rightarrow> 'to" and
    sub_encode_from :: "'s \<Rightarrow> 'from" and
    apply_to :: "'a \<Rightarrow> 'to' \<Rightarrow> 'b" and
    apply_from :: "'b \<Rightarrow> 'from' \<Rightarrow> 'a" and
    lift_to :: "'to \<Rightarrow> 'to'" and
    lift_from :: "'from \<Rightarrow> 'from'"
begin

sublocale conversion_encoding where
  encoded_apply_to = sub.encoded_map_to and
  encode_to = "\<lambda>s. lift_to (sub_encode_to s)" and
  encoded_apply_from = sub.encoded_map_from and
  encode_from = "\<lambda>s. lift_from (sub_encode_from s)"
  by
    unfold_locales
    (auto simp: sub.encoded_map_to_def sub.encoded_map_from_def sub.to.apply_encode
      sub.from.apply_encode)

end

end
