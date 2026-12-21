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


subsection \<open>Homomorphisms\<close>

text \<open>A homomorphism of two encoded natural functors is one of their encoded forms.\<close>

locale encoded_natural_functor_homomorphism =
  natural_functor_homomorphism +
  encoded_natural_functor +
  target: encoded_natural_functor where
    comp = comp' and id = id' and "apply" = apply' and map = map' and to_set = to_set' and
    encoded_comp = encoded_comp' and encoded_id = encoded_id' and
    encoded_apply = encoded_apply' and encode = encode'
  for encoded_comp' encoded_id' encoded_apply' encode'
begin

sublocale encoded: natural_functor_homomorphism where
  comp = encoded_comp and id = encoded_id and "apply" = encoded_apply and map = encoded_map and
  comp' = encoded_comp' and id' = encoded_id' and apply' = encoded_apply' and
  map' = target.encoded_map
proof unfold_locales

  show "to_set' (embed c) = sub_embed ` to_set c" for c
    by (rule to_set'_embed)
next

  show "embed (encoded_map c f) = target.encoded_map (embed c) g"
    if "\<And>a. a \<in> to_set c \<Longrightarrow> sub_embed (encoded_apply a f) = encoded_apply' (sub_embed a) g"
    for c f g
    unfolding encoded_map_def target.encoded_map_def
    using that
    by (intro embed_map)
      (simp add: encoded.elements.apply_encode target.encoded.elements.apply_encode)
qed

end


subsection \<open>Conversions\<close>

locale conditional_encoded_natural_functor_conversion =
  conditional_natural_functor_conversion +
  encoded_natural_functor +
  target: encoded_natural_functor where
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
  map = encoded_map and map' = target.encoded_map and map_to = encoded_map_to and
  map_from = encoded_map_from
  via
    encoded.elements: conditional_right_monoid_action_conversion \<mapsto>
      elements: conditional_right_monoid_action_conversion
  by
    unfold_locales
    (auto
      simp: is_convertible_map_from target.encoded.elements.apply_encode
      target.encoded_map_def encoded.elements.apply_encode encoded_map_def
      is_convertible_to_set encoded_map_to_def to.apply_encode encoded_map_from_def
      from.apply_encode
      elements.apply_comp_to_from_if elements.apply_comp_from_to elements.apply_comp_a_to_if
      elements.apply_comp_to_b_if elements.apply_comp_b_from elements.apply_comp_from_a
      encoded.elements.apply_comp_to_from_if encoded.elements.apply_comp_from_to
      encoded.elements.apply_comp_a_to_if encoded.elements.apply_comp_to_b_if
      encoded.elements.apply_comp_b_from encoded.elements.apply_comp_from_a
      intro!: map_cong0 map_to_cong0 map_from_cong0 target.map_cong0)

end

end
