theory Encoded_Abstract_Substitution_Lifting
  imports
    Abstract_Substitution_Lifting
    Monoid_Action.Encoded_Natural_Functor
begin


section \<open>Encoded substitution lifting\<close>

subsection\<open>Renamings for substitution setting\<close>

locale encoded_subst_lifting =
  encoded_natural_functor where
    encoded_comp = comp_subst and encoded_id = id_subst and encoded_apply = sub_subst
  for id_subst comp_subst sub_subst
begin

abbreviation subst where
  "subst \<equiv> encoded_map"

named_notation subst: subst

lemmas subst_def = encoded_map_def

end

context encoded_natural_functor
begin

lemmas lifted_natural_functor = encoded.natural_functor_axioms

end

declare encoded_natural_functor.lifted_natural_functor [locale_witness]

locale encoded_subst_conversion_lifting =
  conditional_encoded_natural_functor_conversion where
    encoded_comp = comp_subst and encoded_comp' = comp_subst and
    encoded_comp_to_from = comp_subst and encoded_comp_from_to = comp_subst and
    encoded_comp_a_to = comp_subst and encoded_comp_to_b = comp_subst and
    encoded_comp_b_from = comp_subst and encoded_comp_from_a = comp_subst and
    encoded_id = id_subst and encoded_id' = id_subst and
    encoded_apply = sub_subst and encoded_apply' = sub_subst' and
    encoded_apply_to = sub_subst_to and encoded_apply_from = sub_subst_from
  for
    id_subst comp_subst
    sub_subst sub_subst' sub_subst_to sub_subst_from
begin

sublocale encoded_subst_lifting
  by unfold_locales

abbreviation subst' where
  "subst' \<equiv> functor'.encoded_map"

lemmas subst'_def = functor'.encoded_map_def

abbreviation subst_to where
  "subst_to \<equiv> encoded_map_to"

lemmas subst_to_def = encoded_map_to_def

abbreviation subst_from where
  "subst_from \<equiv> encoded_map_from"

lemmas subst_from_def = encoded_map_from_def

end

subsection\<open>Encoded Abstract Substitution Liftings\<close>

locale encoded_abstract_substitution_lifting =
  encoded_subst_lifting where comp_subst = comp_subst and sub_subst = sub_subst +
  sub: abstract_substitution where subst = sub_subst and is_ground = sub_is_ground +
  nonempty_to_set where to_set = to_set
  for
    sub_subst :: "'sub \<Rightarrow> 'subst \<Rightarrow> 'sub" (infixl \<open>\<cdot>\<^sub>s\<close> 69) and
    sub_is_ground :: "'sub \<Rightarrow> bool"
begin

sublocale abstract_substitution_lifting where subst = subst
  by unfold_locales

end

locale encoded_grounding_lifting =
  encoded_abstract_substitution_lifting where to_set = to_set +
  sub: generic_grounding where
    subst = sub_subst and is_ground = sub_is_ground and
    to_ground = sub_to_ground and from_ground = sub_from_ground and
    subst_to_ground = sub_subst_to_ground and subst_from_ground = sub_subst_from_ground and
    ground_subst = sub_ground_subst +
  ground: encoded_subst_conversion_lifting where
    comp_subst = comp_subst and
    sub_subst = sub_subst and sub_subst' = sub_ground_subst and
    element_is_convertible = sub_is_ground and is_convertible = is_ground and
    sub_subst_to = sub_subst_to_ground and sub_subst_from = sub_subst_from_ground and
    to_set' = ground_to_set and map' = ground_map and
    map_to = map_to_ground and map_from = map_from_ground and
    comp' = ground_comp and id' = ground_id and
    apply' = ground_apply and encode' = ground_encode and
    apply_to = apply_to_ground and apply_from = apply_from_ground and
    comp_to_from = comp_to_from_ground and
    comp_from_to = comp_from_to_ground and
    comp_a_to = comp_a_to_ground and comp_to_b = comp_to_b_ground and
    comp_b_from = comp_b_from_ground and
    comp_from_a = comp_from_a_ground and
    encode_to = encode_to_ground and encode_from = encode_from_ground
  for
    sub_to_ground sub_from_ground ground_to_set ground_map map_to_ground map_from_ground
    sub_subst_to_ground sub_subst_from_ground sub_ground_subst
    ground_comp ground_id ground_apply ground_encode
    apply_to_ground apply_from_ground
    comp_to_from_ground comp_from_to_ground comp_a_to_ground
    comp_to_b_ground comp_b_from_ground comp_from_a_ground
    encode_to_ground encode_from_ground
begin

sublocale_ext grounding_lifting
  via ground.encoded: conditional_natural_functor_conversion
  by unfold_locales

end

end
