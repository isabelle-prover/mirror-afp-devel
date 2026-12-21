theory Endomap_Abstract_Substitution_Lifting
  imports Encoded_Abstract_Substitution_Lifting
begin


section \<open>Endomap substitution lifting\<close>

text \<open>Endomap functors are natural functors over functions, and substitutions are encoded as
  functions by currying. The endomap liftings are the encoded ones over function arrows.\<close>

locale_ext endomap_abstract_substitution_lifting =
  endomap_natural_functor +
  encoded_abstract_substitution_lifting where encode = "\<lambda>\<sigma> a. sub_subst a \<sigma>"
  via natural_functor

text \<open>The conversions of the grounding of an endomap lifting whose elements are grounded after the
  substitution and converted back regardless of it.\<close>

locale endomap_grounding_conversions =
  fixes
    map_to_ground :: "('sub \<Rightarrow> 'sub\<^sub>G) \<Rightarrow> 'expr \<Rightarrow> 'expr\<^sub>G" and
    map_from_ground :: "('sub\<^sub>G \<Rightarrow> 'sub) \<Rightarrow> 'expr\<^sub>G \<Rightarrow> 'expr" and
    sub_subst :: "'sub \<Rightarrow> 'subst \<Rightarrow> 'sub" and
    sub_to_ground :: "'sub \<Rightarrow> 'sub\<^sub>G" and
    sub_from_ground :: "'sub\<^sub>G \<Rightarrow> 'sub" and
    id_subst :: 'subst
begin

sublocale functor_conversion_encoding where
  map_to = "fun_map map_to_ground" and map_from = "fun_map map_from_ground" and
  encode_to = "\<lambda>\<sigma> a. sub_to_ground (sub_subst a \<sigma>)" and
  encode_from = "\<lambda>(\<sigma> :: 'subst) a. sub_from_ground a" .

sublocale view_lifting_conversions where
  map_to = encoded_map_to and map_from = encoded_map_from and
  to_arrow = id_subst and from_arrow = id_subst .

end

text \<open>The grounding of an endomap lifting: the conversions are endomaps too, and convert the
  ground expressions. A functor that converts unconditionally provides this, see
  @{locale endomap_natural_functor_conversion}.\<close>

locale endomap_grounding_lifting =
  endomap_abstract_substitution_lifting where to_set = to_set +
  ground: conditional_endomap_natural_functor_conversion where
    to_set = to_set and map' = ground_map and to_set' = ground_to_set and
    map_to = map_to_ground and map_from = map_from_ground and
    element_is_convertible = sub_is_ground and is_convertible = is_ground +
  sub: generic_grounding where
    subst = sub_subst and is_ground = sub_is_ground and
    to_ground = sub_to_ground and from_ground = sub_from_ground and
    subst_to_ground = sub_subst_to_ground and subst_from_ground = sub_subst_from_ground and
    ground_subst = sub_ground_subst
  for
    to_set :: "'expr \<Rightarrow> 'sub set" and
    ground_map and
    ground_to_set :: "'expr\<^sub>G \<Rightarrow> 'sub\<^sub>G set" and
    map_to_ground map_from_ground and
    sub_to_ground :: "'sub \<Rightarrow> 'sub\<^sub>G" and
    sub_from_ground sub_subst_to_ground sub_subst_from_ground sub_ground_subst
begin

sublocale_ext encoded_grounding_lifting where
  encode = "\<lambda>\<sigma> a. sub_subst a \<sigma>" and ground_encode = "\<lambda>\<sigma> a. sub_ground_subst a \<sigma>" and
  encode_to_ground = "\<lambda>\<sigma> a. sub_subst_to_ground a \<sigma>" and
  encode_from_ground = "\<lambda>\<sigma> a. sub_subst_from_ground a \<sigma>"
  via ground: conditional_natural_functor_conversion
  by unfold_locales

lemma to_ground_eq: "to_ground e = map_to_ground sub_to_ground e"
  unfolding to_ground_def ground.subst_to_def
  using sub.to_arrow_eq
  by presburger

lemma from_ground_eq: "from_ground e = map_from_ground sub_from_ground e"
  unfolding from_ground_def ground.subst_from_def
  using sub.from_arrow_eq
  by presburger

end

locale endomap_abstract_substitution_homomorphism_lifting =
  endomap_abstract_substitution_lifting +
  sub: abstract_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and subst' = sub_subst' and
    is_ground' = sub_is_ground' and embed = sub_embed +
  target: endomap_abstract_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and sub_subst = sub_subst' and
    sub_is_ground = sub_is_ground' and map = map' and to_set = to_set' +
  endomap_natural_functor_morphism where
    map = map and to_set = to_set and map' = map' and to_set' = to_set'
  for sub_subst' sub_is_ground' sub_embed map' to_set'
begin

definition embed where
  "embed \<equiv> map_to sub_embed"

sublocale encoded_natural_functor_homomorphism where
  comp = "(\<circ>>)" and id = id and "apply" = fun_apply and map = "fun_map map" and
  comp' = "(\<circ>>)" and id' = id and apply' = fun_apply and map' = "fun_map map'" and
  encoded_comp = comp_subst and encoded_id = id_subst and encoded_apply = sub_subst and
  encode = "\<lambda>\<sigma> a. sub_subst a \<sigma>" and encoded_comp' = comp_subst' and encoded_id' = id_subst' and
  encoded_apply' = sub_subst' and encode' = "\<lambda>\<sigma> a. sub_subst' a \<sigma>" and
  sub_embed = sub_embed and embed = embed
  unfolding embed_def
  by unfold_locales

sublocale abstract_substitution_homomorphism_lifting where
  subst = subst and subst' = target.subst and to_set' = to_set' and embed = embed
  by unfold_locales

end

end
