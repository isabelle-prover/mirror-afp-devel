theory Element_Lifting
  imports Endomap_Natural_Functor
begin


section \<open>Groundness and variables of expressions from their elements\<close>

text \<open>An expression is ground if all its elements are.\<close>

locale is_ground_lifting =
  fixes to_set :: "'a \<Rightarrow> 'sub set" and sub_is_ground :: "'sub \<Rightarrow> bool"
begin

definition is_ground where
  "is_ground e \<equiv> \<forall>sub \<in> to_set e. sub_is_ground sub"

end

text \<open>The variables of an expression are those of its elements.\<close>

locale vars_lifting =
  fixes
    to_set :: "'expr \<Rightarrow> 'sub set" and
    sub_vars :: "'sub \<Rightarrow> 'v set"
begin

definition vars :: "'expr \<Rightarrow> 'v set" where
  "vars e \<equiv> \<Union> (sub_vars ` to_set e)"

lemma to_set_subset_vars_subset:
  assumes "to_set e \<subseteq> to_set e'"
  shows "vars e \<subseteq> vars e'"
  using assms
  unfolding vars_def
  by blast

end

text \<open>A conversion of all expressions is in particular a conversion of the ground ones, whatever
  the groundness of the elements is. This way, a functor that converts unconditionally serves
  the liftings, whose conversions are stated for the ground expressions. \<open>BNF_Setup\<close> imports
  this theory, so that the automatic interpretations of the BNFs carry these conversions.\<close>

context natural_functor_conversion
begin

interpretation is_ground_lifting where sub_is_ground = sub_is_ground
  for sub_is_ground
  by unfold_locales

sublocale ground: conditional_natural_functor_conversion where
  element_is_convertible = sub_is_ground and is_convertible = "is_ground sub_is_ground"
  for sub_is_ground
  by
    unfold_locales
    (auto simp: is_ground_def elements.conversion_laws intro: map_to_cong0 map_from_cong0)

end

text \<open>The same for endomaps.\<close>

context endomap_natural_functor_conversion
begin

interpretation is_ground_lifting where sub_is_ground = sub_is_ground
  for sub_is_ground
  by unfold_locales

sublocale ground: conditional_endomap_natural_functor_conversion where
  element_is_convertible = sub_is_ground and is_convertible = "is_ground sub_is_ground"
  for sub_is_ground
  by unfold_locales

end

end
