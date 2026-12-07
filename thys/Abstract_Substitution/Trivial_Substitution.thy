theory Trivial_Substitution
  imports Sorted_Substitution
begin

definition trivial_comp_subst where
  "trivial_comp_subst _ _ = ()"

definition trivial_id_subst where
  "trivial_id_subst = ()"

global_interpretation unit: abstract_substitution_monoid where
  comp_subst = trivial_comp_subst and id_subst = trivial_id_subst
  by unfold_locales auto

locale_ext all_substitution_properties =
  base_substitution +
  subst_update +
  grounding +
  finite_vars +
  infinite_variables +
  renaming_variables +
  exists_ground +
  exists_ground_subst +
  range_vars_subset_if_is_imgu +
  exists_imgu +
  create_renaming +
  subst_eq +
  subst_ext +
  subst_reflects_variables +
  variables_in_base_imgu +
  is_grounding_if_vars_grounded +
  subst_update_eq +
  vars_subst +
  vars_subst_update
  via base_substitution

definition trivial_apply_subst where
  "trivial_apply_subst _ _ \<equiv> undefined"

definition trivial_subst where
  [simp]: "trivial_subst expr _ \<equiv> expr"

definition trivial_vars where
  [simp]: "trivial_vars _ \<equiv> {}"

definition trivial_is_ground where
  [simp]: "trivial_is_ground _ \<equiv> True"

definition trivial_subst_update where
  "trivial_subst_update \<sigma> _ _ \<equiv> \<sigma>"

abbreviation (input) trivial_subst_of where
  "trivial_subst_of \<equiv> trivial_subst_update trivial_id_subst"

text \<open>Every substitution monoid acts on expressions without variables by doing nothing. This is a
  locale of its own rather than a sublocale of @{locale abstract_substitution_monoid}: as a
  sublocale, its instances would be registered for every interpretation of the monoid.

  The expressions and variables of the trivial substitution are not determined by the monoid.
  Their type variables get names of their own, so that an interpretation of the monoid does not
  identify them with type variables of its own instance that happen to have the same names.\<close>

locale trivial_substitution = abstract_substitution_monoid
begin

sublocale trivial: base_substitution where
  vars = "trivial_vars :: 'trivial_expr \<Rightarrow> 'trivial_var set" and
  apply_subst = trivial_apply_subst and subst = trivial_subst and is_ground = trivial_is_ground
  by unfold_locales (auto simp: trivial_apply_subst_def)

sublocale_ext trivial: all_substitution_properties where
  vars = "trivial_vars :: 'trivial_expr \<Rightarrow> 'trivial_var set" and
  subst_update = trivial_subst_update and to_ground = id and from_ground = id
  via trivial: base_substitution
  by
    unfold_locales
    (auto simp: trivial.is_ground_subst_def trivial.range_vars_def trivial.subst_domain_def)

declare
  trivial.from_eq [simp del]
  trivial.to_eq [simp del]
  trivial.to_from [simp del]
  trivial.from_to [simp del]
  trivial.from_is_viewable [simp del]

end

global_interpretation unit: trivial_substitution where
  comp_subst = trivial_comp_subst and id_subst = trivial_id_subst
  by unfold_locales

end
