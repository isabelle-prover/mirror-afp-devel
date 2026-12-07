theory Variable_Substitution_Lifting
  imports
    Abstract_Substitution_Lifting
    Variable_Substitution
begin

locale is_renaming_imp_lifting =
  abstract_substitution_lifting +
  sub: is_renaming_imp where is_ground = sub_is_ground and subst = sub_subst
begin

sublocale is_renaming_imp where is_ground = is_ground
  using sub.is_renaming_imp is_ground_def
  by unfold_locales auto

end

locale subst_ext_lifting =
  abstract_substitution_lifting +
  sub: subst_ext where is_ground = sub_is_ground and subst = sub_subst
begin

sublocale subst_ext where is_ground = is_ground
  using sub.subst_ext is_ground_def
  by unfold_locales auto

end

end
