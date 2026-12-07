theory Sorted_Typed_Substitution
  imports Typed_Substitution
begin


section \<open>Multi-Sorted Typed Substitutions\<close>

locale sorted_base_typed_substitution =
  sorted_substitution where
    vars = vars and all_vars = all_vars and apply_subst = apply_subst and
    base_sort = expr_sort +
  base_typed_substitution where
    vars = all_vars and apply_subst = apply_subst and welltyped = welltyped
  for
    vars :: "'sort \<Rightarrow> 'expr \<Rightarrow> 'v set" and
    all_vars and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>v\<close> 69) and
    welltyped :: "('v \<rightharpoonup> 'ty) \<Rightarrow> 'expr \<Rightarrow> 'ty \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)


subsection \<open>Updates\<close>

locale sorted_typed_subst_update =
  sorted_base_typed_substitution +
  sorted_subst_update where base_sort = expr_sort and vars = all_vars +
  typed_subst_update where vars = all_vars and is_valid_update = is_sorted_update


subsection \<open>Renaming apart\<close>

locale sorted_typed_renaming_apart =
  sorted_base_typed_substitution +
  sorted_renaming_apart where
    base_sort = expr_sort and base_subst = subst and base_is_ground = is_ground
begin

sublocale typed_renaming_apart where vars = all_vars
  by unfold_locales

lemma is_sorted_update_rename:
  assumes exists_nonground: exists_nonground and \<rho>: "is_renaming \<rho>"
  shows "is_sorted_update (rename \<rho> x) (x \<cdot>v \<sigma>)"
  using rename_sort[OF exists_nonground \<rho>] sort_apply_subst[OF exists_nonground]
  by simp

end


subsection \<open>Views on one sort\<close>

locale based_typed_substitution_sort_view =
  sorted_base_typed_substitution +
  based_substitution_all_vars_sort_view +
  fixes view_welltyped
  assumes view_welltyped_eq: "\<And>\<V> e \<tau>. view_welltyped \<V> e \<tau> \<longleftrightarrow> \<V> \<turnstile> from_view e : \<tau>"
begin

sublocale_ext view: based_typed_substitution where
  welltyped = view_welltyped and base_welltyped = welltyped
  via view: based_substitution_all_vars_view
  by unfold_locales (simp add: view_welltyped_eq)

end

end
