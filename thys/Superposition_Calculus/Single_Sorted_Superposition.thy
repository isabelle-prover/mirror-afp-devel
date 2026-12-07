theory Single_Sorted_Superposition
  imports Superposition_Generalization
begin


section \<open>Superposition on single-sorted terms\<close>

text \<open>Single-sorted terms are their own base: they view themselves through the identity, the
  substitution of the terms is the one of the base, and every update is sorted. An instance binds
  the other operations of the view to the names of its term package.\<close>

locale_ext single_sorted_superposition_clause =
  superposition_clause_generalization where
    subst = base_subst and is_valid_update = "single_sort_update the_sort"
  for the_sort
  via registered single_sorted: view \<mapsto> term.base.view: view

locale_ext single_sorted_superposition_calculus =
  superposition_calculus_select_by where
    subst = base_subst and is_valid_update = "single_sort_update the_sort"
  for the_sort
  via registered single_sorted: view \<mapsto> term.base.view: view

end
