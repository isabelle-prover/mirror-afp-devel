theory Single_Sorted_Superposition
  imports Superposition_Generalization
begin


section \<open>Superposition on single-sorted terms\<close>

text \<open>Single-sorted terms are their own base: they view themselves through the identity, the
  substitution of the terms is the one of the base, and every update is sorted. An instance binds
  the other operations of the view to the names of its term package.\<close>

locale single_sorted_superposition_clause =
  superposition_clause_generalization where
    subst = base_subst and from_view = id and to_view = id and
    is_viewable = "single_sort_viewable the_sort" and
    is_valid_update = "single_sort_update the_sort"
  for the_sort

locale single_sorted_superposition_calculus =
  superposition_calculus_select_by where
    subst = base_subst and from_view = id and to_view = id and
    is_viewable = "single_sort_viewable the_sort" and
    is_valid_update = "single_sort_update the_sort"
  for the_sort

end
