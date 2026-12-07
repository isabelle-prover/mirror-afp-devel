theory Sorted_View
  imports
    View
    Const_Function
    Locale_Ext
    Locale_Witness
begin

locale is_view_sort =
  fixes sort :: "'a \<Rightarrow> 'sort" and view_sort :: 'sort
begin

abbreviation is_view_sort where
  "is_view_sort a \<equiv> sort a = view_sort"

end

locale sort_view =
  is_view_sort +
  view where is_viewable = is_view_sort

locale pullback_sort =
  fixes
    "from" :: "'b \<Rightarrow> 'a" and
    sort :: "'a \<Rightarrow> 'sort" and
    sort' :: "'b \<Rightarrow> 'sort"
  assumes
    sort'_eq: "\<And>b. sort' b = sort (from b)" and
    range_sort: "range sort = range sort'"

global_interpretation const_pullback_sort: pullback_sort where
  sort = "const the_sort" and sort' = "const the_sort"
  for "from" and the_sort :: 'sort
    by unfold_locales auto

locale sorted_view =
  view +
  pullback_sort
begin

lemma is_viewable_sort': "\<And>a. is_viewable a \<Longrightarrow> sort a \<in> range sort'"
  using sort'_eq is_viewable_iff_in_range_from
  by auto

end

text \<open>With a single sort, every element has the view sort. Instances of the single-sorted identity
  views state their viewability with this abbreviation.\<close>

abbreviation single_sort_viewable :: "'sort \<Rightarrow> 'a \<Rightarrow> bool" where
  "single_sort_viewable the_sort a \<equiv> const the_sort a = the_sort"

global_interpretation single_sorted: sort_view where
  sort = "const the_sort" and view_sort = the_sort and
  to = id and "from" = id
  for the_sort :: 'sort
  by unfold_locales auto

declare
  single_sorted.from_eq [simp del]
  single_sorted.to_eq [simp del]
  single_sorted.from_is_viewable [simp del]

context view
begin

interpretation single_sorted: sorted_view where
  sort = "const the_sort" and sort' = "const the_sort" for the_sort :: 'sort
  by unfold_locales simp_all

lemmas sorted_view_const = single_sorted.sorted_view_axioms

end

declare view.sorted_view_const [locale_witness]

locale sort_view_conversion =
  sort_view where
  to = to_sort and "from" = from_sort and sort = sort +

  sorted: sorted_view where
  to = sorted_to and "from" = sorted_from and
  is_viewable = sorted_is_viewable and sort = sort +

  sort: view where
  to = sort_to and "from" = sort_from and is_viewable = "\<lambda>a. sorted_is_viewable (from_sort a)"
  for
    sort :: "'a \<Rightarrow> 'sort" and
    to_sort :: "'a \<Rightarrow> 'a_sort" and
    from_sort :: "'a_sort \<Rightarrow> 'a" and

  sorted_to :: "'a \<Rightarrow> 'b" and
  sorted_from :: "'b \<Rightarrow> 'a" and
  sorted_is_viewable :: "'a \<Rightarrow> bool" and

  sort_to :: "'a_sort \<Rightarrow> 'b_sort" and
  sort_from :: "'b_sort \<Rightarrow> 'a_sort"
begin

abbreviation sort_is_viewable where
  "sort_is_viewable a \<equiv> sorted_is_viewable (from_sort a)"

abbreviation sorted_is_viewable' :: "'b \<Rightarrow> bool" where
  "sorted_is_viewable' b \<equiv> sort' b = view_sort"

sublocale_ext view_conversion where is_convertible' = sorted_is_viewable'
  via view, sort: view \<mapsto> conversion: view, sorted: view \<mapsto> view': view
  by unfold_locales (auto simp: sorted.sort'_eq)

abbreviation to_sort' :: "'b \<Rightarrow> 'b_sort" where
  "to_sort' \<equiv> convert_to'"

abbreviation from_sort' :: "'b_sort \<Rightarrow> 'b" where
  "from_sort' \<equiv> convert_from'"

sublocale sort': sort_view where
  to = to_sort' and "from" = from_sort' and sort = sort'
  by unfold_locales

end

end
