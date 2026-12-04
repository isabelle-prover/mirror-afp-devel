theory Two_Sorted_View
  imports
    Sorted_View
    Bipointed
begin

context bipointed
begin

sublocale right_view: sort_view where
  to = projr and "from" = Inr and sort = sort and view_sort = second
proof unfold_locales
  fix a :: "'b + 'c"

  show "sort a = second \<Longrightarrow> Inr (projr a) = a"
    by (cases a) (auto simp: first_neq_second)
qed auto

sublocale left_view: sort_view where
  to = projl and "from" = Inl and sort = sort and view_sort = first
proof unfold_locales
  fix a :: "'b + 'c"

  show "sort a = first \<Longrightarrow> Inl (projl a) = a"
    using first_neq_second
    by (cases a) auto
qed auto

end

end
