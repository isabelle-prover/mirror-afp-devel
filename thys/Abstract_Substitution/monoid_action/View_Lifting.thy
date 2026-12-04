theory View_Lifting
  imports
    Natural_Functor
    View
begin

locale view_lifting_conversions =
  fixes
    map_to :: "'a \<Rightarrow> 'to \<Rightarrow> 'b" and
    map_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    to_arrow :: 'to and
    from_arrow :: 'from
begin

definition to :: "'a \<Rightarrow> 'b" where
  "to e \<equiv> map_to e to_arrow"

definition "from" :: "'b \<Rightarrow> 'a" where
  "from b \<equiv> map_from b from_arrow"

end

locale view_lifting =
  conditional_natural_functor_conversion where
    map = map and map' = map' and
    apply_to = apply_to and apply_from = apply_from and
    element_is_convertible = sub_is_viewable and
    is_convertible = is_viewable +
  sub: arrow_view where
    apply_to = apply_to and apply_from = apply_from and
    to = sub_to and "from" = sub_from and is_viewable = sub_is_viewable +
  view_lifting_conversions map_to map_from to_arrow from_arrow
  for
    map :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    map' :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" and
    apply_to :: "'sub \<Rightarrow> 'to \<Rightarrow> 'sub'" and
    apply_from :: "'sub' \<Rightarrow> 'from \<Rightarrow> 'sub" and
    sub_to :: "'sub \<Rightarrow> 'sub'" and
    sub_from :: "'sub' \<Rightarrow> 'sub" and
    sub_is_viewable :: "'sub \<Rightarrow> bool" and
    is_viewable :: "'a \<Rightarrow> bool"
begin

sublocale_ext arrow_view where to = to and "from" = "from"
  via conditional_right_monoid_action_conversion
proof unfold_locales
  fix b

  show "to (from b) = b"
    unfolding to_def from_def map_to_map_from
    by (simp add: elements.apply_comp_from_to sub.from_arrow_eq sub.to_arrow_eq)
next
  fix a
  assume "is_viewable a"

  then show "from (to a) = a"
    unfolding to_def from_def map_from_map_to_if
    by (simp add:
        is_convertible_to_set elements.apply_comp_to_from_if sub.from_arrow_eq sub.to_arrow_eq)
next
  fix b

  show "is_viewable (from b)"
    by (simp add: from_def is_convertible_map_from sub.from_arrow_eq sub.to_arrow_eq)
qed (auto simp: to_def from_def)

lemma to_set_from: "to_set (from b) = sub_from ` to_set' b"
  using from_def sub.from_arrow_eq to_set_map_from
  by presburger

lemma sub_from_is_viewable:
  assumes "sub \<in> to_set (from b)"
  shows "sub_is_viewable sub"
  using assms from_is_viewable is_convertible_to_set
  by blast

lemma sub_in_to_set': "sub \<in> to_set' b \<longleftrightarrow> sub_from sub \<in> to_set (from b)"
  unfolding to_set_from
  by (metis sub.inj_from inj_image_mem_iff)

end

end
