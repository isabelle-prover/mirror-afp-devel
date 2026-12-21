theory Natural_Bifunctor
  imports
    Monoid_Semidirect_Prod
    Natural_Functor
begin


section \<open>Natural bifunctors\<close>

locale natural_bifunctor =
  monoid_prod where
    first_comp = first_comp and
    second_comp = second_comp +
  elements: right_monoid_action_prod where
    first_comp = first_comp and first_apply = first_apply and
    second_comp = second_comp and second_apply = second_apply
  for
    first_comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    first_apply :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    second_comp :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    second_apply :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" +
  fixes
    bimap :: "'c \<Rightarrow> 'f \<Rightarrow> 'g \<Rightarrow> 'c" and
    first_to_set :: "'c \<Rightarrow> 'a set" and
    second_to_set :: "'c \<Rightarrow> 'b set"
  assumes
    bimap_comp:
      "\<And>c f g f' g'. bimap (bimap c f g) f' g' = bimap c (first_comp f f') (second_comp g g')" and
    bimap_id: "\<And>c. bimap c first_id second_id = c" and
    first_to_set_bimap:
      "\<And>c f g. first_to_set (bimap c f g) = (\<lambda>a. first_apply a f) ` first_to_set c" and
    second_to_set_bimap:
      "\<And>c f g. second_to_set (bimap c f g) = (\<lambda>b. second_apply b g) ` second_to_set c" and
    bimap_cong0:
      "\<And>c f g f' g'.
        (\<And>a. a \<in> first_to_set c \<Longrightarrow> first_apply a f = first_apply a f') \<Longrightarrow>
        (\<And>b. b \<in> second_to_set c \<Longrightarrow> second_apply b g = second_apply b g') \<Longrightarrow>
        bimap c f g = bimap c f' g'"
begin

definition map :: "'c \<Rightarrow> 'f \<times> 'g \<Rightarrow> 'c" where
  "map c a = bimap c (fst a) (snd a)"

definition to_set :: "'c \<Rightarrow> ('a + 'b) set" where
  "to_set c = Inl ` first_to_set c \<union> Inr ` second_to_set c"

sublocale natural_functor where
  comp = comp and id = id and "apply" = elements.apply and
  map = map and to_set = to_set
proof unfold_locales

  show "map c (comp f g) = map (map c f) g" for c f g
    unfolding map_def comp_def fst_conv snd_conv bimap_comp ..

  show "map c id = c" for c
    unfolding map_def id_def fst_conv snd_conv
    by (rule bimap_id)

  have map_sum_image: "map_sum f g ` (Inl ` A \<union> Inr ` B) = Inl ` f ` A \<union> Inr ` g ` B"
    for f :: "'a \<Rightarrow> 'a" and g :: "'b \<Rightarrow> 'b" and A B
    by force

  show "to_set (map c f) = (\<lambda>a. elements.apply a f) ` to_set c" for c f
    unfolding
      to_set_def map_def elements.apply_def elements.arrow_def fst_conv snd_conv const.simps
      first_to_set_bimap second_to_set_bimap map_sum_image ..

  show "map c f = map c g"
    if eq: "\<And>a. a \<in> to_set c \<Longrightarrow> elements.apply a f = elements.apply a g"
    for c f g
    unfolding map_def
    by
      (rule bimap_cong0)
      (use eq in \<open>fastforce simp: elements.apply_def elements.arrow_def to_set_def\<close>)+
qed

end

end
