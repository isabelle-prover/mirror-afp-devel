theory Levelled_View
  imports Sorted_View
begin


section \<open>Levelled pairs\<close>

text \<open>A family of carriers, one for each level, whose carriers have the same elements is represented
  by the pairs of a level and an element. The pairs are sorted by their levels, and the elements are
  the view on each level. A family of endomaps, one for each level, is a function from the levels to
  the endomaps; it acts on a pair by the endomap of its level and keeps the level. This is the
  level-indexed counterpart of the two sorts of a sum (\<open>Two_Sorted_View\<close>) and of the pairs of
  functions of \<open>endomap_natural_bifunctor\<close>, which act on the sum of two carriers.\<close>

definition level :: "'l \<times> 'a \<Rightarrow> 'l" where
  "level e = fst e"

lemma level_Pair [simp]: "level (l, a) = l"
  by (simp add: level_def)

lemma infinite_level:
  assumes "infinite (UNIV :: 'a set)"
  shows "infinite {e :: 'l \<times> 'a. level e = l}"
proof -

  have "range (Pair l :: 'a \<Rightarrow> 'l \<times> 'a) \<subseteq> {e. level e = l}"
    by auto

  moreover have "infinite (range (Pair l :: 'a \<Rightarrow> 'l \<times> 'a))"
    using assms
    by (simp add: finite_image_iff inj_on_def)

  ultimately show ?thesis
    using infinite_super
    by blast
qed

global_interpretation level_view: sort_view where
  to = snd and "from" = "Pair l" and sort = level and view_sort = l
  for l
  by unfold_locales (auto simp: level_def)

lemmas map_Pair_eq_map_Pair [simp] = inj_map_eq_map[OF level_view.inj_from]

definition lapply_arrow :: "'l \<times> 'a \<Rightarrow> ('l \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'l \<times> 'a" where
  "lapply_arrow e f = (level e, f (level e) (snd e))"

definition lid_arrow :: "'l \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lid_arrow l = id"

definition lcomp_arrow :: "('l \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('l \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'l \<Rightarrow> 'a \<Rightarrow> 'a" where
  "lcomp_arrow f g l = g l \<circ> f l"

lemma lapply_arrow_Pair [simp]: "lapply_arrow (l, a) f = (l, f l a)"
  by (simp add: lapply_arrow_def)

lemma level_lapply_arrow [simp]: "level (lapply_arrow e f) = level e"
  by (simp add: lapply_arrow_def)

global_interpretation level_endomap: right_monoid_action lcomp_arrow lid_arrow lapply_arrow
  by
    unfold_locales
    (simp_all add: lcomp_arrow_def lid_arrow_def lapply_arrow_def level_def fun_eq_iff)

end
