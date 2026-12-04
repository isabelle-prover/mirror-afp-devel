theory Sorted_Abstract_Substitution
  imports
    Abstract_Substitution
    Monoid_Action.Sorted_View
    Monoid_Action.Sorted_Monoid_Action
begin


section \<open>Multi-Sorted Abstract Substitutions\<close>

locale sorted_abstract_substitution =
  abstract_substitution where subst = subst +
  sorted_right_monoid_action where
    comp = comp_subst and id = id_subst and "apply" = subst and sort = expr_sort
  for
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    expr_sort :: "'expr \<Rightarrow> 'sort"
begin

lemmas sort_subst = sort_apply

end

locale generic_abstract_substitution_sort_view =
  sorted_abstract_substitution where expr_sort = expr_sort +
  view: sort_view where
    to = "to_view :: 'exprs \<Rightarrow> 'expr" and "from" = from_view and view_sort = view_sort and
    sort = expr_sort +
  generic_abstract_substitution_view where is_viewable = view.is_view_sort
  for
    view_sort :: 'sort and
    expr_sort :: "'exprs \<Rightarrow> 'sort"
begin

lemma expr_sort_from_view_subst [simp]: "expr_sort (from_view e \<cdot> \<sigma>) = view_sort"
  using view.from_is_viewable sort_subst
  by simp

declare from_view_to_view_subst [simp]

end

locale abstract_substitution_sort_view =
  sorted_abstract_substitution where expr_sort = expr_sort +
  view: sort_view where
    to = "to_view :: 'exprs \<Rightarrow> 'expr" and "from" = from_view and view_sort = view_sort and
    sort = expr_sort +
  abstract_substitution_view where is_viewable = view.is_view_sort
  for
    view_sort :: 'sort and
    expr_sort :: "'exprs \<Rightarrow> 'sort"
begin

sublocale generic_abstract_substitution_sort_view where
  subst_to_view = subst_to_view and subst_from_view = subst_from_view
  by unfold_locales

end

context abstract_substitution
begin

interpretation single_sorted: sorted_abstract_substitution where
  expr_sort = "const the_sort"
  for the_sort :: 'sort
  by unfold_locales simp

interpretation single_sorted: generic_abstract_substitution_sort_view where
  expr_sort = "const the_sort" and
  to_view = id and from_view = id and view_sort = the_sort and
  view_subst = subst and view_is_ground = is_ground and
  subst_to_view = subst and subst_from_view = subst
  for the_sort :: 'sort
  by unfold_locales simp_all

lemmas single_sorted_abstract_substitution_witnesses =
  single_sorted.sorted_abstract_substitution_axioms
  single_sorted.generic_abstract_substitution_view_axioms
  single_sorted.generic_abstract_substitution_sort_view_axioms

end

declare abstract_substitution.single_sorted_abstract_substitution_witnesses [locale_witness]


subsection \<open>Properties of multi-sorted abstract substitutions\<close>

text \<open>The existence of a ground expression of every sort, stated without a substitution, so that a
  construction of the substitution can assume it.\<close>

locale generic_sorted_exists_ground =
  fixes
    is_ground :: "'expr \<Rightarrow> bool" and
    expr_sort :: "'expr \<Rightarrow> 'sort"
  assumes sorted_exists_ground:
    "\<And>s. s \<in> range expr_sort \<Longrightarrow> \<exists>e. expr_sort e = s \<and> is_ground e"

context all_ground
begin

sublocale generic_sorted_exists_ground where expr_sort = expr_sort
  for expr_sort :: "_ \<Rightarrow> 'sort"
  using all_ground
  by unfold_locales blast

end

locale sorted_exists_ground = sorted_abstract_substitution + generic_sorted_exists_ground
begin

sublocale exists_ground
  using sorted_exists_ground
  by unfold_locales auto

end

context exists_ground
begin

interpretation single_sorted: sorted_exists_ground where
  expr_sort = "const the_sort" for the_sort :: 'sort
  using exists_ground
  by unfold_locales simp

lemmas sorted_exists_ground_const = single_sorted.sorted_exists_ground_axioms

end

declare exists_ground.sorted_exists_ground_const [locale_witness]

locale sorted_exists_ground_subst =
  sorted_abstract_substitution +
  exists_ground_subst where is_ground = is_ground
begin

sublocale sorted_exists_ground
proof unfold_locales
  fix s

  assume "s \<in> range expr_sort"

  then obtain e where e: "expr_sort e = s"
    by blast

  obtain \<gamma> where \<gamma>: "is_ground_subst \<gamma>"
    using obtain_ground_subst .

  show "\<exists>e. expr_sort e = s \<and> is_ground e"
  proof (intro exI conjI)

    show "expr_sort (e \<cdot> \<gamma>) = s"
      using e sort_subst
      by blast

    show "is_ground (e \<cdot> \<gamma>)"
      using \<gamma> is_ground_subst_is_ground
      by blast
  qed
qed

end

context exists_ground_subst
begin

interpretation single_sorted: sorted_exists_ground_subst where
  expr_sort = "const the_sort" for the_sort :: 'sort
  by unfold_locales

lemmas sorted_exists_ground_subst_const = single_sorted.sorted_exists_ground_subst_axioms

end

declare exists_ground_subst.sorted_exists_ground_subst_const [locale_witness]

locale sorted_generic_grounding =
  sorted_abstract_substitution where is_ground = "is_ground :: 'expr \<Rightarrow> bool" +
  generic_grounding where to_ground = to_ground +
  sorted_view where
    to = to_ground and "from" = from_ground and is_viewable = is_ground and sort = expr_sort and
    sort' = ground_sort
  for to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G" and ground_sort :: "'expr\<^sub>G \<Rightarrow> 'sort"
begin

lemmas ground_sort_eq = sort'_eq

end

locale sorted_grounding =
  sorted_abstract_substitution where is_ground = "is_ground :: 'expr \<Rightarrow> bool" +
  grounding where to_ground = to_ground +
  sorted_view where
    to = to_ground and "from" = from_ground and is_viewable = is_ground and sort = expr_sort and
    sort' = ground_sort
  for to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G" and ground_sort :: "'expr\<^sub>G \<Rightarrow> 'sort"
begin

sublocale_ext sorted_generic_grounding
  via generic_grounding
  by unfold_locales

end

locale sorted_generic_abstract_substitution_grounding_view =
  sorted_generic_grounding where
    to_ground = to_ground +
  generic_abstract_substitution_sort_view where
    to_view = to_view  +
  generic_abstract_substitution_grounding_view where
    to_view = to_view and to_ground = to_ground and
    view_to_ground = view_to_ground and
    is_viewable = view.is_view_sort
  for
    to_view :: "'exprs \<Rightarrow> 'expr" and
    to_ground :: "'exprs \<Rightarrow> 'exprs\<^sub>G" and
    view_to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G"
begin

sublocale_ext view: sort_view_conversion
  via view_conversion, sorted_view
  using is_convertible_iff view.ground.from_is_viewable
  by unfold_locales simp_all

end

locale sorted_abstract_substitution_grounding_view =
  sorted_grounding where
    to_ground = to_ground +
  abstract_substitution_sort_view where
    to_view = to_view  +
  abstract_substitution_grounding_view where
    to_view = to_view and to_ground = to_ground and
    view_to_ground = view_to_ground and
    is_viewable = view.is_view_sort
  for
    to_view :: "'exprs \<Rightarrow> 'expr" and
    to_ground :: "'exprs \<Rightarrow> 'exprs\<^sub>G" and
    view_to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G"
begin

sublocale_ext sorted_generic_abstract_substitution_grounding_view
  via generic_abstract_substitution_grounding_view
  by unfold_locales

end

context generic_grounding
begin

interpretation single_sorted: sorted_generic_grounding where
  expr_sort = "const the_sort" and ground_sort = "const the_sort"
  for the_sort :: 'sort
  by unfold_locales

interpretation single_sorted: sorted_generic_abstract_substitution_grounding_view where
  expr_sort = "const the_sort" and ground_sort = "const the_sort" and to_view = id and
  from_view = id and view_sort = the_sort and
  view_subst = subst and view_is_ground = is_ground and view_to_ground = to_ground and
  view_from_ground = from_ground and
  view_subst_to_ground = subst_to_ground and view_subst_from_ground = subst_from_ground and
  subst_to_view = subst and subst_from_view = subst and ground_view_subst = ground_subst
  for the_sort :: 'sort
  by unfold_locales

lemmas single_sorted_grounding_witnesses =
  single_sorted.sorted_generic_grounding_axioms
  single_sorted.generic_abstract_substitution_grounding_view_axioms
  single_sorted.sorted_generic_abstract_substitution_grounding_view_axioms

end

declare generic_grounding.single_sorted_grounding_witnesses [locale_witness]

end
