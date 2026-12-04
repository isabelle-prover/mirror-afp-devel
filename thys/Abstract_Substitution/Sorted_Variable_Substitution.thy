theory Sorted_Variable_Substitution
  imports
    Variable_Substitution
    Sorted_Abstract_Substitution
begin

text \<open>The sort law of variable application, stated without a substitution on expressions. The guard
  is a parameter: \<open>sorted_variable_substitution\<close> guards with \<open>exists_nonground\<close>, which makes the law
  vacuous in an instance without variables.\<close>

locale generic_sort_apply_subst =
  fixes
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    var_sort :: "'v \<Rightarrow> 'sort" and
    base_sort :: "'base \<Rightarrow> 'sort" and
    guard :: bool
  assumes sort_apply_subst: "\<And>x \<sigma>. guard \<Longrightarrow> base_sort (x \<cdot>v \<sigma>) = var_sort x"
begin

text \<open>An update of a variable is sorted, if the new value has the sort of the variable. This is the
  validity of an update in the sorted update locales.\<close>

abbreviation (input) is_sorted_update :: "'v \<Rightarrow> 'base \<Rightarrow> bool" where
  "is_sorted_update x b \<equiv> var_sort x = base_sort b"

end

text \<open>With a single sort, every update is sorted. Instances of the single-sorted identity views
  state the validity of their updates with this abbreviation.\<close>

abbreviation single_sort_update :: "'sort \<Rightarrow> 'v \<Rightarrow> 'base \<Rightarrow> bool" where
  "single_sort_update the_sort x b \<equiv> const the_sort x = const the_sort b"

locale sorted_variable_substitution =
  variable_substitution where
    apply_subst = apply_subst and is_ground = "is_ground :: 'expr \<Rightarrow> bool" +
  sorted_abstract_substitution where expr_sort = expr_sort +
  generic_sort_apply_subst where
    apply_subst = apply_subst and var_sort = var_sort and
    guard = exists_nonground
  for
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    expr_sort :: "'expr \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort"
begin

text \<open>The sorts of the variables, in an instance that has variables.\<close>

abbreviation range_var_sort where
  "range_var_sort \<equiv> {s. exists_nonground \<and> (\<exists>x. var_sort x = s)}"

end

text \<open>A substitution applied to a variable of a view is the substitution applied to the variable it
  comes from, in an instance that has variables. The law is stated for the application alone, with
  the guard as a parameter as for \<open>generic_sort_apply_subst\<close>, so that a construction of the view can
  assume it.\<close>

locale generic_view_apply_subst =
  fixes
    apply_subst :: "'vs \<Rightarrow> 'subst \<Rightarrow> 'bases" and
    view_apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" and
    from_var :: "'v \<Rightarrow> 'vs" and
    from_base :: "'base \<Rightarrow> 'bases" and
    guard :: bool
  assumes view_apply_subst_apply_subst:
    "\<And>x \<sigma>. guard \<Longrightarrow> from_base (view_apply_subst x \<sigma>) = apply_subst (from_var x) \<sigma>"

locale variable_substitution_sort_view =
  sorted_variable_substitution where base_sort = base_sort and apply_subst = apply_subst +
  generic_abstract_substitution_sort_view +
  var_view: sort_view where
    to = to_var and "from" = from_var and sort = var_sort and view_sort = view_sort +
  generic_view_apply_subst where
    apply_subst = apply_subst and view_apply_subst = view_apply_subst and from_var = from_var and
    guard = view.exists_nonground
  for
    to_var :: "'vs \<Rightarrow> 'v" and
    from_var :: "'v \<Rightarrow> 'vs" and
    base_sort :: "'bases \<Rightarrow> 'sort" and
    apply_subst :: "'vs \<Rightarrow> 'subst \<Rightarrow> 'bases" (infixl \<open>\<cdot>vs\<close> 69) and
    to_base :: "'bases \<Rightarrow> 'base" and
    view_apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) +
  assumes
    view_sort_exists_nonground: "view_sort \<in> range_var_sort \<longleftrightarrow> view.exists_nonground" and
    view_apply_subst_eq:
      "\<And>x \<sigma>. view.exists_nonground \<Longrightarrow> x \<cdot>v \<sigma> = to_base (from_var x \<cdot>vs \<sigma>)"
begin

lemma base_sort_from_var_subst [simp]:
  assumes view.exists_nonground
  shows "base_sort (from_var x \<cdot>vs \<sigma>) = view_sort"
  using assms sort_apply_subst var_view.from_is_viewable exists_nonground_if_exists_nonground_view
  by metis

sublocale view: variable_substitution where
  subst = view_subst and apply_subst = view_apply_subst and
  is_ground = view_is_ground
  using view_is_ground_eq
  by unfold_locales simp

end

context variable_substitution
begin

interpretation single_sorted: sorted_variable_substitution where
  expr_sort = "const the_sort" and
  base_sort = "const the_sort" and
  var_sort = "const the_sort"
  for the_sort :: 'sort
  by unfold_locales simp

interpretation single_sorted: variable_substitution_sort_view where
  var_sort = "const the_sort" and expr_sort = "const the_sort" and
  view_sort = the_sort and base_sort = "const the_sort" and
  to_var = id and from_var = id and
  to_view = id and from_view = id and
  to_base = id and from_base = id and
  view_subst = subst and view_apply_subst = apply_subst and
  view_is_ground = is_ground and
  subst_to_view = subst and subst_from_view = subst
  for the_sort :: 'sort
  by unfold_locales simp_all

lemmas single_sorted_variable_substitution_witnesses =
  single_sorted.sorted_variable_substitution_axioms
  single_sorted.variable_substitution_sort_view_axioms

end

declare variable_substitution.single_sorted_variable_substitution_witnesses [locale_witness]

locale base_variable_substitution_sort_view =
  variable_substitution_sort_view where
    to_base = to_view and from_base = from_view and base_sort = expr_sort +
  base_variable_substitution where apply_subst = apply_subst
begin

sublocale_ext view: base_variable_substitution
  via view: variable_substitution
  using comp_subst_iff exists_nonground_if_exists_nonground_view left_neutral
    view_apply_subst_apply_subst view_apply_subst_eq view_subst_eq
  by unfold_locales metis

end

context base_variable_substitution
begin

interpretation single_sorted: base_variable_substitution_sort_view where
  var_sort = "const the_sort" and expr_sort = "const the_sort" and
  view_sort = the_sort and
  to_var = id and from_var = id and
  to_view = id and from_view = id and
  view_subst = subst and view_apply_subst = apply_subst and
  view_is_ground = is_ground and
  subst_to_view = subst and subst_from_view = subst
  for the_sort :: 'sort
  by unfold_locales

lemmas base_variable_substitution_sort_view_const =
  single_sorted.base_variable_substitution_sort_view_axioms

end

declare base_variable_substitution.base_variable_substitution_sort_view_const [locale_witness]

end
