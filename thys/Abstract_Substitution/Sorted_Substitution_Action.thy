theory Sorted_Substitution_Action
  imports
    Sorted_Abstract_Substitution
    Substitution_Action
begin


section \<open>Multi-Sorted Substitution Actions\<close>

locale sorted_substitution_action =
  substitution_action where
  subst = subst and vars = all_vars +

  sorted_abstract_substitution where
  subst = subst and is_ground = is_ground and expr_sort = expr_sort
  for
    vars :: "'sort \<Rightarrow> 'expr \<Rightarrow> 'v set" and
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    var_sort :: "'v \<Rightarrow> 'sort" and
    expr_sort :: "'expr \<Rightarrow> 'sort" and
    all_vars :: "'expr \<Rightarrow> 'v set" +
  assumes
    vars_var_sort: "\<And>s e. \<forall>x \<in> vars s e. var_sort x = s" and
    all_vars_eq: "\<And>e. all_vars e = (\<Union>s. vars s e)"
begin

definition vars_set :: "'sort \<Rightarrow> 'expr set \<Rightarrow> 'v set" where
  "vars_set s es \<equiv> \<Union>e \<in> es. vars s e"

lemma vars_eq_filter: "vars s e = {x \<in> all_vars e. var_sort x = s}"
  using all_vars_eq vars_var_sort
  by auto

end

text \<open>The variables of a view are the variables of the view sort in the expressions the view comes
  from. The expressions need no sort for this: any view of them will do. The law is stated for the
  variables alone, so that a construction of the view can assume it.\<close>

locale generic_sort_vars =
  fixes
    all_vars :: "'exprs \<Rightarrow> 'vs set" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    to_var :: "'vs \<Rightarrow> 'v" and
    from_view :: "'expr \<Rightarrow> 'exprs" and
    view_sort :: 'sort and
    sort_vars :: "'expr \<Rightarrow> 'v set"
  assumes sort_vars_filter:
    "\<And>e. sort_vars e = to_var ` {x \<in> all_vars (from_view e). var_sort x = view_sort}"

text \<open>The same variables as a definition, for views that do not come with their variables.\<close>

locale view_sort_vars =
  fixes
    all_vars :: "'exprs \<Rightarrow> 'vs set" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    to_var :: "'vs \<Rightarrow> 'v" and
    from_view :: "'expr \<Rightarrow> 'exprs" and
    view_sort :: 'sort
begin

definition sort_vars :: "'expr \<Rightarrow> 'v set" where
  "sort_vars e \<equiv> to_var ` {x \<in> all_vars (from_view e). var_sort x = view_sort}"

sublocale generic_sort_vars where sort_vars = sort_vars
  by unfold_locales (simp only: sort_vars_def)

end

locale substitution_action_view =
  substitution_action where vars = all_vars +
  generic_abstract_substitution_view +
  var_view: sort_view where
    to = to_var and "from" = from_var and sort = var_sort +
  generic_sort_vars where
    all_vars = all_vars and var_sort = var_sort and to_var = to_var and from_view = from_view
  for all_vars var_sort to_var from_var
begin

sublocale view: substitution_action where
  subst = view_subst and vars = sort_vars and is_ground = view_is_ground
  using is_ground_imp view_is_ground_eq sort_vars_filter
  by unfold_locales simp

end

text \<open>A view onto one sort of sorted expressions is such a view.\<close>

locale substitution_action_sort_view =
  sorted_substitution_action where var_sort = var_sort +
  generic_abstract_substitution_sort_view +
  var_view: sort_view where
    to = to_var and "from" = from_var and sort = var_sort and view_sort = view_sort
  for var_sort to_var from_var +
  fixes sort_vars
  assumes sort_vars_eq: "\<And>e. sort_vars e = to_var ` vars view_sort (from_view e)"
begin

sublocale substitution_action_view where is_viewable = view.is_view_sort
  using sort_vars_eq vars_eq_filter
  by unfold_locales simp

end

context substitution_action
begin

abbreviation single_sort_vars where
  "single_sort_vars the_sort s e \<equiv> {x \<in> vars e. const the_sort x = s}"

interpretation single_sorted: sorted_substitution_action where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales (auto simp: is_ground_imp)

interpretation single_sorted: substitution_action_sort_view where
  var_sort = "const the_sort" and expr_sort = "const the_sort" and
  view_sort = the_sort and
  to_var = id and from_var = id and
  to_view = id and from_view = id and
  view_subst = subst and sort_vars = vars and
  view_is_ground = is_ground and
  subst_to_view = subst and subst_from_view = subst and
  vars = "single_sort_vars the_sort" and all_vars = vars
  for the_sort :: 'sort
  by unfold_locales simp_all

lemmas single_sorted_substitution_action_witnesses =
  single_sorted.sorted_substitution_action_axioms
  single_sorted.substitution_action_view_axioms
  single_sorted.substitution_action_sort_view_axioms

end

declare substitution_action.single_sorted_substitution_action_witnesses [locale_witness]


subsection \<open>Properties of multi-sorted substitution actions\<close>

locale finite_sorted_vars =
  sorted_substitution_action where vars = vars +
  all: finite_vars where vars = all_vars
  for vars :: "'sort \<Rightarrow> 'expr \<Rightarrow> 'v set"
begin

abbreviation finite_vars :: "'sort \<Rightarrow> 'expr \<Rightarrow> 'v fset" where
  "finite_vars s e \<equiv> Abs_fset (vars s e)"

lemma finite_vars: "finite (vars s e)"
  using all.finite_vars
  unfolding all_vars_eq
  by (meson Sup_le_iff infinite_super rangeI set_eq_subset)

lemma fset_finite_vars [simp]: "fset (finite_vars s e) = vars s e"
  using Abs_fset_inverse finite_vars
  by blast

end

context finite_vars
begin

interpretation single_sorted: finite_sorted_vars where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales

lemmas finite_sorted_vars_const = single_sorted.finite_sorted_vars_axioms

end

declare finite_vars.finite_sorted_vars_const [locale_witness]

locale infinite_sorted_variables = sorted_substitution_action where vars = vars
  for vars :: "'sort \<Rightarrow> 'expr \<Rightarrow> 'v set" +
  assumes infinite_variables_per_sort [intro]:
    "\<And>s. exists_nonground \<Longrightarrow> s \<in> range var_sort \<Longrightarrow> infinite {x. var_sort x = s}"
begin

sublocale infinite_variables where
  vars = all_vars
  using infinite_variables_per_sort
  by unfold_locales (meson UNIV_I infinite_super rangeI subsetI)

text \<open>Finitely many variables can be swapped injectively with fresh ones of their sorts.\<close>

lemma obtain_fresh_inj:
  assumes finite_A: "finite A" and finite_S: "finite S" and exists_nonground: exists_nonground
  obtains f where
    "inj_on f S"
    "f ` S \<inter> A = {}"
    "\<And>y. y \<in> S \<Longrightarrow> var_sort (f y) = var_sort y"
proof -

  have "\<exists>f. inj_on f S \<and> f ` S \<inter> A = {} \<and> (\<forall>y \<in> S. var_sort (f y) = var_sort y)"
    using finite_S
  proof (induction S rule: finite_induct)
    case empty

    show ?case
      by simp
  next
    case (insert y S)

    obtain f where
      f: "inj_on f S" "f ` S \<inter> A = {}" "\<forall>y \<in> S. var_sort (f y) = var_sort y"
      using insert
      by auto

    have "infinite ({z. var_sort z = var_sort y} - (A \<union> f ` S))"
      using
        infinite_variables_per_sort[OF exists_nonground rangeI[of var_sort y]] finite_A
        insert.hyps(1)
      by simp

    then obtain z where z: "var_sort z = var_sort y" "z \<notin> A" "z \<notin> f ` S"
      using infinite_imp_nonempty
      by blast

    have "inj_on (f(y := z)) (insert y S)"
      using f(1) z(3) insert.hyps(2)
      by (auto simp: inj_on_def)

    moreover have "f(y := z) ` insert y S \<inter> A = {}"
      using f(2) z(2) insert.hyps(2)
      by auto

    moreover have "\<forall>x \<in> insert y S. var_sort ((f(y := z)) x) = var_sort x"
      using f(3) z(1)
      by auto

    ultimately show ?case
      by blast
  qed

  then show thesis
    using that
    by blast
qed

end

context infinite_variables
begin

interpretation single_sorted: infinite_sorted_variables where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  all_vars = vars for the_sort :: 'sort
  using infinite_variables
  by unfold_locales simp

lemmas infinite_sorted_variables_const = single_sorted.infinite_sorted_variables_axioms

end

declare infinite_variables.infinite_sorted_variables_const [locale_witness]

end
