theory Sorted_Substitution
  imports
    Substitution
    Sorted_Substitution_Action
    Sorted_Variable_Substitution
begin

locale sorted_substitution =
  sorted_substitution_action where subst = subst and var_sort = var_sort +
  sorted_variable_substitution where
  subst = subst and apply_subst = apply_subst and
  var_sort = var_sort and is_ground = is_ground +
  substitution where subst = subst and vars = all_vars and apply_subst = apply_subst
  for
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    var_sort :: "'v \<Rightarrow> 'sort"

locale substitution_sort_view =
  sorted_substitution where apply_subst = apply_subst +
  variable_substitution_sort_view +
  substitution_action_sort_view
begin

sublocale_ext view: substitution where apply_subst = view_apply_subst
  via view: substitution_action
  by unfold_locales

end

context substitution
begin

interpretation single_sorted: sorted_substitution where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  base_sort = "const the_sort" and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales

interpretation single_sorted: substitution_sort_view where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  base_sort = "const the_sort" and
  to_view = id and from_view = id and
  to_var = id and from_var = id and
  to_base = id and from_base = id and
  view_sort = the_sort and
  view_subst = subst and view_apply_subst = apply_subst and
  subst_to_view = subst and subst_from_view = subst and
  view_is_ground = is_ground and sort_vars = vars and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales

lemmas single_sorted_substitution_witnesses =
  single_sorted.sorted_substitution_axioms
  single_sorted.substitution_sort_view_axioms

end

declare substitution.single_sorted_substitution_witnesses [locale_witness]

locale base_substitution_sort_view =
  base_variable_substitution_sort_view +
  substitution_sort_view where
    to_base = to_view and from_base = from_view and base_sort = expr_sort +
  base_substitution where vars = all_vars and apply_subst = apply_subst
begin

sublocale_ext view: base_substitution
  via view: substitution
  by unfold_locales

end

context base_substitution
begin

interpretation single_sorted: base_substitution_sort_view where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  to_view = id and from_view = id and
  to_var = id and from_var = id and
  view_sort = the_sort and
  view_subst = subst and view_apply_subst = apply_subst and
  subst_to_view = subst and subst_from_view = subst and
  view_is_ground = is_ground and sort_vars = vars and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales

lemmas base_substitution_sort_view_const = single_sorted.base_substitution_sort_view_axioms

end

declare base_substitution.base_substitution_sort_view_const [locale_witness]

locale based_substitution_sort_view =
  based_substitution where
    apply_subst = apply_subst and vars = all_vars and base_vars = base_all_vars +
  substitution_sort_view +
  base: base_substitution_sort_view where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    expr_sort = base_sort and
    apply_subst = apply_subst and
    view_subst = base_view_subst and sort_vars = base_sort_vars and
    view_is_ground = base_view_is_ground and
    subst_to_view = base_subst_to_view and subst_from_view = base_subst_from_view and
    to_view = to_base and from_view = from_base and all_vars = base_all_vars
  for
    base_all_vars base_view_subst base_view_is_ground base_vars base_sort_vars
    base_subst_to_view base_subst_from_view
begin

sublocale_ext view: based_substitution
  via base.view: base_substitution, view: substitution_action \<mapsto> substitution_action
  using
    base.view_sort_exists_nonground view_sort_exists_nonground
    base_exists_nonground_iff_exists_nonground
  by unfold_locales simp

end

context based_substitution
begin

interpretation single_sorted: based_substitution_sort_view where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  to_view = id and from_view = id and
  to_var = id and from_var = id and
  view_sort = the_sort and
  view_subst = subst and view_apply_subst = apply_subst and
  subst_to_view = subst and subst_from_view = subst and
  view_is_ground = is_ground and sort_vars = vars and
  all_vars = vars and base_all_vars = base_vars and
  base_vars = "base.single_sort_vars the_sort" and
  base_view_subst = base_subst and
  base_subst_to_view = base_subst and base_subst_from_view = base_subst and
  base_view_is_ground = base_is_ground and base_sort_vars = base_vars and
  base_sort = "const the_sort" and
  from_base = id and to_base = id
  for the_sort :: 'sort
  using base_exists_nonground_iff_exists_nonground
  by unfold_locales (auto simp: base.is_ground_imp split: if_splits)

lemmas based_substitution_sort_view_const = single_sorted.based_substitution_sort_view_axioms

end

declare based_substitution.based_substitution_sort_view_const [locale_witness]

text \<open>The expressions of one sort can also be viewed with all their variables, including the
  variables of other sorts they contain, and substituted through all sorts: the substitutions map
  these variables to sorted expressions. Then the viewed expressions form a substitution over the
  sorted expressions as base. The viewed sort has nonground expressions if any sort has.\<close>

locale based_substitution_all_vars_sort_view =
  sorted_substitution where base_sort = expr_sort +
  base_substitution where vars = all_vars +
  abstract_substitution_sort_view +
  view: based_abstract_substitution where
    is_ground = view_is_ground and subst = view_subst and base_subst = subst and
    base_is_ground = is_ground +
  fixes view_vars
  assumes view_vars_eq: "\<And>e. view_vars e = all_vars (from_view e)"
begin

sublocale_ext view: based_substitution_all_vars_view where vars = view_vars and base_vars = all_vars
  via generic_abstract_substitution_view
  by unfold_locales (simp_all add: view_is_ground_eq view_vars_eq is_ground_imp)

end

text \<open>With one sort, the expressions are the identity view of themselves.\<close>

context base_substitution
begin

interpretation single_sorted: based_substitution_all_vars_view where
  base_subst = subst and base_vars = vars and base_is_ground = is_ground and
  to_view = id and from_view = id and subst_to_view = subst and subst_from_view = subst and
  is_viewable = "single_sort_viewable the_sort"
  for the_sort :: 'sort
  by unfold_locales simp

lemmas based_substitution_all_vars_view_const =
  single_sorted.based_substitution_all_vars_view_axioms

end

declare base_substitution.based_substitution_all_vars_view_const [locale_witness]


subsection \<open>Properties of sorted substitutions\<close>

locale renaming_sorted_variables =
  sorted_substitution +
  renaming_variables where vars = all_vars
begin

lemma rename_sort:
  assumes exists_nonground: exists_nonground and \<rho>: "is_renaming \<rho>"
  shows "var_sort (rename \<rho> x) = var_sort x"
  using id_subst_rename[OF exists_nonground \<rho>, of x] sort_apply_subst[OF exists_nonground]
  by metis

lemma rename_sorted_variables:
  assumes \<rho>: "is_renaming \<rho>"
  shows "vars s (e \<cdot> \<rho>) = rename \<rho> ` (vars s e)"
proof (intro equalityI subsetI)
  fix x
  assume x: "x \<in> vars s (e \<cdot> \<rho>)"

  then have exists_nonground: exists_nonground
    using all_vars_eq is_ground_imp
    by blast

  have "x \<in> all_vars (e \<cdot> \<rho>)"
    using x
    unfolding all_vars_eq
    by blast

  then obtain y where y: "y \<in> all_vars e" "x = rename \<rho> y"
    unfolding rename_variables[OF \<rho>]
    by blast

  show "x \<in> rename \<rho> ` vars s e"
    using x y rename_sort[OF exists_nonground \<rho>, of y]
    unfolding vars_eq_filter
    by auto
next
  fix x
  assume "x \<in> rename \<rho> ` vars s e"

  then obtain y where y: "y \<in> vars s e" "x = rename \<rho> y"
    by blast

  then have exists_nonground: exists_nonground
    using all_vars_eq is_ground_imp
    by blast

  have "x \<in> all_vars (e \<cdot> \<rho>)"
    using y rename_variables[OF \<rho>] all_vars_eq
    by auto

  then show "x \<in> vars s (e \<cdot> \<rho>)"
    using y rename_sort[OF exists_nonground \<rho>, of y]
    unfolding vars_eq_filter
    by auto
qed

lemma rename_sorted_variables_id_subst:
  assumes \<rho>: "is_renaming \<rho>"
  shows "var_subst id_subst ` vars s (e \<cdot> \<rho>) = var_subst \<rho> ` (vars s e)"
proof (cases exists_nonground)
  case exists_nonground: True

  show ?thesis
    using id_subst_rename[OF exists_nonground \<rho>] image_cong
    unfolding rename_sorted_variables[OF \<rho>]
    by fast
next
  case False

  then show ?thesis
    using all_vars_eq is_ground_imp
    by simp
qed

lemma renaming_inv_in_sorted_vars:
  assumes \<rho>: "is_renaming \<rho>" and x: "x \<in> vars s (e \<cdot> \<rho>)"
  shows "inv (var_subst \<rho>) (x \<cdot>v id_subst) \<in> vars s e"
proof (cases exists_nonground)
  case True

  then show ?thesis
    using assms rename_sorted_variables_id_subst[OF \<rho>]
    by (metis (no_types, lifting) imageI image_inv_f_f is_renaming_imp)
next
  case False

  then show ?thesis
    using x all_vars_eq is_ground_imp
    by simp
qed

end

locale sorted_renaming_apart =
  renaming_sorted_variables where vars = vars +
  infinite_sorted_variables where vars = vars +
  generic_create_renaming where vars = all_vars and is_valid_update = is_sorted_update
  for vars :: "'sort \<Rightarrow> 'expr \<Rightarrow> 'v set"
begin

text \<open>With infinitely many variables of every sort, the variables of a finite set can be swapped
  with fresh variables of their sorts.\<close>

sublocale generic_renaming_apart where vars = all_vars and is_valid_update = is_sorted_update
proof unfold_locales

  show
    "\<exists>f. inj_on f W \<and> f ` W \<inter> (V \<union> W) = {} \<and>
      (\<forall>y \<in> W. is_sorted_update y (f y \<cdot>v id_subst))"
    if exists_nonground: exists_nonground and finite_V: "finite V" and finite_W: "finite W"
    for V W
  proof -

    obtain f where
      inj: "inj_on f W" and
      fresh: "f ` W \<inter> (V \<union> W) = {}" and
      sort: "\<And>y. y \<in> W \<Longrightarrow> var_sort (f y) = var_sort y"
      using obtain_fresh_inj[of "V \<union> W" W] finite_V finite_W exists_nonground
      by auto

    have "is_sorted_update y (f y \<cdot>v id_subst)" if y: "y \<in> W" for y
      using sort[OF y] sort_apply_subst[OF exists_nonground]
      by simp

    then show ?thesis
      using inj fresh
      by blast
  qed
qed

end

context renaming_variables
begin

interpretation single_sorted: renaming_sorted_variables where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  base_sort = "const the_sort" and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales

lemmas renaming_sorted_variables_const = single_sorted.renaming_sorted_variables_axioms

end

declare renaming_variables.renaming_sorted_variables_const [locale_witness]

locale sorted_vars_id_subst =
  sorted_substitution where
  vars = vars and apply_subst = "apply_subst :: 'v \<Rightarrow> 'subst \<Rightarrow> 'base" and base_sort = expr_sort +
  all_vars: vars_id_subst where vars = all_vars
  for
    vars :: "'sort \<Rightarrow> 'base \<Rightarrow> 'v set"
begin

text \<open>The sorted variables of the identity substitution follow from its variables. The precondition
  of the first law ensures noop substitutions.\<close>

lemma vars_id_subst:
  shows
    "\<And>x. exists_nonground \<Longrightarrow> vars (var_sort x) (x \<cdot>v id_subst) = {x}"
    "\<And>x s. var_sort x \<noteq> s \<Longrightarrow> vars s (x \<cdot>v id_subst) = {}"
proof -
  fix x
  assume exists_nonground: exists_nonground

  show "vars (var_sort x) (x \<cdot>v id_subst) = {x}"
    using all_vars.vars_id_subst[OF exists_nonground]
    unfolding vars_eq_filter
    by auto
next
  fix x s
  assume x: "var_sort x \<noteq> s"

  show "vars s (x \<cdot>v id_subst) = {}"
  proof (cases exists_nonground)
    case True

    show ?thesis
      using x all_vars.vars_id_subst[OF True]
      unfolding vars_eq_filter
      by simp
  next
    case False

    then have "is_ground (x \<cdot>v id_subst)"
      by blast

    then show ?thesis
      using is_ground_imp
      unfolding vars_eq_filter
      by simp
  qed
qed

end

context vars_id_subst
begin

interpretation single_sorted: sorted_vars_id_subst where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales

lemmas sorted_vars_id_subst_const = single_sorted.sorted_vars_id_subst_axioms

end

declare vars_id_subst.sorted_vars_id_subst_const [locale_witness]

locale sorted_vars_subst =
  sorted_substitution +
  based_substitution where vars = all_vars and base_vars = base_all_vars +
  base: sorted_vars_id_subst where
  vars = base_vars and subst = base_subst and expr_sort = base_sort and all_vars = base_all_vars and
  is_ground = base_is_ground +
  all_vars: vars_subst where vars = all_vars and base_vars = base_all_vars
  for base_vars base_all_vars
begin

lemma vars_subst: "vars s (e \<cdot> \<sigma>) = \<Union> (base_vars s ` base.var_subst \<sigma> ` all_vars e)"
proof (unfold all_vars_eq base.all_vars_eq, intro equalityI subsetI)
  fix x
  assume x: "x \<in> vars s (e \<cdot> \<sigma>)"

  then have "x \<in> \<Union> (base_all_vars ` base.var_subst \<sigma> ` all_vars e)"
    using all_vars.vars_subst
    unfolding all_vars_eq
    by fastforce

  moreover have "var_sort x = s"
    using x vars_var_sort
    by simp

  ultimately show "x \<in> \<Union> (base_vars s ` (\<lambda>x. x \<cdot>v \<sigma>) ` (\<Union>s. vars s e))"
    unfolding all_vars_eq base.all_vars_eq
    using base.vars_var_sort
    by fastforce
next
  fix x
  assume x: "x \<in> \<Union> (base_vars s ` (\<lambda>x. x \<cdot>v \<sigma>) ` (\<Union>s. vars s e))"

  then have "x \<in> all_vars (e \<cdot> \<sigma>)"
    unfolding all_vars.vars_subst
    unfolding all_vars_eq base.all_vars_eq
    by fastforce

  moreover have "var_sort x = s"
    using x base.vars_var_sort
    by blast

  ultimately show "x \<in> vars s (e \<cdot> \<sigma>)"
    unfolding all_vars_eq
    using vars_var_sort
    by force
qed

end

context vars_subst
begin

interpretation single_sorted: sorted_vars_subst where
  vars = "single_sort_vars the_sort" and
  base_vars = "base.single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  base_sort = "const the_sort" and
  all_vars = vars and
  base_all_vars = base_vars
  for the_sort :: 'sort
  using base.vars_id_subst vars_subst base.is_ground_iff base_exists_nonground_iff_exists_nonground
  by unfold_locales (auto split: if_splits)

lemmas sorted_vars_subst_const = single_sorted.sorted_vars_subst_axioms

end

declare vars_subst.sorted_vars_subst_const [locale_witness]

locale sorted_subst_update =
  sorted_variable_substitution +
  generic_subst_update where
    is_valid_update = is_sorted_update and guard = exists_nonground

text \<open>With extensionality and the agreement on the variables, the laws of a sorted update on the
  expressions follow from its laws on the variables.\<close>

locale sorted_subst_update_from_variables =
  sorted_variable_substitution +
  subst_eq +
  subst_ext +
  generic_apply_subst_update where
    guard = exists_nonground and is_valid_update = is_sorted_update
begin

sublocale sorted_subst_update
proof unfold_locales
  fix x e u \<sigma>
  assume exists_nonground: exists_nonground and x: "x \<notin> vars e"

  have "y \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = y \<cdot>v \<sigma>" if "y \<in> vars e" for y
  proof -

    have "y \<noteq> x"
      using that x
      by blast

    with exists_nonground show ?thesis
      by (rule subst_update_other)
  qed

  then show "e \<cdot> \<sigma>\<lbrakk>x := u\<rbrakk> = e \<cdot> \<sigma>"
    by (rule subst_eq)
next
  fix \<sigma> x a b
  assume exists_nonground: exists_nonground and valid: "var_sort x = base_sort b"

  show "(\<sigma>\<lbrakk>x := a\<rbrakk>)\<lbrakk>x := b\<rbrakk> = \<sigma>\<lbrakk>x := b\<rbrakk>"
  proof (rule subst_ext[OF exists_nonground])
    fix y

    show "y \<cdot>v (\<sigma>\<lbrakk>x := a\<rbrakk>)\<lbrakk>x := b\<rbrakk> = y \<cdot>v \<sigma>\<lbrakk>x := b\<rbrakk>"
      using exists_nonground valid subst_update_same subst_update_other
      by (cases "y = x") simp_all
  qed
next
  fix \<sigma> x
  assume exists_nonground: exists_nonground

  show "\<sigma>\<lbrakk>x := x \<cdot>v \<sigma>\<rbrakk> = \<sigma>"
  proof (rule subst_ext[OF exists_nonground])
    fix y

    show "y \<cdot>v \<sigma>\<lbrakk>x := x \<cdot>v \<sigma>\<rbrakk> = y \<cdot>v \<sigma>"
      using exists_nonground sort_apply_subst subst_update_same subst_update_other
      by (cases "y = x") simp_all
  qed
next
  fix x \<sigma>
  assume exists_nonground

  then show "var_sort x = base_sort (x \<cdot>v \<sigma>)"
    by (simp add: sort_apply_subst)
next
  fix x y
  assume exists_nonground and "var_sort x = base_sort (y \<cdot>v id_subst)"

  then show "var_sort y = base_sort (x \<cdot>v id_subst)"
    by (simp add: sort_apply_subst)
qed

end

locale substitution_sort_view_update =
  substitution_sort_view where to_var = to_var and apply_subst = apply_subst +
  sorted_subst_update where
    apply_subst = apply_subst and subst_update = subst_update and
    is_ground = is_ground and vars = all_vars +
  base_view: view where
    to = to_base and "from" = from_base and
    is_viewable = "\<lambda>b. base_sort b = view_sort"
  for
    to_var :: "'vs \<Rightarrow> 'v" and
    subst_update :: "'subst \<Rightarrow> 'vs \<Rightarrow> 'bases \<Rightarrow> 'subst" (\<open>_\<lbrakk>_ := _\<rbrakk>\<^sub>S\<close> [1000, 0, 50] 71) and
    apply_subst :: "'vs \<Rightarrow> 'subst \<Rightarrow> 'bases" (infixl \<open>\<cdot>vs\<close> 69)
begin

definition sort_subst_update (\<open>_\<lbrakk>_ := _\<rbrakk>\<close> [1000, 0, 50] 71) where
  "\<sigma>\<lbrakk>x := b\<rbrakk> \<equiv> \<sigma>\<lbrakk>from_var x := from_base b\<rbrakk>\<^sub>S"

sublocale_ext view: generic_subst_update where
  subst_update = sort_subst_update and guard = view.exists_nonground and
  is_valid_update = "\<lambda>_ _. True"
  via view: substitution
proof unfold_locales
  fix x e u \<sigma>
  assume "x \<notin> sort_vars e" and  exists_nonground: view.exists_nonground

  then have "from_var x \<notin> {x \<in> all_vars (from_view e). var_sort x = view_sort}"
    unfolding sort_vars_filter
    using var_view.to_from
    by (metis (no_types, lifting) image_iff)

  then have "from_var x \<notin> all_vars (from_view e)"
    using exists_nonground view_sort_exists_nonground
    by auto

  then show "e \<cdot>\<^sub>V \<sigma>\<lbrakk>x := u\<rbrakk> = e \<cdot>\<^sub>V \<sigma>"
    using exists_nonground sort_subst_update_def subst_update(1) view_subst_eq view_is_ground_eq
    by metis
next
  fix \<sigma> x a b
  assume view.exists_nonground

  then show "(\<sigma>\<lbrakk>x := a\<rbrakk>)\<lbrakk>x := b\<rbrakk> = \<sigma>\<lbrakk>x := b\<rbrakk>"
    unfolding sort_subst_update_def
    by (simp add: exists_nonground_if_exists_nonground_view)
next
  fix x u \<sigma>
  assume view.exists_nonground

  then show "x \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = u"
    unfolding sort_subst_update_def
    using
      subst_update_var(1)
      var_view.from_is_viewable
      view_apply_subst_eq
      view_is_ground_eq
    by (metis base_view.from_is_viewable base_view.to_from)
next
  fix x y :: 'v and u \<sigma>
  assume view.exists_nonground "x \<noteq> y"

  then show "x \<cdot>v \<sigma>\<lbrakk>y := u\<rbrakk> = x \<cdot>v \<sigma>"
    unfolding sort_subst_update_def
    using view_apply_subst_eq var_view.exists_viewable view_is_ground_eq
    by (metis subst_update_var(2) var_view.from_eq)
next
  fix \<sigma> x
  assume view.exists_nonground

  then show "\<sigma>\<lbrakk>x := x \<cdot>v \<sigma>\<rbrakk> = \<sigma>"
    unfolding sort_subst_update_def
    using
      exists_nonground_if_exists_nonground_view
      subst_update_var(3)
      view_apply_subst_apply_subst
      var_view.exists_viewable
    by simp
qed simp_all

lemma sort_subst_update_var:
  assumes view.exists_nonground
  shows "x \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = u"
  using view.subst_update_var(1)[OF assms]
  by blast

end

context subst_update
begin

interpretation single_sorted: sorted_subst_update where
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  base_sort = "const the_sort" for the_sort :: 'sort
  by unfold_locales simp_all

interpretation single_sorted: substitution_sort_view_update where
  var_sort = "const the_sort" and expr_sort = "const the_sort" and
  base_sort = "const the_sort" and view_sort = the_sort and
  to_var = id and from_var = id and
  to_view = id and from_view = id and
  to_base = id and from_base = id and
  view_subst = subst and view_apply_subst = apply_subst and
  subst_to_view = subst and subst_from_view = subst and
  view_is_ground = is_ground and
  vars = "single_sort_vars the_sort" and all_vars = vars and sort_vars = vars
  for the_sort :: 'sort
  by unfold_locales

lemmas single_sorted_subst_update_witnesses =
  single_sorted.sorted_subst_update_axioms
  single_sorted.substitution_sort_view_update_axioms

end

declare subst_update.single_sorted_subst_update_witnesses [locale_witness]

locale base_ground_subst_update_sort_view =
  base_substitution_sort_view +
  substitution_sort_view_update where
    to_base = to_view and from_base = from_view and base_sort = expr_sort +
  generic_ground_subst_update where
    vars = all_vars and base_vars = all_vars and base_subst = subst and
    base_is_ground = is_ground and apply_subst = apply_subst and
    is_valid_update = is_sorted_update and subst_update = subst_update
begin

sublocale_ext view: ground_subst_update where subst_update = sort_subst_update
  via view: based_substitution \<mapsto> based_substitution
proof unfold_locales
  fix e \<gamma> x u
  assume u: "view_is_ground u" and e: "view_is_ground (e \<cdot>\<^sub>V \<gamma>)"

  show "view_is_ground (e \<cdot>\<^sub>V sort_subst_update \<gamma> x u)"
  proof (cases view.exists_nonground)
    case True

    have "is_ground (from_view e \<cdot> \<gamma>\<lbrakk>from_var x := from_view u\<rbrakk>\<^sub>S)"
    proof (rule ground_subst_update[OF _ u[unfolded view_is_ground_eq]])

      show "var_sort (from_var x) = expr_sort (from_view u)"
        using True
        by simp

      show "is_ground (from_view e \<cdot> \<gamma>)"
        using e
        unfolding view_is_ground_eq view_subst_eq from_view_to_view_subst .
    qed

    then show ?thesis
      unfolding sort_subst_update_def view_is_ground_eq view_subst_eq from_view_to_view_subst .
  next
    case False

    then show ?thesis
      by blast
  qed
qed

end

locale ground_subst_update_sort_view =
  based_substitution_sort_view +
  substitution_sort_view_update +
  generic_ground_subst_update where
    vars = all_vars and base_vars = base_all_vars and apply_subst = apply_subst and
    subst_update = subst_update and is_valid_update = is_sorted_update
begin

sublocale_ext view: generic_ground_subst_update
  via view: based_substitution \<mapsto> based_substitution, view: generic_subst_update
  using base.view_is_ground_eq sort_subst_update_def view_is_ground_eq view_subst_eq
  by unfold_locales (cases view.exists_nonground, auto)

end

text \<open>The updates of the sorted expressions carry over to the expressions of one sort viewed with
  all their variables. Exactly the variables of the viewed sort can be updated with viewed
  expressions.\<close>

locale_ext based_ground_subst_update_all_vars_sort_view =
  based_substitution_all_vars_sort_view +
  generic_ground_subst_update where is_valid_update = is_sorted_update
  via based_substitution
begin

sublocale_ext view: subst_update_view where is_valid_update = is_sorted_update
  via view: based_substitution_all_vars_view
proof unfold_locales
  fix x e
  assume view.exists_nonground

  then have exists_nonground
    by blast

  then show "var_sort x = expr_sort (from_view e) \<longleftrightarrow> expr_sort (x \<cdot>v id_subst) = view_sort"
    by (simp add: sort_apply_subst)
qed

end

context base_ground_subst_update
begin

interpretation single_sorted: base_ground_subst_update_sort_view where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  to_view = id and from_view = id and
  to_var = id and from_var = id and
  view_sort = the_sort and
  view_subst = subst and view_apply_subst = apply_subst and
  subst_to_view = subst and subst_from_view = subst and
  view_is_ground = is_ground and sort_vars = vars and
  all_vars = vars for the_sort :: 'sort
  by unfold_locales simp_all

lemmas base_ground_subst_update_sort_view_const =
  single_sorted.base_ground_subst_update_sort_view_axioms

end

declare base_ground_subst_update.base_ground_subst_update_sort_view_const [locale_witness]

context ground_subst_update
begin

interpretation single_sorted: ground_subst_update_sort_view where
  vars = "single_sort_vars the_sort" and
  var_sort = "const the_sort" and
  expr_sort = "const the_sort" and
  to_view = id and from_view = id and
  to_var = id and from_var = id and
  view_sort = the_sort and
  view_subst = subst and view_apply_subst = apply_subst and
  subst_to_view = subst and subst_from_view = subst and
  view_is_ground = is_ground and sort_vars = vars and
  all_vars = vars and
  base_vars = "base.single_sort_vars the_sort" and base_sort = "const the_sort" and
  to_base = id and from_base = id and
  base_view_subst = base_subst and base_view_is_ground = base_is_ground and
  base_subst_to_view = base_subst and base_subst_from_view = base_subst and
  base_all_vars = base_vars and base_sort_vars = base_vars
  for the_sort :: 'sort
  by unfold_locales simp_all

lemmas ground_subst_update_sort_view_const =
  single_sorted.ground_subst_update_sort_view_axioms

end

declare ground_subst_update.ground_subst_update_sort_view_const [locale_witness]

end
