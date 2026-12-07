theory Variable_Substitution
  imports Abstract_Substitution
begin


subsection \<open>Laws of variable application\<close>

text \<open>The laws are stated without the substitution monoid, so that they can also be used to obtain
  it. The guard is a parameter: the substitution locales guard with \<open>exists_nonground\<close>.\<close>

locale generic_subst_ext =
  fixes
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    guard :: bool
  assumes subst_ext: "\<And>\<sigma> \<sigma>'. guard \<Longrightarrow> (\<And>x. x \<cdot>v \<sigma> = x \<cdot>v \<sigma>') \<Longrightarrow> \<sigma> = \<sigma>'"

locale generic_apply_subst_subst =
  fixes
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    id_subst :: 'subst and
    subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>\<close> 69) and
    guard :: bool
  assumes apply_subst_subst: "\<And>x \<sigma>. guard \<Longrightarrow> x \<cdot>v id_subst \<cdot> \<sigma> = x \<cdot>v \<sigma>"

text \<open>Composition on the variables. \<open>base_variable_substitution\<close> derives this law, a construction of
  the action from the variables assumes it.\<close>

locale generic_comp_subst_iff =
  fixes
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    comp_subst :: "'subst \<Rightarrow> 'subst \<Rightarrow> 'subst" (infixl \<open>\<odot>\<close> 70) and
    subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>\<close> 69) and
    guard :: bool
  assumes comp_subst_iff: "\<And>x \<sigma> \<sigma>'. guard \<Longrightarrow> x \<cdot>v \<sigma> \<odot> \<sigma>' = x \<cdot>v \<sigma> \<cdot> \<sigma>'"

text \<open>A substitution for a single binding: a valid binding sets its variable, and the other
  variables are those of the identity. An update of the identity is such a substitution.\<close>

locale generic_apply_subst_of =
  fixes
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    id_subst :: 'subst and
    subst_of :: "'v \<Rightarrow> 'base \<Rightarrow> 'subst" and
    guard :: bool and
    is_valid_update :: "'v \<Rightarrow> 'base \<Rightarrow> bool"
  assumes
    subst_of_same: "\<And>x u. guard \<Longrightarrow> is_valid_update x u \<Longrightarrow> x \<cdot>v subst_of x u = u" and
    subst_of_other:
      "\<And>x y u. guard \<Longrightarrow> x \<noteq> y \<Longrightarrow> is_valid_update y u \<Longrightarrow> x \<cdot>v subst_of y u = x \<cdot>v id_subst"

text \<open>An update on the variables: a valid update sets its variable, and every update leaves the
  other variables alone. The update locales assume these laws next to their laws on expressions.\<close>

locale generic_apply_subst_update =
  fixes
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    subst_update :: "'subst \<Rightarrow> 'v \<Rightarrow> 'base \<Rightarrow> 'subst" (\<open>_\<lbrakk>_ := _\<rbrakk>\<close> [1000, 0, 50] 71) and
    guard :: bool and
    is_valid_update :: "'v \<Rightarrow> 'base \<Rightarrow> bool" and
    id_subst :: 'subst
  assumes
    subst_update_same: "\<And>x u \<sigma>. guard \<Longrightarrow> is_valid_update x u \<Longrightarrow> x \<cdot>v \<sigma>\<lbrakk>x := u\<rbrakk> = u" and
    subst_update_other: "\<And>x y u \<sigma>. guard \<Longrightarrow> x \<noteq> y \<Longrightarrow> x \<cdot>v \<sigma>\<lbrakk>y := u\<rbrakk> = x \<cdot>v \<sigma>"
begin

sublocale generic_apply_subst_of where subst_of = "\<lambda>x u. id_subst\<lbrakk>x := u\<rbrakk>"
  by unfold_locales (auto simp: subst_update_same subst_update_other)

text \<open>Finitely many updates can be done one after the other.\<close>

lemma exists_subst_updates:
  assumes guard and "finite X"
  shows
    "\<exists>\<sigma>'. \<forall>x.
      x \<cdot>v \<sigma>' = (if x \<in> X \<and> is_valid_update x (f x) then f x else x \<cdot>v \<sigma>)"
  using assms(2)
proof (induction X rule: finite_induct)
  case empty

  have "\<forall>x. x \<cdot>v \<sigma> = (if x \<in> {} \<and> is_valid_update x (f x) then f x else x \<cdot>v \<sigma>)"
    by simp

  then show ?case
    by blast
next
  case (insert y X)

  obtain \<sigma>' where
    \<sigma>': "\<forall>x. x \<cdot>v \<sigma>' = (if x \<in> X \<and> is_valid_update x (f x) then f x else x \<cdot>v \<sigma>)"
    using insert.IH
    by blast

  have
    "x \<cdot>v (if is_valid_update y (f y) then \<sigma>'\<lbrakk>y := f y\<rbrakk> else \<sigma>') =
      (if x \<in> insert y X \<and> is_valid_update x (f x) then f x else x \<cdot>v \<sigma>)" for x
    using insert.hyps(2)
    by (cases "x = y") (auto simp: \<sigma>' subst_update_same[OF \<open>guard\<close>] subst_update_other[OF \<open>guard\<close>])

  then show ?case
    by blast
qed

lemma obtain_subst_updates:
  assumes "finite X"
  obtains \<sigma>' where
    "\<And>x. guard \<Longrightarrow> x \<in> X \<Longrightarrow> is_valid_update x (f x) \<Longrightarrow> x \<cdot>v \<sigma>' = f x"
    "\<And>x. guard \<Longrightarrow> x \<notin> X \<Longrightarrow> x \<cdot>v \<sigma>' = x \<cdot>v \<sigma>"
proof (cases guard)
  case True

  then show ?thesis
    using exists_subst_updates[OF True assms, of f \<sigma>] that
    by (metis (full_types))
next
  case False

  then show ?thesis
    using that
    by blast
qed

end

text \<open>A substitution that agrees with a function on the variables of a set whose update is valid,
  and with a given substitution on the other variables, if there is one. It updates finite sets
  of variables in instances.\<close>

context generic_apply_subst_update
begin

definition choice_subst_updates :: "'subst \<Rightarrow> 'v set \<Rightarrow> ('v \<Rightarrow> 'base) \<Rightarrow> 'subst" where
  "choice_subst_updates \<sigma> X f \<equiv>
    SOME \<sigma>'. \<forall>x. x \<cdot>v \<sigma>' = (if x \<in> X \<and> is_valid_update x (f x) then f x else x \<cdot>v \<sigma>)"

lemma choice_subst_updates_var:
  assumes guard and "finite X"
  shows
    "x \<cdot>v choice_subst_updates \<sigma> X f =
      (if x \<in> X \<and> is_valid_update x (f x) then f x else x \<cdot>v \<sigma>)"
  using someI_ex[OF exists_subst_updates[OF assms]]
  unfolding choice_subst_updates_def
  by blast

lemma choice_subst_updates_in [simp]:
  assumes guard and "finite X" and "x \<in> X" and "is_valid_update x (f x)"
  shows "x \<cdot>v choice_subst_updates \<sigma> X f = f x"
  using choice_subst_updates_var[OF assms(1, 2)] assms(3, 4)
  by simp

lemma choice_subst_updates_notin [simp]:
  assumes guard and "finite X" and "x \<notin> X"
  shows "x \<cdot>v choice_subst_updates \<sigma> X f = x \<cdot>v \<sigma>"
  using choice_subst_updates_var[OF assms(1, 2)] assms(3)
  by simp

end


subsection \<open>The substitution monoid from the variables\<close>

text \<open>A composition that acts on the base expressions and is determined on the variables is a
  monoid: the action is faithful. Without variables the action says nothing about the composition,
  and the monoid is given.\<close>

locale generic_monoid_if_not_guard =
  fixes
    comp_subst :: "'subst \<Rightarrow> 'subst \<Rightarrow> 'subst" (infixl \<open>\<odot>\<close> 70) and
    id_subst :: 'subst and
    guard :: bool
  assumes monoid_if_not_guard: "\<not> guard \<Longrightarrow> monoid (\<odot>) id_subst"

locale variable_generated_action =
  generic_subst_ext where apply_subst = apply_subst +
  generic_apply_subst_subst where
    apply_subst = apply_subst and id_subst = id_subst +
  comp_subst: right_unital_action comp_subst subst id_subst +
  generic_monoid_if_not_guard where
    id_subst = id_subst
  for
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    id_subst :: 'subst
begin

lemma subst_faithful:
  assumes guard: guard and subst: "\<And>e. e \<cdot> \<sigma> = e \<cdot> \<sigma>'"
  shows "\<sigma> = \<sigma>'"
proof (rule subst_ext[OF guard])
  fix x

  show "x \<cdot>v \<sigma> = x \<cdot>v \<sigma>'"
    using subst[of "x \<cdot>v id_subst"]
    unfolding apply_subst_subst[OF guard] .
qed

sublocale abstract_substitution_monoid comp_subst id_subst
proof (cases guard)
  case True

  interpret faithful_right_action comp_subst subst id_subst
  proof unfold_locales
    fix \<sigma> \<sigma>'
    assume "\<And>e. e \<cdot> \<sigma> = e \<cdot> \<sigma>'"

    then show "\<sigma> = \<sigma>'"
      by (rule subst_faithful[OF True])
  qed

  show "abstract_substitution_monoid (\<odot>) id_subst"
    by unfold_locales
next
  case False

  then interpret monoid comp_subst id_subst
    by (rule monoid_if_not_guard)

  show "abstract_substitution_monoid (\<odot>) id_subst"
    by unfold_locales
qed

sublocale comp_subst: right_monoid_action comp_subst id_subst subst
  by unfold_locales

end


subsection \<open>Variable substitutions\<close>

locale variable_substitution = abstract_substitution where
  subst = subst
  for subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) +
  fixes apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69)
begin

abbreviation (input) var_subst where
  "var_subst \<sigma> x \<equiv> x \<cdot>v \<sigma>"

definition subst_domain :: "'subst \<Rightarrow> 'v set" where
  "subst_domain \<sigma> = {x. x \<cdot>v \<sigma> \<noteq> x \<cdot>v id_subst}"

lemma subst_domain_id_subst [simp]: "subst_domain id_subst = {}"
  unfolding subst_domain_def
  by simp

abbreviation subst_range :: "'subst \<Rightarrow> 'base set" where
  "subst_range \<sigma> \<equiv> var_subst \<sigma> ` subst_domain \<sigma>"

definition rename where
  "is_renaming \<rho> \<Longrightarrow> rename \<rho> x \<equiv> SOME x'. x \<cdot>v \<rho> = x' \<cdot>v id_subst"

text \<open>A renaming renames the variables of \<open>W\<close> apart from \<open>V\<close> when no variable of \<open>W\<close> is renamed into
  \<open>V\<close>.\<close>

definition renames_apart :: "'subst \<Rightarrow> 'v set \<Rightarrow> 'v set \<Rightarrow> bool" where
  "renames_apart \<rho> V W \<longleftrightarrow> is_renaming \<rho> \<and> (\<forall>y \<in> W. exists_nonground \<longrightarrow> rename \<rho> y \<notin> V)"

lemma renames_apart_mono:
  assumes "renames_apart \<rho> V W" "V' \<subseteq> V" "W' \<subseteq> W"
  shows "renames_apart \<rho> V' W'"
  using assms
  unfolding renames_apart_def
  by blast

end


subsection \<open>Properties of variable substitutions\<close>

locale subst_ext =
  variable_substitution +
  generic_subst_ext where guard = exists_nonground

locale is_renaming_imp = variable_substitution +
  assumes
    \<comment>\<open>The precondition of the assumption ensures noop substitutions\<close>
    is_renaming_imp:
      "\<And>\<rho>. exists_nonground \<Longrightarrow>
        is_renaming \<rho> \<Longrightarrow> inj (var_subst \<rho>) \<and> (\<forall>x. \<exists>x'. x \<cdot>v \<rho> = x' \<cdot>v id_subst)"
begin

lemma renaming_range_id_subst:
  assumes exists_nonground: exists_nonground and \<rho>: "is_renaming \<rho>"
  shows "x \<cdot>v \<rho> \<in> range (var_subst id_subst)"
  using is_renaming_imp[OF exists_nonground \<rho>]
  by auto

lemma obtain_renamed_variable:
  assumes "exists_nonground" "is_renaming \<rho>"
  obtains x' where "x \<cdot>v \<rho> = x' \<cdot>v id_subst"
  using renaming_range_id_subst[OF assms]
  by auto

lemma id_subst_rename [simp]:
  assumes "exists_nonground" and \<rho>: "is_renaming \<rho>"
  shows "rename \<rho> x \<cdot>v id_subst = x \<cdot>v \<rho>"
  unfolding rename_def[OF \<rho>]
  using obtain_renamed_variable[OF assms]
  by (metis (mono_tags, lifting) someI)

lemma surj_inv_renaming:
  assumes exists_nonground: "exists_nonground" and \<rho>: "is_renaming \<rho>"
  shows "surj (\<lambda>x. inv (var_subst \<rho>) (x \<cdot>v id_subst))"
  using inv_f_f is_renaming_imp[OF exists_nonground \<rho>]
  unfolding surj_def
  by metis

lemma inv_renaming:
  assumes exists_nonground: "exists_nonground" and \<rho>: "is_renaming \<rho>"
  shows "inv (var_subst \<rho>) (x \<cdot>v \<rho>) = x"
  using is_renaming_imp[OF exists_nonground \<rho>]
  by (simp add: inv_into_f_eq)

lemma inj_id_subst:
  assumes "exists_nonground"
  shows "inj (var_subst id_subst)"
  using is_renaming_id_subst is_renaming_imp[OF assms]
  by blast

lemma inj_rename:
  assumes exists_nonground: exists_nonground and \<rho>: "is_renaming \<rho>"
  shows "inj (rename \<rho>)"
proof (rule injI)
  fix x y
  assume "rename \<rho> x = rename \<rho> y"

  then have "x \<cdot>v \<rho> = y \<cdot>v \<rho>"
    using id_subst_rename[OF exists_nonground \<rho>]
    by metis

  then show "x = y"
    using is_renaming_imp[OF exists_nonground \<rho>] inj_eq
    by meson
qed

end

text \<open>Finite sets of variables can be renamed apart. Constructions of such renamings depend on how
  fresh variables are found, e.g.\ per sort.\<close>

locale exists_renaming_apart = variable_substitution +
  assumes exists_renaming_apart:
    "\<And>V W. finite V \<Longrightarrow> finite W \<Longrightarrow> \<exists>\<rho>. renames_apart \<rho> V W"

locale base_variable_substitution =
  variable_substitution where
  apply_subst = apply_subst and subst = subst +
  generic_apply_subst_subst where
    apply_subst = apply_subst and subst = subst and guard = exists_nonground
  for
    subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base"  (infixl \<open>\<cdot>\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69)
begin

text \<open>A variable as an expression is its image under the identity substitution. Without variables
  this image says nothing, so an expression is a variable only if there are variables.\<close>

abbreviation (input) Var where
  "Var x \<equiv> x \<cdot>v id_subst"

abbreviation is_Var where
  "is_Var e \<equiv> \<exists>x. e = Var x \<and> exists_nonground"

sublocale generic_comp_subst_iff where guard = exists_nonground
proof unfold_locales
  fix x \<sigma> \<sigma>'
  assume exists_nonground

  then show "x \<cdot>v \<sigma> \<odot> \<sigma>' = x \<cdot>v \<sigma> \<cdot> \<sigma>'"
    by (metis comp_subst.action_compatibility apply_subst_subst)
qed

end

locale subst_reflects_variables = base_variable_substitution +
  assumes subst_to_var_imp_var: "\<And>e \<sigma> x. e \<cdot> \<sigma> = x \<cdot>v id_subst \<Longrightarrow> \<exists>y. e = y \<cdot>v id_subst"

locale based_variable_substitution =
  based_abstract_substitution +
  base: base_variable_substitution where is_ground = base_is_ground and subst = base_subst

context base_variable_substitution
begin

sublocale based_variable_substitution where
  base_subst = subst and base_is_ground = is_ground
  by unfold_locales auto

end

end
