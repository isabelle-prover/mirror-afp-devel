theory Sorted_Free_Term_Renaming_Apart
  imports Sorted_Free_Term_Unification
begin


section \<open>Unification after renaming apart\<close>

text \<open>The unifier below renames the second side apart from the first with a renaming of @{locale
  sorted_renaming_apart}: every sort has infinitely many variables, so finite sets of variables can
  be renamed apart. No renaming is fixed, so the unifier takes the renaming as an argument.\<close>

locale sorted_free_term_renaming_apart =
  sorted_free_term_unification where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst +
  sorted_renaming_apart where
    subst = "(\<cdot>t)" and is_ground = is_ground and vars = vars and all_vars = all_vars and
    expr_sort = term_sort and base_sort = term_sort and base_subst = "(\<cdot>t)" and
    base_is_ground = is_ground and var_sort = var_sort and id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

text \<open>The most general unifier after renaming apart: rename the second side with the given
  substitution, run the structural unifier, and prefix the result for the second side with the
  renaming. Soundness is unconditional. Completeness asks that the substitution renames a finite
  variable superset of the second side apart from one of the first side: the witnessing substitution
  is the update of the identity on these finitely many variables.\<close>

definition mgu_renamed_apart :: "'subst \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> ('subst \<times> 'subst) option" where
  "mgu_renamed_apart \<rho> s t = map_option (\<lambda>\<mu>. (\<mu>, \<rho> \<odot> \<mu>)) (mgu s (t \<cdot>t \<rho>))"

lemma mgu_renamed_apart_sound:
  assumes "mgu_renamed_apart \<rho> s t = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)"
  shows "s \<cdot>t \<mu>\<^sub>1 = t \<cdot>t \<mu>\<^sub>2"
proof -

  obtain \<mu> where
    \<mu>: "mgu s (t \<cdot>t \<rho>) = Some \<mu>" and
    \<mu>\<^sub>1: "\<mu>\<^sub>1 = \<mu>" and
    \<mu>\<^sub>2: "\<mu>\<^sub>2 = \<rho> \<odot> \<mu>"
    using assms
    unfolding mgu_renamed_apart_def
    by blast

  have "is_imgu \<mu> {{s, t \<cdot>t \<rho>}}"
    using \<mu> mgu_sound
    by blast

  then have "s \<cdot>t \<mu> = t \<cdot>t \<rho> \<cdot>t \<mu>"
    by (rule is_imgu_unifies_pair)

  then show ?thesis
    unfolding \<mu>\<^sub>1 \<mu>\<^sub>2 subst_comp_subst .
qed

lemma mgu_renamed_apart_complete:
  assumes
    finite_V: "finite V" and
    finite_W: "finite W" and
    vars_s: "all_vars s \<subseteq> V" and
    vars_t: "all_vars t \<subseteq> W" and
    apart: "renames_apart \<rho> V W" and
    unifier: "s \<cdot>t \<sigma> = t \<cdot>t \<tau>"
  obtains \<mu>\<^sub>1 \<mu>\<^sub>2 \<delta> where
    "mgu_renamed_apart \<rho> s t = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)"
    "\<And>x. x \<in> V \<Longrightarrow> exists_nonground \<Longrightarrow> x \<cdot>v \<mu>\<^sub>1 \<odot> \<delta> = x \<cdot>v \<sigma>"
    "\<And>x. x \<in> W \<Longrightarrow> exists_nonground \<Longrightarrow> x \<cdot>v \<mu>\<^sub>2 \<odot> \<delta> = x \<cdot>v \<tau>"
proof -

  have \<rho>: "is_renaming \<rho>" and apart_W: "\<And>y. y \<in> W \<Longrightarrow> exists_nonground \<Longrightarrow> rename \<rho> y \<notin> V"
    using apart
    unfolding renames_apart_def
    by blast+

  define f where "f x = (if x \<in> V then x \<cdot>v \<sigma> else inv_into W (rename \<rho>) x \<cdot>v \<tau>)" for x

  have finite: "finite (V \<union> rename \<rho> ` W)"
    using finite_V finite_W
    by blast

  obtain \<delta> where
    \<delta>: "\<And>x. x \<in> V \<union> rename \<rho> ` W \<Longrightarrow> exists_nonground \<Longrightarrow> var_sort x = term_sort (f x) \<Longrightarrow>
      x \<cdot>v \<delta> = f x"
    using obtain_subst_updates[OF finite, where f = f and \<sigma> = id_subst]
    by metis

  have \<delta>_V: "x \<cdot>v \<delta> = x \<cdot>v \<sigma>" if x: "x \<in> V" and exists_nonground: exists_nonground for x
  proof -

    have valid: "var_sort x = term_sort (f x)"
      unfolding f_def
      using x sort_apply_subst[OF exists_nonground]
      by simp

    have "x \<cdot>v \<delta> = f x"
      by (rule \<delta>[OF _ exists_nonground valid]) (simp add: x)

    then show ?thesis
      unfolding f_def
      using x
      by simp
  qed

  have \<delta>_W: "rename \<rho> y \<cdot>v \<delta> = y \<cdot>v \<tau>" if y: "y \<in> W" and exists_nonground: exists_nonground for y
  proof -

    have "inj_on (rename \<rho>) W"
      using inj_rename[OF exists_nonground \<rho>] subset_UNIV
      by (rule inj_on_subset)

    then have inv: "inv_into W (rename \<rho>) (rename \<rho> y) = y"
      using y
      by (rule inv_into_f_f)

    have not_V: "rename \<rho> y \<notin> V"
      using apart_W[OF y exists_nonground] .

    have valid: "var_sort (rename \<rho> y) = term_sort (f (rename \<rho> y))"
      unfolding f_def
      using not_V inv rename_sort[OF exists_nonground \<rho>] sort_apply_subst[OF exists_nonground]
      by simp

    have "rename \<rho> y \<cdot>v \<delta> = f (rename \<rho> y)"
      by (rule \<delta>[OF _ exists_nonground valid]) (simp add: y)

    then show ?thesis
      unfolding f_def
      using not_V inv
      by simp
  qed

  have agree_W: "y \<cdot>v \<rho> \<odot> \<delta> = y \<cdot>v \<tau>" if y: "y \<in> W" and exists_nonground: exists_nonground for y
  proof -

    have vars_exist: vars_exist
      using exists_nonground
      unfolding exists_nonground_iff_vars_exist .

    have "y \<cdot>v \<rho> \<odot> \<delta> = y \<cdot>v \<rho> \<cdot>t \<delta>"
      using apply_subst.comp_subst_iff[OF vars_exist]
      by blast

    also have "\<dots> = rename \<rho> y \<cdot>v \<delta>"
      using id_subst_rename[OF exists_nonground \<rho>, of y, symmetric] vars_exist
      by (simp add: apply_subst_id_subst subst_return)

    also have "\<dots> = y \<cdot>v \<tau>"
      using \<delta>_W[OF y exists_nonground] .

    finally show ?thesis .
  qed

  have "s \<cdot>t \<delta> = s \<cdot>t \<sigma>"
  proof (rule subst_eq)
    fix x
    assume x: "x \<in> all_vars s"

    then have exists_nonground
      using is_ground_imp
      by blast

    then show "x \<cdot>v \<delta> = x \<cdot>v \<sigma>"
      using \<delta>_V vars_s x
      by blast
  qed

  moreover have "t \<cdot>t \<rho> \<cdot>t \<delta> = t \<cdot>t \<tau>"
    using agree_W vars_t
    by (rule subst_subst_eq_subst)

  ultimately have unifier': "s \<cdot>t \<delta> = t \<cdot>t \<rho> \<cdot>t \<delta>"
    using unifier
    by simp

  obtain \<mu> where \<mu>: "mgu s (t \<cdot>t \<rho>) = Some \<mu>"
    using mgu_complete[OF unifier']
    by blast

  have mgu_renamed_apart: "mgu_renamed_apart \<rho> s t = Some (\<mu>, \<rho> \<odot> \<mu>)"
    unfolding mgu_renamed_apart_def \<mu>
    by simp

  have absorb: "\<mu> \<odot> \<delta> = \<delta>"
    using mgu_sound[OF \<mu>] unifier'
    unfolding is_imgu_two_iff
    by blast

  have "x \<cdot>v \<mu> \<odot> \<delta> = x \<cdot>v \<sigma>" if "x \<in> V" and exists_nonground for x
    using \<delta>_V[OF that] absorb
    by simp

  moreover have "y \<cdot>v \<rho> \<odot> \<mu> \<odot> \<delta> = y \<cdot>v \<tau>" if "y \<in> W" and exists_nonground for y
    using agree_W[OF that] absorb assoc
    by simp

  ultimately show thesis
    using that mgu_renamed_apart
    by blast
qed

end

end
