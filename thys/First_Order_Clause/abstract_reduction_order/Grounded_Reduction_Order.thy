theory Grounded_Reduction_Order
  imports
    Abstract_Critical_Pairs.Nonground_Context
    Reduction_Order
    Grounded_Order
begin


section \<open>Orders on terms with variables\<close>

text \<open>An order on terms with variables is compatible with contexts on ground terms if its
  restriction to the ground terms is compatible with the ground contexts. Then the ground instances
  of contexts preserve the order of ground terms.\<close>

locale ground_context_compatible_order =
  grounded_order where subst = subst +
  apply_context_notation +
  apply_ground_context_notation +
  apply_context: grounding_operation where
    subst = subst and to_ground = to_ground and left_to_ground = context_to_ground and
    left_from_ground = context_from_ground and left_is_ground = context_is_ground and
    operation = apply_context and ground_operation = apply_ground_context +
  restriction: context_compatible_order where
    less = less\<^sub>G and apply_context = apply_ground_context
  for
    subst (infixl \<open>\<cdot>t\<close> 69) and
    context_to_ground and
    context_from_ground and
    context_is_ground
begin

lemma less_context_compatible:
  assumes "is_ground t\<^sub>1" "is_ground t\<^sub>2" "context_is_ground c" "t\<^sub>1 \<prec> t\<^sub>2"
  shows "c\<langle>t\<^sub>1\<rangle> \<prec> c\<langle>t\<^sub>2\<rangle>"
proof -

  have "to_ground t\<^sub>1 \<prec>\<^sub>G to_ground t\<^sub>2"
    by (simp add: assms(1,2,4))

  then have
    "(context_to_ground c)\<langle>to_ground t\<^sub>1\<rangle>\<^sub>G \<prec>\<^sub>G (context_to_ground c)\<langle>to_ground t\<^sub>2\<rangle>\<^sub>G"
    using restriction.less_context_compatible
    by blast

  then show ?thesis
    using
      assms(1,2,3) apply_context.is_ground_operation apply_context.to_ground_operation
      to_ground_less\<^sub>G
    by metis
qed

end

text \<open>For terms that are a view of base expressions keeping all variables, an order compatible
  with contexts on ground terms is stable under updating a grounding substitution at a variable of
  the terms with a smaller ground term. Base expressions are compared by the terms they view.\<close>

locale based_ground_context_compatible_order =
  based_subst_update_rewriting +
  ground_context_compatible_order
begin

abbreviation base_less where
  "base_less b b' \<equiv> is_viewable b \<and> is_viewable b' \<and> to_view b \<prec> to_view b'"

sublocale subst_update_stable_order where base_less = base_less
proof unfold_locales
  fix u x \<gamma> t

  assume
    u_is_valid: "is_valid_update x u" and
    u_is_ground: "base_is_ground u" and
    u_less: "is_viewable u \<and> is_viewable (x \<cdot>v \<gamma>) \<and> to_view u \<prec> to_view (x \<cdot>v \<gamma>)" and
    t_grounding: "is_ground (t \<cdot>t \<gamma>)" and
    x_in_t: "x \<in> vars t"

  have exists_nonground: "\<exists>t. \<not> is_ground t"
    using x_in_t term.is_ground_imp
    by blast

  have u: "from_view (to_view u) = u" and x_\<gamma>: "from_view (to_view (x \<cdot>v \<gamma>)) = x \<cdot>v \<gamma>"
    using u_less term.base.view.from_to
    by blast+

  have x_is_viewable: "is_viewable (x \<cdot>v id_subst)"
    using term.is_viewable_var_if_is_valid_update[OF exists_nonground u_is_valid] u_less
    by blast

  have u_is_ground': "is_ground (to_view u)"
    unfolding term.base.view_is_ground_eq u
    by (rule u_is_ground)

  have "base_is_ground (x \<cdot>v \<gamma>)"
    using term.vars_grounded_if_is_grounding[OF t_grounding x_in_t] .

  then have var_grounding: "is_ground (to_view (x \<cdot>v \<gamma>))"
    unfolding term.base.view_is_ground_eq x_\<gamma> .

  have "to_ground (to_view u) \<prec>\<^sub>G to_ground (to_view (x \<cdot>v \<gamma>))"
    using u_less u_is_ground' var_grounding
    by simp

  then have
    "rewrite_in_context {(to_ground (to_view u), to_ground (to_view (x \<cdot>v \<gamma>)))} \<subseteq>
      {(s, s'). s \<prec>\<^sub>G s'}"
    using restriction.less_context_compatible rewrite_in_context_def
    by auto

  moreover have "trans {(s, s'). s \<prec>\<^sub>G s'}"
    using transp_trans
    by blast

  ultimately have
    "(rewrite_in_context {(to_ground (to_view u), to_ground (to_view (x \<cdot>v \<gamma>)))})\<^sup>+ \<subseteq>
      {(s, s'). s \<prec>\<^sub>G s'}"
    by (metis trancl_id trancl_mono_subset)

  then have "to_ground (t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk>) \<prec>\<^sub>G to_ground (t \<cdot>t \<gamma>)"
    using subst_update_rewrites[OF t_grounding u_is_ground' x_in_t x_is_viewable]
    unfolding u
    by blast

  then show "t \<cdot>t \<gamma>\<lbrakk>x := u\<rbrakk> \<prec> t \<cdot>t \<gamma>"
    using
      to_ground_less\<^sub>G term.ground_subst_update[OF u_is_valid u_is_ground t_grounding] t_grounding
    by blast
qed

end

end
