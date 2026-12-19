theory Sorted_Free_Term_Algebra_Context
  imports
    Sorted_Free_Term_Algebra
    Sorted_Free_Term_Context
    Abstract_Critical_Pairs.Evaluation_Kernel
begin


section \<open>Structures given by operations respect contexts\<close>

text \<open>The value of a node is the operation of its shape on the values of its arguments. So the
  value of a term in a context is determined by the value of the term: replacing the term by one
  of the same sort and value changes neither the shapes nor the other arguments of the frames.\<close>

locale_ext sorted_free_term_operations_context =
  sorted_free_term_operations +
  sorted_free_term_context
  via rigid_sorted_free_term
begin

lemma eval_plug_cong:
  assumes
    t: "term_sort t = hole_sort f" and
    t': "term_sort t' = hole_sort f" and
    eval: "eval t \<alpha> = eval t' \<alpha>"
  shows "eval (Node (plug f t)) \<alpha> = eval (Node (plug f t')) \<alpha>"
proof -

  let ?n = "plug f t" and ?i = "frame_index f"

  have i: "?i < length (node_args ?n)"
    using frame_index_plug[OF t] .

  have arg: "node_args ?n ! ?i = t"
    using node_args_plug[OF t] .

  have plug: "plug f t' = node_update ?n ?i t'"
    using plug_node_frame[OF i, of t'] node_frame_plug[OF t] t' t arg
    by simp

  have sort: "term_sort t' = term_sort (node_args ?n ! ?i)"
    using t t' arg
    by simp

  have "map (\<lambda>t. eval t \<alpha>) (node_args (plug f t')) = map (\<lambda>t. eval t \<alpha>) (node_args ?n)"
    using eval arg i
    unfolding plug node_args_update[OF i sort] map_update
    by (simp add: list_update_same_conv)

  then show ?thesis
    unfolding eval_Node plug node_shape_update[OF i sort]
    by argo
qed

lemma eval_apply_context_cong:
  assumes
    c: "context_fits c (term_sort t)" and
    t': "term_sort t' = term_sort t" and
    eval: "eval t \<alpha> = eval t' \<alpha>"
  shows "eval c\<langle>t\<rangle>\<^sub>s \<alpha> = eval c\<langle>t'\<rangle>\<^sub>s \<alpha>"
  using c
proof (induction c rule: context_fits_induct)
  case Nil

  then show ?case
    using eval
    by simp
next
  case (Cons f c)

  have "term_sort c\<langle>t'\<rangle>\<^sub>s = hole_sort f"
    using Cons.hyps t' term_sort_apply_context
    by simp

  then show ?case
    using eval_plug_cong[OF Cons.hyps(2) _ Cons.IH]
    by simp
qed

end


subsection \<open>The kernel on the ground terms of a view\<close>

text \<open>For the terms of a view with contexts, the kernel of the values of the ground terms is
  compatible with the ground contexts. So a structure given by operations is a structure whose
  kernel is a congruence (\<^locale>\<open>kernel_congruence\<close>), with or without variables.\<close>

locale sorted_free_term_algebra_context_view_grounding =
  sorted_free_term_algebra +
  sorted_free_term_context_view_grounding
begin

sublocale sorted_free_term_operations_context
  by unfold_locales

sublocale all_vars.view: evaluation_kernel where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  base_subst = "(\<cdot>ts)" and base_vars = all_vars and base_is_ground = is_ground and
  is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
  subst_to_view = subst_to_view and subst_from_view = subst_from_view and
  to_ground = view_to_ground and from_ground = view_from_ground and
  eval = eval and is_valid_value = is_valid_value
  by unfold_locales

sublocale all_vars.view: kernel_congruence where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  base_subst = "(\<cdot>ts)" and base_vars = all_vars and base_is_ground = is_ground and
  is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
  subst_to_view = subst_to_view and subst_from_view = subst_from_view and
  to_ground = view_to_ground and from_ground = view_from_ground and
  eval = eval and is_valid_value = is_valid_value
proof unfold_locales

  show "ground.view.compatible_with_context all_vars.view.kernel"
    unfolding ground.view.compatible_with_context_def
  proof (intro allI impI)
    fix t t' c
    assume "(t, t') \<in> all_vars.view.kernel"

    then have eval:
      "eval (from (view_from_ground t)) undefined = eval (from (view_from_ground t')) undefined"
      unfolding all_vars.view.kernel_def all_vars.view.term_value_def
      by simp

    have fits:
      "context_fits (context_from (view_context_from_ground c))
        (term_sort (from (view_from_ground t)))"
      using fits_view_context[of "from (view_from_ground t)" "view_context_from_ground c"]
      by simp

    have sort: "term_sort (from (view_from_ground t')) = term_sort (from (view_from_ground t))"
      by simp

    have "all_vars.view.term_value c\<langle>t\<rangle>\<^sub>G = all_vars.view.term_value c\<langle>t'\<rangle>\<^sub>G"
      using eval_apply_context_cong[OF fits sort eval]
      unfolding
        all_vars.view.term_value_def view.apply_context.from_ground_operation
        from_view_apply_context .

    then show "(c\<langle>t\<rangle>\<^sub>G, c\<langle>t'\<rangle>\<^sub>G) \<in> all_vars.view.kernel"
      unfolding all_vars.view.kernel_def
      by simp
  qed
qed

end

end
