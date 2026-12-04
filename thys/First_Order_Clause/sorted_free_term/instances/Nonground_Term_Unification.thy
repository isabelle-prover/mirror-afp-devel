theory Nonground_Term_Unification
  imports Nonground_Term
begin


section \<open>The unification of the stack and of First-Order Terms\<close>

text \<open>The unification of the stack (\<^theory>\<open>Sorted_Free_Term.Sorted_Free_Term_Unification\<close>) is
  the algorithm of \<^theory>\<open>First_Order_Terms.Unification\<close>: both make the same choice in every
  step and compose their bindings in the same order.\<close>

lemma term_all_vars [simp]: "term.all_vars t = vars_term t"
proof (induction t)
  case (Var x)

  show ?case
    using term.all_vars_return[OF has_vars_term_out]
    by simp
next
  case (Fun f ts)

  then show ?case
    using term.all_vars_Node[of "Node f ts"]
    by simp
qed

lemma term_occurs_var_iff: "term.occurs_var x t \<longleftrightarrow> x \<in> vars_term t"
  using term.all_vars_def[of t]
  by auto

lemma const_unit_eq: "const () a = const () b"
  by simp

text \<open>The equations of the terms are interpreted only for the proofs below.\<close>

context
begin

interpretation "term": sorted_free_term_equations where
  apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
  node_to_set = set_term_node and map_node = term_node_map and term_sort = "const ()" and
  node_sort = "const ()" and var_sort = "const ()" and return = Var and
  Node = "case_term_node Fun" and out = term_out and apply_subst = fun_apply and
  subst_arrow = "\<lambda>\<sigma> t. t \<cdot> \<sigma>" and comp_subst = "(\<odot>)" and id_subst = Var
  by unfold_locales

lemma term_equations_subst: "term.equations.subst E \<sigma> = subst_list \<sigma> E"
  by (simp add: term.equations.subst_def term.equation.subst_def functor_encoding.encoded_map_def
      subst_list_def case_prod_beta map_prod_def split_def)

lemma term_unify_unify:
  "term.unify E (Unification.subst_of bs) = map_option Unification.subst_of (unify E bs)"
proof (induction E bs rule: unify.induct)
  case (1 bs)

  show ?case
    by (subst term.unify.simps(1)) simp
next
  case (2 f ss g ts E bs)

  show ?case
  proof (cases "decompose (Fun f ss) (Fun g ts)")
    case None

    then show ?thesis
      by (subst term.unify_Cons_Node_Node[OF term_out.simps(2) term_out.simps(2)])
        (auto simp: term.decompose_def dest: decompose_None)
  next
    case (Some us)

    then have "term.decompose (Node f ss) (Node g ts) = Some us"
      by (auto simp: term.decompose_def dest: decompose_Some)

    then show ?thesis
      using Some "2"[OF Some]
      by (subst term.unify_Cons_Node_Node[OF term_out.simps(2) term_out.simps(2)])
        (simp only: unify.simps(2) option.case)
  qed
next
  case (3 x t E bs)

  then show ?case
    by (subst term.unify_Cons_var[OF term_out.simps(1)])
      (cases "t = Var x"; cases "x \<in> vars_term t";
        simp only: unify.simps(3) term_occurs_var_iff const_unit_eq term_equations_subst
          subst_of_simps(3) subst_def fst_conv snd_conv option.map simp_thms if_True if_False)
next
  case (4 f ts x E bs)

  then show ?case
    by (subst term.unify_Cons_Node_var[OF term_out.simps(2) term_out.simps(1)])
      (cases "x \<in> vars_term (Fun f ts)";
        simp only: unify.simps(4) term_occurs_var_iff const_unit_eq term_equations_subst
          subst_of_simps(3) subst_def fst_conv snd_conv option.map simp_thms if_True if_False)
qed

end

lemma term_mgu_mgu: "term.mgu t t' = mgu t t'"
  using term_unify_unify[of "[(t, t')]" "[]"]
  by (simp add: term.mgu_def mgu_def option.case_eq_if map_option_case)

end
