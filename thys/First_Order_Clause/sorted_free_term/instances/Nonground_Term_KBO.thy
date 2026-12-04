theory Nonground_Term_KBO
  imports
    Nonground_Term
    Knuth_Bendix_Order.KBO
begin


section \<open>The Knuth--Bendix order of the stack and of Knuth-Bendix Order\<close>

text \<open>At first-order terms, the Knuth--Bendix order of the stack
  (\<^theory>\<open>Sorted_Free_Term.Sorted_Free_Term_KBO\<close>) is the order of
  \<^theory>\<open>Knuth_Bendix_Order.KBO\<close> for the shapes as symbols with arities, the same subterm
  coefficients, and the strict and weak precedences.\<close>

lemma sum_list_scf_list: "sum_list (map g (scf_list c xs)) = (\<Sum>i<length xs. c i * g (xs ! i))"
proof (induction xs rule: rev_induct)
  case Nil

  show ?case
    by simp
next
  case (snoc x xs)

  have "(\<Sum>i<length xs. c i * g ((xs @ [x]) ! i)) = (\<Sum>i<length xs. c i * g (xs ! i))"
    by (intro sum.cong) (simp_all add: nth_append)

  then show ?case
    using snoc.IH
    by (simp add: sum_list_replicate)
qed

lemma sum_list_replicate_mset: "sum_list (replicate n M) = repeat_mset n M"
  by (induction n) simp_all

lemma sum_list_scf_list_mset:
  "sum_list (map g (scf_list c xs)) = (\<Sum>i<length xs. repeat_mset (c i) (g (xs ! i)))"
proof (induction xs rule: rev_induct)
  case Nil

  show ?case
    by simp
next
  case (snoc x xs)

  have
    "(\<Sum>i<length xs. repeat_mset (c i) (g ((xs @ [x]) ! i))) =
      (\<Sum>i<length xs. repeat_mset (c i) (g (xs ! i)))"
    by (intro sum.cong) (simp_all add: nth_append)

  then show ?case
    using snoc.IH
    by (simp add: sum_list_replicate_mset)
qed

text \<open>The Knuth--Bendix order of the terms, with its weights, quasi-precedence and subterm
  coefficients as parameters.\<close>

context term_general_kbo
begin

lemma weight_eq: "term.weight t = weight_fun.weight shape_weight var_weight scf t"
proof (induction t)
  case (Var x)

  show ?case
    using term.weight_return[of x]
    by (simp add: weight_fun.weight.simps(1))
next
  case (Fun f ts)

  have
    "(\<Sum>i<length ts. scf (f, length ts) i * term.weight (ts ! i)) =
      (\<Sum>i<length ts. scf (f, length ts) i * weight_fun.weight shape_weight var_weight scf (ts ! i))"
    by (intro sum.cong) (simp_all add: Fun.IH)

  then show ?case
    using term.weight_Node[of "Node f ts"]
    by (simp add: weight_fun.weight_simp sum_list_scf_list)
qed

lemma scf_vars_ms_eq: "term.scf_vars_ms t = vars_term_ms (scf_term scf t)"
proof (induction t)
  case (Var x)

  show ?case
    using term.scf_vars_ms_return[of x]
    by simp
next
  case (Fun f ts)

  have
    "(\<Sum>i<length ts. repeat_mset (scf (f, length ts) i) (term.scf_vars_ms (ts ! i))) =
      (\<Sum>i<length ts. repeat_mset (scf (f, length ts) i) (vars_term_ms (scf_term scf (ts ! i))))"
    by (intro sum.cong) (simp_all add: Fun.IH)

  then show ?case
    using term.scf_vars_ms_Node[of "Node f ts"]
    by (simp del: mset_map add: sum_mset_sum_list sum_list_scf_list_mset)
qed

lemma kbo_eq_kbo:
  "term.kbo s t =
    kbo.kbo shape_weight var_weight scf (\<lambda>f. term.least (f, 0))
      (\<lambda>sh sh'. sh' \<prec>\<^sub>p sh) (\<lambda>sh sh'. sh' \<preceq>\<^sub>p sh) s t"
proof (induction s arbitrary: t)
  case (Var y)

  show ?case
    unfolding term.kbo.simps[of "Var y" t] kbo.kbo.simps[of _ _ _ _ _ _ "Var y" t]
    by (cases t) (auto simp: weight_eq scf_vars_ms_eq)
next
  case (Fun f ss)

  show ?case
    unfolding term.kbo.simps[of "Fun f ss" t] kbo.kbo.simps[of _ _ _ _ _ _ "Fun f ss" t]
    using Fun.IH
    by (cases t) (auto simp: weight_eq scf_vars_ms_eq intro!: lex_ext_unbounded_cong)
qed

end

end
