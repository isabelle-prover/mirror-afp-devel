theory Metalogic_Nonground_Term
  imports
    Metalogic_Term_Node
    Sorted_Free_Term.Sorted_Free_Term_Unification
    Metalogic_ProofChecker.Term
begin


section \<open>Metalogic terms and types as sorted free terms\<close>

text \<open>We instantiate the free-term unification and substitution-update locales for Metalogic
  expressions: free variables @{const Fv} in a bound-variable context form the variable type @{text
  ml_var}, and all other constructors are nodes.\<close>

type_synonym ml_expr = "Core.typ + (Core.typ list \<times> Core.term)"

type_synonym ml_var = "Core.typ list \<times> Core.variable \<times> Core.typ"

type_synonym ml_expr_node = "Core.term ml_node"

type_synonym ml_subst = "ml_var \<Rightarrow> Core.term"

fun ml_var_sort :: "ml_var \<Rightarrow> ml_sort" where
  "ml_var_sort (Ts, _, _) = ML_Term_Sort Ts"

fun ml_return :: "ml_var \<Rightarrow> ml_expr" where
  "ml_return (Ts, v, T) = Inr (Ts, Fv v T)"

fun ml_Node :: "ml_expr_node \<Rightarrow> ml_expr" where
  "ml_Node (ML_Ty_Node \<kappa> Us) = Inl (Ty \<kappa> Us)"
| "ml_Node (ML_Tv_Node v S) = Inl (Tv v S)"
| "ml_Node (ML_Ct_Node Ts s T) = Inr (Ts, Ct s T)"
| "ml_Node (ML_Bv_Node Ts i) = Inr (Ts, Bv i)"
| "ml_Node (ML_Abs_Node Ts T t) = Inr (Ts, Abs T t)"
| "ml_Node (ML_App_Node Ts t u) = Inr (Ts, t $ u)"

fun ml_out :: "ml_expr \<Rightarrow> ml_var + ml_expr_node" where
  "ml_out (Inl (Ty \<kappa> Us)) = Inr (ML_Ty_Node \<kappa> Us)"
| "ml_out (Inl (Tv v S)) = Inr (ML_Tv_Node v S)"
| "ml_out (Inr (Ts, Ct s T)) = Inr (ML_Ct_Node Ts s T)"
| "ml_out (Inr (Ts, Fv v T)) = Inl (Ts, v, T)"
| "ml_out (Inr (Ts, Bv i)) = Inr (ML_Bv_Node Ts i)"
| "ml_out (Inr (Ts, Abs T t)) = Inr (ML_Abs_Node Ts T t)"
| "ml_out (Inr (Ts, t $ u)) = Inr (ML_App_Node Ts t u)"

fun ml_expr_size :: "ml_expr \<Rightarrow> nat" where
  "ml_expr_size (Inl T) = size T"
| "ml_expr_size (Inr (_, t)) = size t"

fun ml_subst_term :: "ml_subst \<Rightarrow> Core.typ list \<Rightarrow> Core.term \<Rightarrow> Core.term" where
  "ml_subst_term \<sigma> Ts (Ct s T) = Ct s T"
| "ml_subst_term \<sigma> Ts (Fv v T) = \<sigma> (Ts, v, T)"
| "ml_subst_term \<sigma> Ts (Bv i) = Bv i"
| "ml_subst_term \<sigma> Ts (Abs T t) = Abs T (ml_subst_term \<sigma> (T # Ts) t)"
| "ml_subst_term \<sigma> Ts (t $ u) = ml_subst_term \<sigma> Ts t $ ml_subst_term \<sigma> Ts u"

fun ml_apply :: "ml_var \<Rightarrow> ml_subst \<Rightarrow> ml_expr" where
  "ml_apply (Ts, v, T) \<sigma> = Inr (Ts, \<sigma> (Ts, v, T))"

fun ml_id :: ml_subst where
  "ml_id (_, v, T) = Fv v T"

fun ml_comp :: "ml_subst \<Rightarrow> ml_subst \<Rightarrow> ml_subst" where
  "ml_comp \<sigma> \<tau> (Ts, v, T) = ml_subst_term \<tau> Ts (\<sigma> (Ts, v, T))"

fun ml_update :: "ml_subst \<Rightarrow> ml_var \<Rightarrow> ml_expr \<Rightarrow> ml_subst" where
  "ml_update \<sigma> x (Inr (_, t)) = \<sigma>(x := t)"
| "ml_update \<sigma> x (Inl _) = \<sigma>"

lemma has_vars_ml_out [simp]: "\<exists>e x. ml_out e = Inl x"
  by (metis ml_out.simps(4))

lemma ml_subst_term_eq_subst:
  "ml_subst_term (\<lambda>(_, v, T). \<rho> v T) Ts t = Term.subst t \<rho>"
  by (induction t arbitrary: Ts) simp_all

interpretation ml: sorted_free_term_unification where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  return = ml_return and Node = ml_Node and out = ml_out and var_sort = ml_var_sort and
  subst_arrow = ml_subst_term and
  apply_subst = ml_apply and comp_subst = ml_comp and id_subst = ml_id and
  node_shape = ml_node_shape and node_args = ml_args and
  subst_of = "ml_update ml_id"
proof unfold_locales
  fix n :: ml_expr_node and \<sigma> :: ml_subst

  show
    "ml_out (ml_Node n) = Inr n"
    "ml_expr_sort (ml_Node n) = ml_node_sort n"
    "ml_apply_arrow (ml_Node n) (ml_subst_term \<sigma>) = ml_Node (ml_node_map n (ml_subst_term \<sigma>))"
    by (cases n; simp)+
next
  fix x :: ml_var and \<sigma> \<sigma>' :: ml_subst

  show
    "ml_out (ml_return x) = Inl x"
    "ml_expr_sort (ml_return x) = ml_var_sort x"
    "ml_apply_arrow (ml_return x) (ml_subst_term \<sigma>) = ml_apply x \<sigma>"
    "ml_apply x ml_id = ml_return x"
    "ml_apply x (ml_comp \<sigma> \<sigma>') = ml_apply_arrow (ml_apply x \<sigma>) (ml_subst_term \<sigma>')"
    "ml_expr_sort (ml_apply x \<sigma>) = ml_var_sort x"
    by (cases x; simp)+
next
  fix e :: ml_expr

  show "(case ml_out e of Inl x \<Rightarrow> ml_return x | Inr n \<Rightarrow> ml_Node n) = e"
    by (cases e rule: ml_out.cases) simp_all
next
  fix x y :: ml_var

  show "ml_return x = ml_return y \<longleftrightarrow> x = y"
    by (cases x; cases y) simp
next

  show "wf {(e, ml_Node n) | e n. e \<in> ml_node_to_set n}"
  proof (rule wf_child_measure[where size = ml_expr_size])
    fix e and n :: ml_expr_node
    assume "e \<in> ml_node_to_set n"

    then show "ml_expr_size e < ml_expr_size (ml_Node n)"
      by (cases n) (auto simp: ml_node_to_set_def less_Suc_eq_le intro: size_list_estimation')
  qed
next
  fix \<sigma> \<sigma>' :: ml_subst
  assume eq: "\<And>x. ml_apply x \<sigma> = ml_apply x \<sigma>'"

  show "\<sigma> = \<sigma>'"
  proof (rule ext)
    fix x :: ml_var

    show "\<sigma> x = \<sigma>' x"
      using eq[of x]
      by (cases x) simp
  qed
next
  fix x y :: ml_var and u :: ml_expr

  show
    "ml_var_sort x = ml_expr_sort u \<Longrightarrow> ml_apply x (ml_update ml_id x u) = u"
    "x \<noteq> y \<Longrightarrow> ml_apply x (ml_update ml_id y u) = ml_apply x ml_id"
    by (cases x; cases u; auto)+
qed (use has_vars_ml_out in auto)

interpretation ml: sorted_free_term_update where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  return = ml_return and Node = ml_Node and out = ml_out and var_sort = ml_var_sort and
  subst_arrow = ml_subst_term and
  apply_subst = ml_apply and comp_subst = ml_comp and id_subst = ml_id and
  subst_update = ml_update
proof unfold_locales
  fix x y :: ml_var and u :: ml_expr and \<sigma> :: ml_subst

  show
    "ml_var_sort x = ml_expr_sort u \<Longrightarrow> ml_apply x (ml_update \<sigma> x u) = u"
    "x \<noteq> y \<Longrightarrow> ml_apply x (ml_update \<sigma> y u) = ml_apply x \<sigma>"
    by (cases x; cases u; auto)+
qed

text \<open>Every type expression is built from nodes only and is therefore ground.\<close>

lemma ml_all_vars_Inl [simp]: "ml.all_vars (Inl T) = {}"
proof (induction T)
  case (Ty \<kappa> Us)

  show ?case
    using Ty.IH
      ml.all_vars_Node[of "ML_Ty_Node \<kappa> Us",
        unfolded ml_node_functor.to_set_node_args[of "ML_Ty_Node \<kappa> Us"]]
    by simp
next
  case (Tv v S)

  show ?case
    using ml.all_vars_Node[of "ML_Tv_Node v S",
      unfolded ml_node_functor.to_set_node_args[of "ML_Tv_Node v S"]]
    by simp
qed

end
