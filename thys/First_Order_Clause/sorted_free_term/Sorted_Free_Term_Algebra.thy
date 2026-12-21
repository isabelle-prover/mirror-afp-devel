theory Sorted_Free_Term_Algebra
  imports Sorted_Free_Term_Type_System
begin


section \<open>Structures given by operations\<close>

text \<open>An operation for every shape evaluates the free terms: a term is folded with the values of
  its variables and the operations. A constant type has the values that
  \<^term>\<open>const_elements\<close> gives, and a type that is an expression has the values that
  \<^term>\<open>elements\<close> gives for the value of the expression. Every value is a valid value of
  every variable.\<close>

locale sorted_free_term_operations =
  sorted_free_term_type_system where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and sig = sig
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    sig :: "'shape \<Rightarrow> ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set" +
  fixes
    operation :: "'shape \<Rightarrow> 'val list \<Rightarrow> 'val" and
    elements :: "'val \<Rightarrow> 'val set" and
    const_elements :: "'const \<Rightarrow> 'val set"
begin

definition eval :: "'t \<Rightarrow> ('v \<Rightarrow> 'val) \<Rightarrow> 'val" where
  "eval t \<alpha> = term_fold \<alpha> operation t"

definition type_elements :: "'const + 't \<Rightarrow> ('v \<Rightarrow> 'val) \<Rightarrow> 'val set" where
  "type_elements \<tau> \<alpha> = (case \<tau> of Inl c \<Rightarrow> const_elements c | Inr \<tau>' \<Rightarrow> elements (eval \<tau>' \<alpha>))"

definition has_type :: "('v \<Rightarrow> 'val) \<Rightarrow> 'val \<Rightarrow> 'const + 't \<Rightarrow> bool" where
  "has_type \<alpha> a \<tau> \<longleftrightarrow> a \<in> type_elements \<tau> \<alpha>"

definition is_valid_value :: "'v \<Rightarrow> 'val \<Rightarrow> bool" where
  "is_valid_value x a \<longleftrightarrow> True"

lemma eval_return [simp]:
  assumes vars_exist
  shows "eval (return x) \<alpha> = \<alpha> x"
  using assms
  by (simp add: eval_def)

lemma eval_Node [simp]:
  "eval (Node n) \<alpha> = operation (node_shape n) (map (\<lambda>t. eval t \<alpha>) (node_args n))"
  by (simp add: eval_def)

lemma type_elements_Inl [simp]: "type_elements (Inl c) \<alpha> = const_elements c"
  by (simp add: type_elements_def)

lemma type_elements_Inr [simp]: "type_elements (Inr \<tau>) \<alpha> = elements (eval \<tau> \<alpha>)"
  by (simp add: type_elements_def)

text \<open>The value of an instance is the value of the term under the values of the substitution. This
  and the next two facts are the laws of \<^locale>\<open>evaluation\<close> and \<^locale>\<open>typed_evaluation\<close>,
  proved for the terms; they are named apart from the laws, which carry the same names.\<close>

lemma term_eval_subst: "eval (t \<cdot>t \<sigma>) \<alpha> = eval t (\<lambda>x. eval (x \<cdot>v \<sigma>) \<alpha>)"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by (simp add: subst_return)
next
  case (Node n)

  then show ?case
    by (simp add: to_set_node_args comp_def cong: map_cong)
qed

lemma term_eval_cong:
  assumes "\<And>x. x \<in> all_vars t \<Longrightarrow> \<alpha> x = \<alpha>' x"
  shows "eval t \<alpha> = eval t \<alpha>'"
  using assms
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    by (simp add: all_vars_return)
next
  case (Node n)

  have "eval t \<alpha> = eval t \<alpha>'" if "t \<in> set (node_args n)" for t
    using Node that all_vars_Node to_set_node_args
    by blast

  then show ?case
    by (simp cong: map_cong)
qed

lemma type_elements_subst:
  "type_elements (\<tau> \<cdot>\<tau> \<sigma>) \<alpha> = type_elements \<tau> (\<lambda>x. eval (x \<cdot>v \<sigma>) \<alpha>)"
proof (cases \<tau>)
  case (Inl c)

  then show ?thesis
    by simp
next
  case (Inr \<tau>')

  then show ?thesis
    by (simp add: term_eval_subst)
qed

end

text \<open>A structure given by operations for a signature: every operation respects every declaration
  of its shape. If the bound variables of a declaration have the values of the arguments, and the
  arguments have values of the argument types, then the value of the operation is a value of the
  result type.\<close>

locale sorted_free_term_algebra =
  sorted_free_term_operations +
  assumes operation_respects_sig:
    "\<And>sh xs As B vs \<alpha>. (xs, As, B) \<in> sig sh \<Longrightarrow>
      list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs \<Longrightarrow>
      list_all2 (\<lambda>A v. v \<in> type_elements A \<alpha>) As vs \<Longrightarrow>
      operation sh vs \<in> type_elements B \<alpha>"
begin

sublocale_ext typed_valuation where
  eval = eval and is_valid_value = is_valid_value and has_type = has_type
  via base_typed_substitution
  by
    unfold_locales
    (auto simp: term_eval_subst is_valid_value_def apply_subst_id_subst
      exists_nonground_iff_vars_exist intro: term_eval_cong)

text \<open>A well-typed term has a value of its type, if its variables and the variables they depend
  on have values of their types.\<close>

lemma term_eval_welltyped:
  assumes
    "\<V> \<turnstile> t : \<tau>"
    "typed_valuation_on (dependency_closure \<V> (all_vars t)) \<V> \<alpha>"
  shows "has_type \<alpha> (eval t \<alpha>) \<tau>"
  using assms
proof (induction t arbitrary: \<tau> rule: term_induct)
  case (return x \<tau>)

  have "x \<in> dependency_closure \<V> (all_vars (return x))"
    using return(1) all_vars_return subset_dependency_closure
    by blast

  moreover have "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"
    using return apply_subst_id_subst
    by simp

  ultimately have "has_type \<alpha> (\<alpha> x) \<tau>"
    using return(3)
    unfolding typed_valuation_on_def
    by blast

  then show ?case
    using return(1)
    by simp
next
  case (Node n \<tau>)

  obtain \<tau>s where
    \<tau>s: "list_all2 (welltyped \<V>) (node_args n) \<tau>s" and
    declares: "declares n \<tau>s \<tau>"
    using Node.prems(1)
    unfolding welltyped_Node_iff
    by blast

  then obtain xs As B \<sigma> where
    sig: "(xs, As, B) \<in> sig (node_shape n)" and
    xs: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    As: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As" and
    B: "\<tau> = B \<cdot>\<tau> \<sigma>"
    unfolding declares_def
    by blast

  have "dependency_closure \<V> (all_vars t) \<subseteq> dependency_closure \<V> (all_vars (Node n))"
    if "t \<in> set (node_args n)" for t
    using that all_vars_Node to_set_node_args
    by (auto intro: dependency_closure_mono)

  then have args: "has_type \<alpha> (eval t \<alpha>) \<tau>'"
    if "t \<in> set (node_args n)" "\<V> \<turnstile> t : \<tau>'" for t \<tau>'
    using Node.IH[of t \<tau>'] Node.prems(2) that to_set_node_args
    unfolding typed_valuation_on_def
    by blast

  have "list_all2 (\<lambda>t \<tau>'. has_type \<alpha> (eval t \<alpha>) \<tau>') (node_args n) \<tau>s"
    using \<tau>s args
    by (auto elim: list.rel_mono_strong)

  then have arg_values:
    "list_all2 (\<lambda>A v. v \<in> type_elements A (\<lambda>y. eval (y \<cdot>v \<sigma>) \<alpha>)) As
      (map (\<lambda>t. eval t \<alpha>) (node_args n))"
    unfolding As
    by (auto simp: list.rel_map has_type_def type_elements_subst list_all2_conv_all_nth)

  have arg_bindings:
    "list_all2 (\<lambda>x v. pred_option (\<lambda>y. eval (y \<cdot>v \<sigma>) \<alpha> = v) x) xs
      (map (\<lambda>t. eval t \<alpha>) (node_args n))"
    using xs
    by (auto simp: list.rel_map elim: list.rel_mono_strong option.pred_mono_strong)

  have
    "operation (node_shape n) (map (\<lambda>t. eval t \<alpha>) (node_args n)) \<in>
      type_elements B (\<lambda>y. eval (y \<cdot>v \<sigma>) \<alpha>)"
    using operation_respects_sig[OF sig arg_bindings arg_values] .

  then show ?case
    unfolding B
    by (simp add: has_type_def type_elements_subst)
qed

sublocale_ext typed_evaluation
  via typed_valuation
proof unfold_locales

  show "has_type \<alpha> a (\<tau> \<cdot>\<tau> \<sigma>) \<longleftrightarrow> has_type (\<lambda>y. eval (y \<cdot>v \<sigma>) \<alpha>) a \<tau>" for \<tau> \<sigma> \<alpha> a
    by (simp add: has_type_def type_elements_subst)
next

  show "has_type \<alpha> (eval t \<alpha>) \<tau>"
    if "\<V> \<turnstile> t : \<tau>" "typed_valuation_on (dependency_closure \<V> (all_vars t)) \<V> \<alpha>"
    for \<V> t \<tau> \<alpha>
    using that
    by (rule term_eval_welltyped)
qed

lemma const_elements_nonempty_if_nonempty_types:
  assumes
    nonempty: nonempty_types and
    vars_exist: vars_exist and
    \<beta>: "type_sort (var_sort \<beta>) = None"
  shows "const_elements \<kappa> \<noteq> {}"
proof -

  let ?\<V> = "Map.empty(\<beta> \<mapsto> Inl \<kappa>)"

  have "?\<V> \<turnstile> \<beta> \<cdot>v id_subst : Inl \<kappa>"
    unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
    using \<beta>
    by (simp add: fits_def)

  moreover have "typed_valuation_on (dependency_closure ?\<V> (type.vars (Inl \<kappa>))) ?\<V> \<alpha>" for \<alpha>
    by (simp add: typed_valuation_on_def dependency_closure_def)

  ultimately obtain a where "has_type undefined a (Inl \<kappa>)"
    using nonempty_typesD[OF nonempty]
    by blast

  then show ?thesis
    by (force simp: has_type_def)
qed

lemma elements_nonempty_if_nonempty_types:
  assumes
    nonempty: nonempty_types and
    vars_exist: vars_exist and
    \<beta>: "type_sort (var_sort \<beta>) = None" and
    x: "type_sort (var_sort x) = Some (var_sort \<beta>)" and
    v: "v \<in> const_elements \<kappa>"
  shows "elements v \<noteq> {}"
proof -

  let ?\<V> = "Map.empty(\<beta> \<mapsto> Inl \<kappa>, x \<mapsto> Inr (return \<beta>))"

  have x_neq_\<beta>: "x \<noteq> \<beta>"
    using \<beta> x
    by auto

  have return_\<beta>: "?\<V> \<turnstile> return \<beta> : Inl \<kappa>"
    unfolding welltyped_return_iff[OF vars_exist]
    using \<beta> x_neq_\<beta>
    by (force simp: fits_def)

  then have "?\<V> \<turnstile> x \<cdot>v id_subst : Inr (return \<beta>)"
    unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist, of _ x]
    using x
    by (force simp: fits_def sort_return[OF vars_exist])

  moreover have "dependency_closure ?\<V> (type.vars (Inr (return \<beta>))) = {\<beta>}"
    using dependency_closure_return[OF return_\<beta>]
    by (auto simp: all_vars_return[OF vars_exist] dependency_closure_def)

  moreover have "typed_valuation_on {\<beta>} ?\<V> (\<lambda>_. v)"
    unfolding typed_valuation_on_def apply_subst_id_subst[OF vars_exist]
    using return_\<beta> v
    by (force simp: is_valid_value_def has_type_def)

  ultimately obtain a where "has_type (\<lambda>_. v) a (Inr (return \<beta>))"
    using nonempty_typesD[OF nonempty]
    by metis

  then show ?thesis
    using vars_exist
    by (auto simp: has_type_def)
qed

text \<open>Conversely, the types of an algebra with non-empty carriers are non-empty.\<close>

lemma nonempty_types_if_elements_nonempty:
  assumes "\<And>c. const_elements c \<noteq> {}" "\<And>v. elements v \<noteq> {}"
  shows nonempty_types
proof (rule nonempty_typesI)
  fix x \<tau> \<alpha>

  show "\<exists>a. is_valid_value x a \<and> has_type \<alpha> a \<tau>"
    using assms
    by (auto simp: has_type_def is_valid_value_def type_elements_def split: sum.splits)
qed

text \<open>Over two levels of sorts, the carriers of the constants suffice, and those of their values
  where a variable has a sort with types: the type of a variable is a constant, or an expression
  whose type is a constant.\<close>

lemma nonempty_types_if_carriers_nonempty:
  assumes
    vars_exist: vars_exist and
    two_level_sorts: "\<forall>s s'. type_sort s = Some s' \<longrightarrow> type_sort s' = None" and
    const_elements: "\<And>\<kappa>. const_elements \<kappa> \<noteq> {}" and
    elements:
      "\<And>x \<kappa> v. type_sort (var_sort x) \<noteq> None \<Longrightarrow> v \<in> const_elements \<kappa> \<Longrightarrow> elements v \<noteq> {}"
  shows nonempty_types
proof (rule nonempty_typesI)
  fix \<V> x \<tau> \<alpha>
  assume
    x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and
    typed: "typed_valuation_on (dependency_closure \<V> (type.vars \<tau>)) \<V> \<alpha>"

  show "\<exists>a. is_valid_value x a \<and> has_type \<alpha> a \<tau>"
  proof (cases \<tau>)
    case (Inl \<kappa>)

    then show ?thesis
      using const_elements[of \<kappa>]
      by (auto simp: is_valid_value_def has_type_def)
  next
    case (Inr \<tau>\<^sub>1)

    then obtain \<kappa> where \<tau>\<^sub>1: "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>" and kind: "is_kind \<kappa>"
      using x
      unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
      by blast

    obtain c where \<kappa>: "\<kappa> = Inl c"
      using isl_if_is_kind[OF two_level_sorts kind]
      by (auto simp: isl_def)

    have sort: "type_sort (var_sort x) \<noteq> None"
      using x Inr
      unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist] fits_def
      by simp

    have "has_type \<alpha> (eval \<tau>\<^sub>1 \<alpha>) \<kappa>"
      using \<tau>\<^sub>1 typed
      by (simp add: Inr term_eval_welltyped)

    then have "eval \<tau>\<^sub>1 \<alpha> \<in> const_elements c"
      unfolding \<kappa>
      by (simp add: has_type_def)

    then show ?thesis
      using elements[OF sort]
      unfolding Inr
      by (auto simp: is_valid_value_def has_type_def)
  qed
qed

end

end
