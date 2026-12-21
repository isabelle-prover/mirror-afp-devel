theory Sorted_Free_Term_Algebra_Homomorphism
  imports
    Sorted_Free_Term_Algebra
    Sorted_Free_Term_Typed_Substitution
begin


section \<open>Operations along a homomorphism of signatures\<close>

text \<open>Operations for the target of a homomorphism of signatures that agree with operations for the
  source on the shapes of the source, over the same values of the types: a term has the value of
  its image, and a type has the values of its image.\<close>

locale sorted_free_term_operations_homomorphism =
  sorted_free_term_signature_homomorphism +
  sorted_free_term_operations +
  target: sorted_free_term_operations where
    node_sort = node_sort' and apply_arrow = apply_arrow' and id_arrow = id_arrow' and
    comp_arrow = comp_arrow' and out = out' and Node = Node' and apply_subst = apply_subst' and
    comp_subst = comp_subst' and node_to_set = node_to_set' and return = return' and
    subst_arrow = subst_arrow' and node_args = node_args' and type_sort = type_sort and
    sig = sig' and map_node = map_node' and term_sort = term_sort' and var_sort = var_sort and
    id_subst = id_subst' and node_shape = node_shape' and operation = operation'
  for operation' +
  assumes operation_shape_embed: "\<And>sh. operation' (shape_embed sh) = operation sh"
begin

lemma eval_embed: "target.eval (embed t) \<alpha> = eval t \<alpha>"
proof (induction t rule: term_induct)
  case (return x)

  then show ?case
    using vars_exist_iff
    by (simp add: embed_return)
next
  case (Node n)

  then show ?case
    by
      (simp add:
        embed_Node node_shape_node_embed node_args_node_embed operation_shape_embed to_set_node_args
        comp_def
        cong: map_cong)
qed

lemma type_elements_type_embed: "target.type_elements (type_embed \<tau>) \<alpha> = type_elements \<tau> \<alpha>"
  by (cases \<tau>) (simp_all add: eval_embed)

lemma has_type_type_embed: "target.has_type \<alpha> a (type_embed \<tau>) \<longleftrightarrow> has_type \<alpha> a \<tau>"
  unfolding target.has_type_def has_type_def type_elements_type_embed ..

end

text \<open>An algebra restricts along a homomorphism of signatures: if the operations of the target
  respect its signature, the operations of the source respect theirs. The restriction of its
  typed evaluation is the typed evaluation of the source.\<close>

locale_ext sorted_free_term_algebra_homomorphism =
  sorted_free_term_operations_homomorphism +
  target: sorted_free_term_algebra
  via target: sorted_free_term_operations
begin

sublocale sorted_free_term_algebra
proof unfold_locales
  fix sh xs As B vs \<alpha>
  assume
    sig: "(xs, As, B) \<in> sig sh" and
    bound: "list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs" and
    args: "list_all2 (\<lambda>A v. v \<in> type_elements A \<alpha>) As vs"

  have "(xs, List.map type_embed As, type_embed B) \<in> sig' (shape_embed sh)"
    using sig
    unfolding sig_shape_embed
    by force

  moreover have "list_all2 (\<lambda>A v. v \<in> target.type_elements A \<alpha>) (List.map type_embed As) vs"
    using args
    by (simp add: list_all2_map1 type_elements_type_embed)

  ultimately have "operation' (shape_embed sh) vs \<in> target.type_elements (type_embed B) \<alpha>"
    using bound target.operation_respects_sig
    by blast

  then show "operation sh vs \<in> type_elements B \<alpha>"
    unfolding operation_shape_embed type_elements_type_embed .
qed

sublocale_ext typed: typed_evaluation_restriction
  via typed: base_typed_substitution_homomorphism, target: typed_evaluation
  by unfold_locales

sublocale_ext typed: typed_evaluation_expansion where
  source_eval = eval and source_has_type = has_type
  via typed: typed_evaluation_restriction
proof unfold_locales

  show "typed.restrict_eval = eval"
    unfolding typed.restrict_eval_def fun_eq_iff eval_embed
    by simp

  show "typed.restrict_has_type = has_type"
    unfolding typed.restrict_has_type_def fun_eq_iff has_type_type_embed
    by simp
qed

end

end
