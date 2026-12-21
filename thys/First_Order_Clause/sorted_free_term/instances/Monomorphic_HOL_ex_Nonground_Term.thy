theory Monomorphic_HOL_ex_Nonground_Term
  imports
    HOL_ex_Nonground_Term
begin


section \<open>Monomorphic typing of binary trees\<close>

text \<open>The shape of a node of the binary trees of HOL-ex is a constant or the application. A
  monomorphic signature gives each constant a type and the application a result type for the types
  of the function and the argument. The typing is the monomorphic typing of the free term stack,
  see @{locale sorted_free_term_monomorphic_type_system}.\<close>

text \<open>The typing keeps the types of a constant for no arguments and the types of the application
  for two arguments. So every entry of the signature that it uses has a node.\<close>

locale trm_monomorphic_type_system =
  fixes
    \<F> :: "'v + unit \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
begin

sublocale_ext trm: sorted_free_term_base_monomorphic_type_system
  via registered sorted_free_term_base, shaped_node_functor
  by unfold_locales

text \<open>The typing judgement, with the types of the signature.\<close>

abbreviation welltyped_trm (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) where
  "\<V> \<turnstile> t : \<tau> \<equiv> trm.welltyped \<V> t (Inl \<tau>)"

lemma welltyped_Var_iff: "trm.welltyped \<V> (Var x) (Inl \<tau>) \<longleftrightarrow> \<V> x = Some (Inl \<tau>)"
  by (simp add: trm.welltyped_return_Inl_iff)

lemma welltyped_Const_iff: "trm.welltyped \<V> (Const c) (Inl \<tau>) \<longleftrightarrow> \<F> (Inl c) [] = Some \<tau>"
  using trm.welltyped_Node_Inl_iff[of \<V> "Const_Node c" \<tau>]
  by simp

lemma welltyped_Comb_iff:
  "trm.welltyped \<V> (Comb M N) (Inl \<tau>) \<longleftrightarrow>
    (\<exists>\<tau>\<^sub>M \<tau>\<^sub>N. \<F> (Inr ()) [\<tau>\<^sub>M, \<tau>\<^sub>N] = Some \<tau> \<and>
      trm.welltyped \<V> M (Inl \<tau>\<^sub>M) \<and> trm.welltyped \<V> N (Inl \<tau>\<^sub>N))"
  using trm.welltyped_Node_Inl_iff[of \<V> "Comb_Node M N" \<tau>]
  by (auto simp: list_all2_Cons1)

text \<open>All trees have the one sort, so a type decides the sort, and the nodes realize the signature.\<close>

sublocale_ext trm: sorted_free_term_pi_sort_deciding_type_system
  via trm: sorted_free_term_pi_type_system
  by unfold_locales simp

end

text \<open>If every type has a ground binary tree, every variable of a ground type has a ground
  instance of its type.\<close>

locale trm_monomorphic_inhabited_type_system =
  trm_monomorphic_type_system where \<F> = \<F>
  for \<F> :: "'v + unit \<Rightarrow> 'ty list \<Rightarrow> 'ty option" +
  assumes types_have_ground_terms: "\<And>\<V> c. \<exists>t. trm.is_ground t \<and> \<V> \<turnstile> t : c"
begin

sublocale_ext trm: sorted_free_term_pi_inhabited_type_system where
  type_sort = "\<lambda>_. None" and decl = Map.empty
  via registered rigid_sorted_free_term, sorted_free_term_update, shaped_node_functor
proof unfold_locales
  fix \<V> and x :: 'v and c

  show "\<exists>t. trm.is_ground t \<and> const () t = const () x \<and> \<V> \<turnstile> t : c"
    using types_have_ground_terms[of \<V> c]
    by (simp only: const.simps simp_thms)
qed simp

end

text \<open>With infinitely many variables, the binary trees are renamed apart. Only this extension asks
  for infinitely many variables, so the typing itself holds for every type of variables.\<close>

interpretation_ext trm: sorted_free_term_base_monomorphic_typed_substitution where
  return = "Var :: 'v \<Rightarrow> 'v trm" and \<F> = \<F>
  for \<F> :: "('v :: infinite) + unit \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
  via sorted_free_term_base, shaped_node_functor
  by unfold_locales

end
