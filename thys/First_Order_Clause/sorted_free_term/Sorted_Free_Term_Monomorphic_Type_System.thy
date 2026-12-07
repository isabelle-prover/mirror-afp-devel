theory Sorted_Free_Term_Monomorphic_Type_System
  imports
    Sorted_Free_Term_Pi_Type_System
begin


section \<open>Monomorphic typing\<close>

text \<open>A monomorphic signature gives a shape a result type for each list of argument types. As a
  signature of the free term stack, it is a \<open>\<Pi>\<close>-signature with no declarations: every entry has
  constant types, no type variables and binds none of the arguments.\<close>

abbreviation mono_sig ::
  "('shape \<Rightarrow> 'const list \<Rightarrow> 'const option) \<Rightarrow> 'shape \<Rightarrow>
    ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set"
where
  "mono_sig \<F> \<equiv> pi_sig \<F> Map.empty"

lemma mem_mono_sig_iff: "(xs, As, B) \<in> mono_sig \<F> sh \<longleftrightarrow> (xs, As, B) \<in> mono_entries \<F> sh"
  by (simp add: mem_pi_sig_iff)

text \<open>A monomorphic typing of a free term stack only needs the signature: the types are constants,
  so no sort has expressions as the types of its expressions. It is the \<open>\<Pi>\<close> type system without
  declarations.\<close>

locale sorted_free_term_monomorphic_type_system =
  sorted_free_term_unification where node_shape = node_shape
  for node_shape :: "'node \<Rightarrow> 'shape" +
  fixes \<F> :: "'shape \<Rightarrow> 'const list \<Rightarrow> 'const option"
begin

sublocale sorted_free_term_pi_type_system where type_sort = "\<lambda>_. None" and decl = Map.empty
  by unfold_locales simp_all

sublocale sorted_free_term_welltyped_signature where
  type_sort = "\<lambda>_. None" and sig = "mono_sig \<F>"
  by unfold_locales (auto simp: mem_mono_sig_iff)

lemma welltyped_Inl:
  assumes "welltyped \<V> t \<tau>"
  shows "\<exists>c. \<tau> = Inl c"
  using welltyped_fits[OF assms]
  by (cases \<tau>) (simp_all add: fits_def)

lemma not_welltyped_Inr [simp]: "\<not> welltyped \<V> t (Inr \<tau>)"
  using welltyped_Inl
  by blast

lemma welltyped_return_Inl_iff:
  assumes vars_exist
  shows "welltyped \<V> (return x) (Inl c) \<longleftrightarrow> \<V> x = Some (Inl c)"
  using assms
  by (simp add: welltyped_return_iff fits_def)

lemma type_subst_env_Inl:
  "(\<lambda>x. map_option Inl (\<V> x)) \<cdot>\<V> \<sigma> = (\<lambda>x. map_option Inl (\<V> x))"
  by (rule type_subst_env_if_ground_types) auto

text \<open>A constant is a ground term of its type.\<close>

lemma ground_welltyped_constant:
  assumes "node_args n = []" "\<F> (node_shape n) [] = Some c"
  shows "is_ground (Node n)" and "\<V> \<turnstile> Node n : Inl c"
  using assms
  by (simp_all add: is_ground_Node to_set_node_args welltyped_Node_Inl_iff)

end

locale sorted_free_term_monomorphic_typed_update =
  sorted_free_term_monomorphic_type_system where node_shape = node_shape +
  sorted_free_term_update
  for node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale sorted_free_term_pi_typed_update where type_sort = "\<lambda>_. None" and decl = Map.empty
  by unfold_locales

end

text \<open>The contexts are typed: no declaration of a monomorphic signature binds an argument.\<close>

locale sorted_free_term_monomorphic_typed_context_view =
  sorted_free_term_monomorphic_type_system where node_shape = node_shape +
  sorted_free_term_context_view where node_shape = node_shape
  for node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale sorted_free_term_typed_context where type_sort = "\<lambda>_. None" and sig = "mono_sig \<F>"
  by unfold_locales

sublocale sorted_free_term_typed_context_view where type_sort = "\<lambda>_. None" and sig = "mono_sig \<F>"
  by unfold_locales (auto simp: is_unbound_frame_def mem_mono_sig_iff)

text \<open>The types are constants, so no type depends on a variable.\<close>

sublocale_ext typed.view: view_independent_types where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  welltyped = view_welltyped and is_viewable = view.is_view_sort and to_view = to and
  from_view = "from" and subst_to_view = subst_to_view and subst_from_view = subst_from_view
  via typed_substitution
  by unfold_locales (auto simp: depends_on_iff dest: welltyped_Inl)

end

text \<open>The types of the variables are inhabited, if every type has a ground term of the sort of
  every variable, for example a constant.\<close>

locale sorted_free_term_monomorphic_inhabited_type_system =
  sorted_free_term_monomorphic_typed_update +
  assumes monomorphic_types_have_ground_terms:
    "\<And>\<V> x c. \<exists>t. is_ground t \<and> term_sort t = var_sort x \<and> \<V> \<turnstile> t : Inl c"
begin

sublocale sorted_free_term_pi_inhabited_type_system where
  type_sort = "\<lambda>_. None" and decl = Map.empty
  using monomorphic_types_have_ground_terms
  by unfold_locales simp_all

end

end
