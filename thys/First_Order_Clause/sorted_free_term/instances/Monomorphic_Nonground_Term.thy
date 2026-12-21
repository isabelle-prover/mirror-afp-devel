theory Monomorphic_Nonground_Term
  imports
    Nonground_Term
    Monomorphic_Ground_Term
begin


section \<open>Monomorphic typing of first-order terms\<close>

text \<open>A monomorphic signature gives a symbol a result type for each list of argument types. The
  typing is the monomorphic typing of the free term stack, see
  @{locale sorted_free_term_monomorphic_type_system}. Untyped terms are the case of a single type.

  The signature of a shape is that of its symbol; the typing keeps the entries for argument lists
  of its number of arguments. The type of the term variables is no parameter type of the locale,
  so the stack holds for every such type; it has the name \<^typ>\<open>'v\<close>.\<close>

locale term_monomorphic_type_system =
  fixes \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
begin

sublocale_ext "term": sorted_free_term_base_monomorphic_type_system where
  return = "Var :: 'v \<Rightarrow> ('f, 'v) term" and \<F> = "\<F> \<circ> fst"
  via registered sorted_free_term_base, shaped_node_functor
  by unfold_locales

text \<open>The typing judgement, with the types of the signature.\<close>

abbreviation welltyped_term (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) where
  "\<V> \<turnstile> t : \<tau> \<equiv> term.welltyped \<V> t (Inl \<tau>)"

lemma welltyped_Var_iff: "term.welltyped \<V> (Var x) (Inl c) \<longleftrightarrow> \<V> x = Some (Inl c)"
  by (simp add: term.welltyped_return_Inl_iff)

lemma welltyped_Fun_iff:
  "term.welltyped \<V> (Fun f ts) (Inl \<tau>) \<longleftrightarrow>
    (\<exists>\<tau>s. \<F> f \<tau>s = Some \<tau> \<and> list_all2 (\<lambda>t \<tau>. term.welltyped \<V> t (Inl \<tau>)) ts \<tau>s)"
  using term.welltyped_Node_Inl_iff[of \<V> "Node f ts" \<tau>]
  by (fastforce dest: list_all2_lengthD)

text \<open>The ground terms have the typing for the same signature, see
  @{locale gterm_monomorphic_type_system}. A ground term has the same types as a term.\<close>

sublocale gterm_monomorphic_type_system \<F> .

lemma welltyped_term_of_gterm_iff:
  "term.welltyped \<V> (term_of_gterm t) (Inl c) \<longleftrightarrow> gterm.welltyped \<V>' t (Inl c)"
proof (induction t arbitrary: c)
  case (GFun f ts)

  have
    "list_all2 (\<lambda>t \<tau>. term.welltyped \<V> t (Inl \<tau>)) (map term_of_gterm ts) \<tau>s \<longleftrightarrow>
      list_all2 (\<lambda>t \<tau>. gterm.welltyped \<V>' t (Inl \<tau>)) ts \<tau>s" for \<tau>s
    unfolding list_all2_map1
    by (rule list.rel_cong[OF refl refl]) (rule GFun.IH)

  then show ?case
    unfolding term_of_gterm.simps welltyped_Fun_iff welltyped_GFun_iff
    by (simp only:)
qed

text \<open>All terms have the one sort, so a type decides the sort, and the nodes realize the signature.\<close>

sublocale_ext "term": sorted_free_term_pi_sort_deciding_type_system
  via "term": sorted_free_term_pi_type_system
  by unfold_locales simp

end

text \<open>If every type has a ground term, every variable of a ground type has a ground instance of
  its type.\<close>

locale term_monomorphic_inhabited_type_system =
  term_monomorphic_type_system where \<F> = \<F>
  for \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" +
  assumes types_have_ground_terms: "\<And>c. \<exists>t. Map.empty \<turnstile>\<^sub>G t : c"
begin

sublocale_ext "term": sorted_free_term_pi_inhabited_type_system where
  return = "Var :: 'v \<Rightarrow> ('f, 'v) term" and \<F> = "\<F> \<circ> fst" and type_sort = "\<lambda>_. None" and
  decl = Map.empty
  via registered rigid_sorted_free_term, sorted_free_term_update, shaped_node_functor
proof unfold_locales
  fix \<V> :: "'v \<Rightarrow> _" and x :: 'v and c

  obtain t where "Map.empty \<turnstile>\<^sub>G t : c"
    using types_have_ground_terms
    by blast

  then show
    "\<exists>t. term.is_ground t \<and> const () t = const () x \<and> \<V> \<turnstile> t : c"
    by
      (intro exI[of _ "term_of_gterm t"])
      (simp add: welltyped_term_of_gterm_iff[where \<V>' = Map.empty])
qed simp

end

text \<open>With infinitely many variables, the terms are renamed apart.\<close>

interpretation_ext "term": sorted_free_term_base_monomorphic_typed_substitution where
  return = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and
  \<F> = "\<F> \<circ> fst"
  for \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
  via sorted_free_term_base, shaped_node_functor
  by unfold_locales

text \<open>The terms have one sort, so the sort of the view is maximal and no type depends on a
  variable: the monomorphic typing is a \<open>\<Pi>\<close>-typed substitution without declarations.\<close>

interpretation_ext "term": sorted_free_term_base_pi_typed_substitution where
  return = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and type_sort = "\<lambda>_. None"
  for \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
  via sorted_free_term_base_pi_type_system, sorted_free_term_context_view_critical_pairs
  by unfold_locales simp_all

end
