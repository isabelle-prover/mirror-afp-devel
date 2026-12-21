theory Monomorphic_Ground_Term
  imports Ground_Term
begin


section \<open>Monomorphic typing of ground terms\<close>

text \<open>The shape of a node is its symbol with the number of its arguments. A shape has the types of
  its symbol; the typing keeps those for argument lists of its length, so every entry of the
  signature of a shape types a node.\<close>

locale gterm_monomorphic_type_system =
  fixes
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
begin

sublocale_ext gterm: sorted_free_ground_term_base_monomorphic_type_system where
  \<F> = "\<F> \<circ> fst"
  via registered sorted_free_ground_term_base, shaped_node_functor
  by unfold_locales

text \<open>The typing judgement of the ground terms, with the types of the signature.\<close>

abbreviation welltyped_gterm (\<open>_ \<turnstile>\<^sub>G _ : _\<close> [50, 0, 50] 50) where
  "\<V> \<turnstile>\<^sub>G t : \<tau> \<equiv> gterm.welltyped \<V> t (Inl \<tau>)"

lemma welltyped_GFun_iff:
  "gterm.welltyped \<V> (GFun f ts) (Inl \<tau>) \<longleftrightarrow>
    (\<exists>\<tau>s. \<F> f \<tau>s = Some \<tau> \<and> list_all2 (\<lambda>t \<tau>. gterm.welltyped \<V> t (Inl \<tau>)) ts \<tau>s)"
  using gterm.welltyped_Node_Inl_iff[of \<V> "Node f ts" \<tau>]
  by (fastforce dest: list_all2_lengthD)

lemma welltyped_GFun_iff':
  "gterm.welltyped \<V> t \<tau> \<longleftrightarrow>
    (\<exists>f ts \<tau>' \<tau>s. t = GFun f ts \<and> \<tau> = Inl \<tau>' \<and> \<F> f \<tau>s = Some \<tau>' \<and>
      list_all2 (\<lambda>t \<tau>. gterm.welltyped \<V> t (Inl \<tau>)) ts \<tau>s)"
  by (cases t; cases \<tau>) (simp_all add: welltyped_GFun_iff)

lemma welltyped_iff_welltyped_empty: "gterm.welltyped \<V> t \<tau> \<longleftrightarrow> gterm.welltyped Map.empty t \<tau>"
proof (rule iffI)
  assume "gterm.welltyped \<V> t \<tau>"

  then show "gterm.welltyped Map.empty t \<tau>"
    using gterm.welltyped_strengthening
    unfolding gterm.all_ground gterm.dependency_closure_empty restrict_map_to_empty
    by simp
next
  assume "gterm.welltyped Map.empty t \<tau>"

  then show "gterm.welltyped \<V> t \<tau>"
    by (rule gterm.welltyped_weakening[rotated]) simp
qed

end

end
