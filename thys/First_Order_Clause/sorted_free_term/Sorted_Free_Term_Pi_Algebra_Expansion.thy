theory Sorted_Free_Term_Pi_Algebra_Expansion
  imports
    Sorted_Free_Term_Algebra_Expansion
    Sorted_Free_Term_Pi_Type_System
begin


section \<open>The expansion of an algebra along a witness extension\<close>

text \<open>An algebra of the source of a witness extension expands to the target, if its carriers are
  non-empty: a type constant that the target adds takes a value of its kind, and a witness takes
  a value of the value of its argument. The carriers of the values are only needed if the target
  adds a witness. The source keeps its operations.\<close>

locale_ext sorted_free_term_pi_witness_algebra_expansion =
  sorted_free_term_pi_witness_extension +
  sorted_free_term_algebra
  via sorted_free_term_type_system +
  assumes
    const_elements_nonempty: "\<And>\<kappa>. const_elements \<kappa> \<noteq> {}" and
    elements_nonempty:
      "\<And>sh' \<kappa> v. sh' \<notin> range shape_embed \<Longrightarrow> decl' sh' \<noteq> None \<Longrightarrow>
        v \<in> const_elements \<kappa> \<Longrightarrow> elements v \<noteq> {}"
begin

sublocale_ext sorted_free_term_operations_expansion
  via sorted_free_term_signature_homomorphism
  by unfold_locales

sublocale_ext sorted_free_term_algebra_expansion
  via sorted_free_term_operations_expansion
proof unfold_locales
  fix sh' xs As B
  assume
    new: "sh' \<notin> range shape_embed" and
    entry: "(xs, As, B) \<in> target.shaped_sig (pi_sig \<F>' decl') sh'"

  show "As \<in> range (List.map type_embed)"
    using new entry
  proof (cases rule: new_shape_cases)
    case (type_constant \<kappa>)

    then have "As = List.map type_embed []"
      using entry
      by force

    then show ?thesis
      by (rule range_eqI)
  next
    case (witness \<beta> \<kappa>)

    then have "As = List.map type_embed [Inl \<kappa>]"
      using entry
      by simp

    then show ?thesis
      by (rule range_eqI)
  qed

  show "B \<in> range type_embed"
    using new entry
  proof (cases rule: new_shape_cases)
    case (type_constant \<kappa>)

    then have "B = type_embed (Inl \<kappa>)"
      using entry
      by force

    then show ?thesis
      by (rule range_eqI)
  next
    case (witness \<beta> \<kappa>)

    then have "B = type_embed (Inr (return \<beta>))"
      using entry embed_return
      by simp

    then show ?thesis
      by (rule range_eqI)
  qed
next
  fix sh' xs As B vs \<alpha>
  assume
    new: "sh' \<notin> range shape_embed" and
    entry: "(xs, As, B) \<in> target.shaped_sig (pi_sig \<F>' decl') sh'" and
    xs: "list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs" and
    As: "list_all2 (\<lambda>A v. v \<in> target.type_elements A \<alpha>) As vs"

  show "new_values sh' vs \<noteq> {}"
    using new entry
  proof (cases rule: new_shape_cases)
    case (type_constant \<kappa>)

    then have sig':
      "target.shaped_sig (pi_sig \<F>' decl') sh' =
        {([], List.map type_embed [], type_embed (Inl \<kappa>))}"
      by simp

    show ?thesis
      unfolding new_values_single_entry[OF sig']
      using const_elements_nonempty[of \<kappa>]
      by auto
  next
    case (witness \<beta> \<kappa>)

    obtain v where vs: "vs = [v]" and v: "v \<in> const_elements \<kappa>"
      using entry xs As
      unfolding witness(2)
      by (simp add: list_all2_Cons1)

    have sig':
      "target.shaped_sig (pi_sig \<F>' decl') sh' =
        {([Some \<beta>], List.map type_embed [Inl \<kappa>], type_embed (Inr (return \<beta>)))}"
      unfolding witness(2)
      using embed_return[OF witness(1)]
      by simp

    show ?thesis
      unfolding new_values_single_entry[OF sig'] vs
      using elements_nonempty[OF new witness(3) v] eval_return[OF witness(1)]
      by (simp add: list_all2_Cons1)
  qed
qed

text \<open>The expansion keeps the carriers, so its types are non-empty, if the carriers of the values of
  constants are non-empty where a variable has a sort with types.\<close>

lemma target_nonempty_types:
  assumes
    target.vars_exist
    "\<And>x \<kappa> v. type_sort (var_sort x) \<noteq> None \<Longrightarrow> v \<in> const_elements \<kappa> \<Longrightarrow> elements v \<noteq> {}"
  shows target.nonempty_types
  using assms const_elements_nonempty two_level_sorts target.nonempty_types_if_carriers_nonempty
  by blast

end

end
