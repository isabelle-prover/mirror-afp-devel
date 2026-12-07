theory Monomorphic_Nonground_Term_Sorted_Terms
  imports
    Monomorphic_Nonground_Term
    Sorted_Terms.Sorted_Terms
begin


section \<open>Monomorphic typing and sorted terms\<close>

text \<open>The monomorphic typing of first-order terms is the typing of
  \<^theory>\<open>Sorted_Terms.Sorted_Terms\<close> for the uncurried signature and the environment with the
  constant types, and the substitutions that preserve the types are its sorted maps.\<close>

context term_monomorphic_type_system
begin

lemma welltyped_iff_hastype:
  "term.welltyped (\<lambda>x. map_option Inl (\<V> x)) t \<tau> \<longleftrightarrow> (\<exists>\<sigma>. \<tau> = Inl \<sigma> \<and> t : \<sigma> in \<T>(case_prod \<F>, \<V>))"
proof (induction t arbitrary: \<tau>)
  case (Var x)

  show ?case
  proof (cases \<tau>)
    case (Inl c)

    show ?thesis
      unfolding Inl welltyped_Var_iff
      by (simp add: hastype_def)
  next
    case (Inr e)

    show ?thesis
      unfolding Inr
      by (simp only: term.not_welltyped_Inr) simp
  qed
next
  case (Fun f ts)

  have args:
    "list_all2 (\<lambda>t \<sigma>. term.welltyped (\<lambda>x. map_option Inl (\<V> x)) t (Inl \<sigma>)) ts \<sigma>s \<longleftrightarrow>
      ts :\<^sub>l \<sigma>s in \<T>(case_prod \<F>, \<V>)" for \<sigma>s
  proof (rule list.rel_cong[OF refl refl])
    fix t \<sigma>
    assume "t \<in> set ts" "\<sigma> \<in> set \<sigma>s"

    show "term.welltyped (\<lambda>x. map_option Inl (\<V> x)) t (Inl \<sigma>) \<longleftrightarrow> t : \<sigma> in \<T>(case_prod \<F>, \<V>)"
      unfolding Fun.IH[OF \<open>t \<in> set ts\<close>]
      by simp
  qed

  show ?case
  proof (cases \<tau>)
    case (Inl c)

    show ?thesis
      unfolding Inl welltyped_Fun_iff args
      by (simp add: Fun_hastype fun_hastype_def)
  next
    case (Inr e)

    show ?thesis
      unfolding Inr
      by (simp only: term.not_welltyped_Inr) simp
  qed
qed

lemma type_preserving_on_iff_sorted_map:
  "term.type_preserving_on X (\<lambda>x. map_option Inl (\<V> x)) (\<lambda>x. map_option Inl (\<V>' x)) \<sigma> \<longleftrightarrow>
    \<sigma> :\<^sub>s \<V> |` X \<rightarrow> \<T>(case_prod \<F>, \<V>')"
  unfolding sorted_map_def welltyped_iff_hastype
  by (auto simp: hastype_def restrict_map_def)

end

end
