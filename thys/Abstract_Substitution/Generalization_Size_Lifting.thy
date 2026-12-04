theory Generalization_Size_Lifting
  imports
    Monoid_Action.Natural_Functor_To_Multiset
    Substitution_Lifting
    Wellfounded_Generalization
begin


section \<open>Sizes of lifted expressions\<close>

locale_ext generalization_size_lifting =
  based_substitution_lifting +
  natural_functor_to_multiset +
  sub: generalization_size where expr_size = sub_expr_size
  for sub_expr_size
  via natural_functor, sub: based_substitution_action \<mapsto> based_substitution_action
begin

definition expr_size where
  "expr_size e = \<Sum>\<^sub># (image_mset sub_expr_size (to_mset e))"

lemma expr_size_subst_sum:
  "expr_size (e \<cdot> \<sigma>) = \<Sum>\<^sub># (image_mset (\<lambda>sub. sub_expr_size (sub \<cdot>\<^sub>s \<sigma>)) (to_mset e))"
  unfolding expr_size_def to_mset_map multiset.map_comp comp_def ..

sublocale generalization_size where vars = vars and is_ground = is_ground and expr_size = expr_size
proof unfold_locales
  fix e \<sigma>

  show "expr_size e \<le> expr_size (e \<cdot> \<sigma>)"
    unfolding expr_size_subst_sum
    by (simp add: expr_size_def sub.expr_size_subst sum_mset_mono)
next
  fix e \<sigma> x
  assume expr_size: "expr_size (e \<cdot> \<sigma>) = expr_size e" and x: "x \<in> vars e"

  then obtain sub where sub: "sub \<in># to_mset e" and x_sub: "x \<in> sub_vars sub"
    unfolding vars_def to_mset_to_set[symmetric]
    by blast

  obtain M where M: "to_mset e = add_mset sub M"
    using multi_member_split[OF sub]
    by blast

  have "sub_expr_size (sub \<cdot>\<^sub>s \<sigma>) = sub_expr_size sub"
  proof (rule ccontr)
    assume "sub_expr_size (sub \<cdot>\<^sub>s \<sigma>) \<noteq> sub_expr_size sub"

    then have "sub_expr_size sub < sub_expr_size (sub \<cdot>\<^sub>s \<sigma>)"
      using sub.expr_size_subst[of sub \<sigma>]
      by simp

    moreover have
      "\<Sum>\<^sub># (image_mset sub_expr_size M) \<le> \<Sum>\<^sub># (image_mset (\<lambda>sub. sub_expr_size (sub \<cdot>\<^sub>s \<sigma>)) M)"
      by (rule sum_mset_mono) (rule sub.expr_size_subst)

    ultimately have "expr_size e < expr_size (e \<cdot> \<sigma>)"
      unfolding expr_size_subst_sum
      unfolding expr_size_def M
      by simp

    then show False
      using expr_size
      by simp
  qed

  then show "sub.base.is_Var (x \<cdot>v \<sigma>)"
    using sub.is_Var_if_expr_size_subst x_sub
    by blast
next
  fix e

  have "card (vars e) \<le> \<Sum>\<^sub># (image_mset (\<lambda>sub. card (sub_vars sub)) (to_mset e))"
    unfolding vars_def to_mset_to_set[symmetric]
    by (rule card_Union_le_sum_mset)

  also have "\<dots> \<le> expr_size e"
    unfolding expr_size_def
    by (rule sum_mset_mono) (rule sub.card_vars_le_expr_size)

  finally show "card (vars e) \<le> expr_size e" .
qed

end

end
