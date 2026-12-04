theory Wellfounded_Generalization
  imports Substitution
begin


section \<open>Wellfounded strict generalization\<close>

text \<open>A size of the expressions that does not decrease under substitutions and stays the same only
  if the substitution maps the variables of the expression to variables. It bounds the number of
  variables, e.g.\ the number of symbols of a term, where a variable counts less than every other
  symbol.\<close>

locale generalization_size =
  based_substitution where vars = vars
  for vars :: "'expr \<Rightarrow> 'v set" +
  fixes expr_size :: "'expr \<Rightarrow> nat"
  assumes
    expr_size_subst: "\<And>e \<sigma>. expr_size e \<le> expr_size (e \<cdot> \<sigma>)" and
    is_Var_if_expr_size_subst:
      "\<And>e \<sigma> x. expr_size (e \<cdot> \<sigma>) = expr_size e \<Longrightarrow> x \<in> vars e \<Longrightarrow> base.is_Var (x \<cdot>v \<sigma>)" and
    card_vars_le_expr_size: "\<And>e. card (vars e) \<le> expr_size e"

locale_ext base_generalization_size =
  base_substitution +
  generalization_size
  via base_substitution

text \<open>An instance of the same size only identifies variables. So a strict instance is bigger or has
  fewer variables, and strict generalization is wellfounded.\<close>

locale wellfounded_generalization =
  generalization_size +
  vars_subst +
  finite_vars +
  generic_subst_update_eq
begin

lemma strictly_generalizes_expr_size:
  assumes "strictly_generalizes e e'"
  shows
    "expr_size e < expr_size e' \<or> expr_size e = expr_size e' \<and> card (vars e') < card (vars e)"
proof -

  obtain \<sigma> where e': "e' = e \<cdot> \<sigma>" and not_generalizes: "\<not> generalizes e' e"
    using assms
    unfolding strictly_generalizes_def generalizes_def
    by blast

  have "card (vars e') < card (vars e)" if expr_size: "expr_size e' = expr_size e"
  proof -

    have exists_nonground
    proof (rule ccontr)
      assume "\<not> exists_nonground"

      then have "e' = e"
        unfolding e'
        by simp

      then show False
        using not_generalizes generalizes.refl
        by simp
    qed

    then have base_exists_nonground: base.exists_nonground
      unfolding base_exists_nonground_iff_exists_nonground .

    have "\<forall>x \<in> vars e. base.is_Var (x \<cdot>v \<sigma>)"
      using is_Var_if_expr_size_subst expr_size
      unfolding e'
      by blast

    then obtain f where f: "\<And>x. x \<in> vars e \<Longrightarrow> x \<cdot>v \<sigma> = f x \<cdot>v id_subst"
      by metis

    have vars_e': "vars e' = f ` vars e"
      using f base.vars_id_subst[OF base_exists_nonground]
      unfolding e' vars_subst
      by auto

    have "card (vars e') \<noteq> card (vars e)"
    proof
      assume "card (vars e') = card (vars e)"

      then have inj: "inj_on f (vars e)"
        unfolding vars_e'
        by (rule eq_card_imp_inj_on[OF finite_vars])

      obtain \<sigma>' where
        \<sigma>': "\<And>y. y \<in> f ` vars e \<Longrightarrow> is_valid_update y (inv_into (vars e) f y \<cdot>v id_subst) \<Longrightarrow>
          y \<cdot>v \<sigma>' = inv_into (vars e) f y \<cdot>v id_subst"
        using obtain_subst_updates[OF finite_imageI[OF finite_vars[of e]],
            where f = "\<lambda>y. inv_into (vars e) f y \<cdot>v id_subst"]
          \<open>exists_nonground\<close>
        by metis

      have "x \<cdot>v \<sigma> \<odot> \<sigma>' = x \<cdot>v id_subst" if x: "x \<in> vars e" for x
      proof -

        have "is_valid_update (f x) (x \<cdot>v id_subst)"
          using is_valid_update_apply_subst[OF \<open>exists_nonground\<close>, of x \<sigma>]
            is_valid_update_sym[OF \<open>exists_nonground\<close>]
          unfolding f[OF x]
          by blast

        then have "f x \<cdot>v \<sigma>' = x \<cdot>v id_subst"
          using \<sigma>' inj x
          by simp

        then show ?thesis
          using f[OF x] base.comp_subst_iff[OF base_exists_nonground]
            base.apply_subst_subst[OF base_exists_nonground]
          by simp
      qed

      then have "e' \<cdot> \<sigma>' = e"
        using subst_eq[of e "\<sigma> \<odot> \<sigma>'" id_subst]
        unfolding e' subst_comp_subst[symmetric]
        by simp

      then show False
        using not_generalizes
        unfolding generalizes_def
        by blast
    qed

    moreover have "card (vars e') \<le> card (vars e)"
      unfolding vars_e'
      by (rule card_image_le[OF finite_vars])

    ultimately show ?thesis
      by simp
  qed

  then show ?thesis
    using expr_size_subst[of e \<sigma>]
    unfolding e'
    by fastforce
qed

lemma wfp_strictly_generalizes: "wfp strictly_generalizes"
proof (rule wfp_if_convertible_to_wfp)

  show "wfp (\<lambda>n m. (n, m) \<in> less_than <*lex*> less_than)"
    using wf_lex_prod[OF wf_less_than wf_less_than]
    unfolding wfp_def
    by simp
next
  fix e e'
  assume "strictly_generalizes e e'"

  then show
    "((expr_size e, expr_size e - card (vars e)), (expr_size e', expr_size e' - card (vars e')))
      \<in> less_than <*lex*> less_than"
    using strictly_generalizes_expr_size[of e e'] card_vars_le_expr_size[of e]
    by auto
qed

end

text \<open>The expressions of a full view have the size of the base expressions they view.\<close>

locale_ext generalization_size_view =
  based_substitution_all_vars_view where base_vars = base_vars +
  base: base_generalization_size where expr_size = base_expr_size
  for base_vars :: "'base \<Rightarrow> 'v set" and base_expr_size :: "'base \<Rightarrow> nat"
  via base: base_substitution
begin

sublocale generalization_size where expr_size = "base_expr_size \<circ> from_view"
proof unfold_locales

  show "(base_expr_size \<circ> from_view) e \<le> (base_expr_size \<circ> from_view) (e \<cdot> \<sigma>)" for e \<sigma>
    unfolding comp_def from_view_subst
    by (rule base.expr_size_subst)
next

  show "base.is_Var (x \<cdot>v \<sigma>)"
    if "(base_expr_size \<circ> from_view) (e \<cdot> \<sigma>) = (base_expr_size \<circ> from_view) e" "x \<in> vars e"
    for e \<sigma> x
    using that base.is_Var_if_expr_size_subst
    unfolding comp_def from_view_subst base_vars_from_view[symmetric]
    by blast
next

  show "card (vars e) \<le> (base_expr_size \<circ> from_view) e" for e
    unfolding comp_def base_vars_from_view[symmetric]
    by (rule base.card_vars_le_expr_size)
qed

end

end
