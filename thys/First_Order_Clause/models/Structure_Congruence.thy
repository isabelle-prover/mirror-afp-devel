theory Structure_Congruence
  imports
    Abstract_Critical_Pairs.Evaluation_Kernel
    First_Order_Clause.Clause_Structures
    Clause_Satisfaction
begin


section \<open>From structures to congruences\<close>

text \<open>A structure is an evaluation of the base expressions of such clauses whose kernel is a
  congruence on the ground terms (\<^locale>\<open>kernel_congruence\<close>). The congruence entails the
  ground instances of every typed clause that the structure satisfies: a ground instance is given
  by a grounding, and the values of its terms are the values of the terms of the clause under the
  valuation that the grounding gives. No type needs a value.\<close>

locale structure_congruence =
  clause_structures where subst = subst and to_ground = to_ground +
  clause_evaluation where subst = subst +
  kernel_congruence where subst = subst and to_ground = to_ground
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G"
begin

text \<open>The kernel entails a ground instance of a clause exactly if the clause is true under the
  valuation that the grounding gives.\<close>

lemma kernel_entails_subst_iff:
  assumes "clause.is_ground (C \<cdot> \<gamma>)"
  shows "upair ` kernel \<TTurnstile> clause.to_ground (C \<cdot> \<gamma>) \<longleftrightarrow> true_under (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>) C"
  using assms
proof (induction C)
  case empty

  show ?case
    by simp
next
  case (add l C)

  obtain t t' where l: "l = t \<approx> t' \<or> l = t !\<approx> t'"
    using obtain_literal .

  have
    t_ground: "is_ground (t \<cdot>t \<gamma>)" "is_ground (t' \<cdot>t \<gamma>)" and
    C_ground: "clause.is_ground (C \<cdot> \<gamma>)"
    using add.prems l
    unfolding clause.add_subst clause.is_ground_add
    by (auto simp: literal.is_ground_def)

  have kernel_iff:
    "Upair (to_ground (t \<cdot>t \<gamma>)) (to_ground (t' \<cdot>t \<gamma>)) \<in> upair ` kernel \<longleftrightarrow>
      eval (from_view t) (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>) = eval (from_view t') (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>)"
    using
      uprod_mem_image_iff_prod_mem[OF kernel_is_equivalence(3)]
      term_value_subst[OF t_ground(1), of \<alpha>] term_value_subst[OF t_ground(2), of \<alpha>]
    by (simp add: kernel_def)

  from l show ?case
  proof (elim disjE)
    assume l: "l = t \<approx> t'"

    have "literal.to_ground (l \<cdot>l \<gamma>) = Pos (Upair (to_ground (t \<cdot>t \<gamma>)) (to_ground (t' \<cdot>t \<gamma>)))"
      unfolding l
      by (simp add: literal_to_ground_eq_map_uprod_literal literal_subst_eq_map_uprod_literal)

    then show ?thesis
      unfolding clause.add_subst clause.to_ground_add true_cls_add_mset
      using add.IH[OF C_ground] kernel_iff
      by (simp add: l)
  next
    assume l: "l = t !\<approx> t'"

    have "literal.to_ground (l \<cdot>l \<gamma>) = Neg (Upair (to_ground (t \<cdot>t \<gamma>)) (to_ground (t' \<cdot>t \<gamma>)))"
      unfolding l
      by (simp add: literal_to_ground_eq_map_uprod_literal literal_subst_eq_map_uprod_literal)

    then show ?thesis
      unfolding clause.add_subst clause.to_ground_add true_cls_add_mset
      using add.IH[OF C_ground] kernel_iff
      by (simp add: l)
  qed
qed

lemma typed_valuation_on_ground_instance:
  assumes "clause.is_typed_ground_instance \<V> C \<gamma>"
  shows
    "typed_valuation_on (term.base.dependency_closure \<V> (clause.vars C)) \<V> (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>)"
proof -

  note \<gamma> = clause.is_typed_ground_instanceD[OF assms]

  have grounded: "\<forall>x \<in> term.base.dependency_closure \<V> (clause.vars C). base_is_ground (x \<cdot>v \<gamma>)"
    using base.dependency_closure_grounded \<gamma>(4) \<gamma>(2)[folded clause.vars_grounded_iff_is_grounding]
    by blast

  show ?thesis
  proof (cases term.base.exists_nonground)
    case False

    then have "clause.vars C = {}"
      using clause.is_ground_imp
      unfolding clause.base_exists_nonground_iff_exists_nonground
      by blast

    then show ?thesis
      unfolding typed_valuation_on_def
      by simp
  next
    case exists_nonground: True

    show ?thesis
      unfolding typed_valuation_on_def
    proof (intro ballI conjI allI impI)
      fix x
      assume x: "x \<in> term.base.dependency_closure \<V> (clause.vars C)"

      then have x_\<gamma>: "base_vars (x \<cdot>v \<gamma>) = {}"
        using grounded term.base.is_ground_imp
        by blast

      then show "is_valid_value x (eval (x \<cdot>v \<gamma>) \<alpha>)"
        by (blast intro: is_valid_value_eval[OF exists_nonground])

      fix \<tau>
      assume x_type: "base_welltyped \<V> (x \<cdot>v id_subst) \<tau>"

      have x_\<gamma>_type: "base_welltyped \<V> (x \<cdot>v \<gamma>) (\<tau> \<cdot>\<tau> \<gamma>)"
        using \<gamma>(4) x x_type
        by blast

      have "has_type \<alpha> (eval (x \<cdot>v \<gamma>) \<alpha>) (\<tau> \<cdot>\<tau> \<gamma>)"
        using eval_welltyped[OF exists_nonground x_\<gamma>_type] x_\<gamma>
        by (simp add: typed_valuation_on_def)

      moreover have "type_vars (\<tau> \<cdot>\<tau> \<gamma>) = {}"
        using base.type_vars_ground x_\<gamma>_type grounded x
        by blast

      ultimately show "has_type (\<lambda>x. eval (x \<cdot>v \<gamma>) \<alpha>) (eval (x \<cdot>v \<gamma>) \<alpha>) \<tau>"
        using has_type_subst[OF exists_nonground x_type]
        by blast
    qed
  qed
qed

lemma kernel_entails_ground_instance:
  assumes
    satisfies: "satisfies (\<V>, C)" and
    \<gamma>: "clause.is_typed_ground_instance \<V> C \<gamma>"
  shows "upair ` kernel \<TTurnstile> clause.to_ground (C \<cdot> \<gamma>)"
  using
    kernel_entails_subst_iff[OF clause.is_typed_ground_instanceD(2)[OF \<gamma>]]
    satisfies[unfolded satisfies_Pair] clause.is_typed_ground_instanceD(1,3)[OF \<gamma>]
    typed_valuation_on_ground_instance[OF \<gamma>]
  by blast

theorem kernel_models_ground_instances:
  assumes "models N"
  shows "upair ` kernel \<TTurnstile>s \<Union> (ground_instances ` N)"
  using assms kernel_entails_ground_instance
  unfolding models_def true_clss_def ground_instances_def
  by fastforce

end

end
