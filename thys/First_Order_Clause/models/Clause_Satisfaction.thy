theory Clause_Satisfaction
  imports First_Order_Clause.Equational_Typed_Clause
begin


section \<open>Satisfaction of clauses in structures\<close>

text \<open>An evaluation of the base expressions of typed equational clauses, whose terms view base
  expressions, decides which clauses are true under a valuation and which sets of clauses it
  models. This needs neither groundings nor inhabited types.\<close>

locale clause_evaluation =
  equational_typed_clause where subst = subst +
  typed_evaluation where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

text \<open>A clause is true under a valuation if the identity entails it with every term replaced by
  its value: a positive literal has sides of equal value, or a negative literal has sides of
  different values.\<close>

definition true_under where
  "true_under \<alpha> C \<longleftrightarrow> upair ` Id \<TTurnstile> image_mset (map_uprod_literal (\<lambda>t. eval (from_view t) \<alpha>)) C"

lemma true_under_empty [simp]: "\<not> true_under \<alpha> {#}"
  unfolding true_under_def
  by simp

lemma true_under_add_mset_Pos [simp]:
  "true_under \<alpha> (add_mset (t \<approx> t') C) \<longleftrightarrow>
    eval (from_view t) \<alpha> = eval (from_view t') \<alpha> \<or> true_under \<alpha> C"
  unfolding true_under_def
  by auto

lemma true_under_add_mset_Neg [simp]:
  "true_under \<alpha> (add_mset (t !\<approx> t') C) \<longleftrightarrow>
    eval (from_view t) \<alpha> \<noteq> eval (from_view t') \<alpha> \<or> true_under \<alpha> C"
  unfolding true_under_def
  by auto

lemma true_under_iff:
  "true_under \<alpha> C \<longleftrightarrow>
    (\<exists>t t'. t \<approx> t' \<in># C \<and> eval (from_view t) \<alpha> = eval (from_view t') \<alpha>) \<or>
    (\<exists>t t'. t !\<approx> t' \<in># C \<and> eval (from_view t) \<alpha> \<noteq> eval (from_view t') \<alpha>)"
proof (induction C)
  case empty

  show ?case
    by simp
next
  case (add l C)

  obtain t t' where "l = t \<approx> t' \<or> l = t !\<approx> t'"
    using obtain_literal .

  then show ?case
    using add.IH
    by fastforce
qed

text \<open>The truth of a clause depends only on the values of its variables.\<close>

lemma true_under_cong:
  assumes "\<And>x. x \<in> clause.vars C \<Longrightarrow> \<alpha> x = \<alpha>' x"
  shows "true_under \<alpha> C \<longleftrightarrow> true_under \<alpha>' C"
  using assms
proof (induction C)
  case empty

  show ?case
    by simp
next
  case (add l C)

  obtain t t' where l: "l = t \<approx> t' \<or> l = t !\<approx> t'"
    using obtain_literal .

  then have vars: "vars t \<subseteq> clause.vars (add_mset l C)" "vars t' \<subseteq> clause.vars (add_mset l C)"
    by (auto simp: clause.vars_def literal.vars_def)

  have eval_eq: "eval (from_view s) \<alpha> = eval (from_view s) \<alpha>'"
    if "vars s \<subseteq> clause.vars (add_mset l C)" for s
    using that add.prems term.base_vars_from_view
    by (blast intro: eval_cong)

  show ?case
    using add.IH add.prems l vars eval_eq
    by (auto simp: clause.vars_def)
qed

text \<open>An evaluation satisfies a typed clause if the clause is true under every typed valuation of
  the variables of the clause and their dependencies.\<close>

definition satisfies where
  "satisfies \<C> \<longleftrightarrow>
    clause.is_welltyped (fst \<C>) (snd \<C>) \<longrightarrow>
    term.base.welltyped_env_on (clause.vars (snd \<C>)) (fst \<C>) \<longrightarrow>
    (\<forall>\<alpha>. typed_valuation_on
        (term.base.dependency_closure (fst \<C>) (clause.vars (snd \<C>))) (fst \<C>) \<alpha> \<longrightarrow>
      true_under \<alpha> (snd \<C>))"

lemma satisfies_Pair:
  "satisfies (\<V>, C) \<longleftrightarrow>
    clause.is_welltyped \<V> C \<longrightarrow> term.base.welltyped_env_on (clause.vars C) \<V> \<longrightarrow>
    (\<forall>\<alpha>. typed_valuation_on (term.base.dependency_closure \<V> (clause.vars C)) \<V> \<alpha> \<longrightarrow>
      true_under \<alpha> C)"
  unfolding satisfies_def
  by simp

definition models where
  "models N \<longleftrightarrow> (\<forall>\<C> \<in> N. satisfies \<C>)"

text \<open>The empty clause is false under every evaluation.\<close>

lemma not_satisfies_empty: "\<not> satisfies (\<V>, {#})"
  unfolding satisfies_Pair
  by (simp add: typed_valuation_on_def)

end

text \<open>Two evaluations of the same clauses that agree on the base expressions
  (\<^locale>\<open>typed_evaluation_agreement\<close>): a set that the second models is a model of the first.\<close>

locale_ext clause_evaluation_agreement =
  clause_evaluation where subst = subst and eval = eval +
  other: clause_evaluation where
    subst = subst and eval = other_eval and is_valid_value = other_is_valid_value and
    has_type = other_has_type +
  typed_evaluation_agreement where
    other_eval = other_eval and other_is_valid_value = other_is_valid_value and
    other_has_type = other_has_type
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    eval :: "'base \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" and
    other_eval :: "'base \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" and
    other_is_valid_value other_has_type
  via typed_valuation
begin

text \<open>A clause is true under a valuation for both evaluations if its terms have the same values.\<close>

lemma true_under_iff_other:
  assumes "\<And>t. vars t \<subseteq> clause.vars C \<Longrightarrow> eval (from_view t) \<alpha> = other_eval (from_view t) \<alpha>"
  shows "true_under \<alpha> C \<longleftrightarrow> other.true_under \<alpha> C"
  using assms
proof (induction C)
  case empty

  show ?case
    by simp
next
  case (add l C)

  obtain t t' where l: "l = t \<approx> t' \<or> l = t !\<approx> t'"
    using obtain_literal .

  then have vars: "vars t \<subseteq> clause.vars (add_mset l C)" "vars t' \<subseteq> clause.vars (add_mset l C)"
    by (auto simp: clause.vars_def literal.vars_def)

  have "true_under \<alpha> C \<longleftrightarrow> other.true_under \<alpha> C"
    using add.IH add.prems
    by (auto simp: clause.vars_def)

  then show ?case
    using add.prems l vars
    by auto
qed

lemma satisfies_if_other_satisfies:
  assumes "other.satisfies \<C>"
  shows "satisfies \<C>"
proof (cases \<C>)
  case (Pair \<V> C)

  show ?thesis
    unfolding Pair satisfies_Pair
  proof (intro impI allI)
    assume
      welltyped: "clause.is_welltyped \<V> C" and
      env: "term.base.welltyped_env_on (clause.vars C) \<V>"

    fix \<alpha>

    assume "typed_valuation_on (term.base.dependency_closure \<V> (clause.vars C)) \<V> \<alpha>"

    then have \<alpha>: "other.typed_valuation_on (term.base.dependency_closure \<V> (clause.vars C)) \<V> \<alpha>"
      by (rule typed_valuation_on_other[OF env])

    then have "other.true_under \<alpha> C"
      using assms welltyped env
      unfolding Pair other.satisfies_Pair
      by blast

    moreover have "eval (from_view t) \<alpha> = other_eval (from_view t) \<alpha>"
      if "vars t \<subseteq> clause.vars C" for t
    proof (rule eval_other)
      fix x

      assume "x \<in> base_vars (from_view t)"

      then have "x \<in> term.base.dependency_closure \<V> (clause.vars C)"
        using that term.base_vars_from_view term.base.subset_dependency_closure
        by fast

      then show "other_is_valid_value x (\<alpha> x)"
        using \<alpha>
        unfolding other.typed_valuation_on_def
        by fast
    qed

    ultimately show "true_under \<alpha> C"
      using true_under_iff_other
      by blast
  qed
qed

lemma models_if_other_models: "other.models N \<Longrightarrow> models N"
  unfolding models_def other.models_def
  using satisfies_if_other_satisfies
  by blast

end

end
