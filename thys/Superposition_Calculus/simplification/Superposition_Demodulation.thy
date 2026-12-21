theory Superposition_Demodulation
  imports
    Superposition_Calculus.Grounded_Superposition
    Superposition_Calculus.Ground_Superposition_Soundness
    First_Order_Clause_Simplification.Saturation_Steps
begin


section \<open>Demodulation\<close>

text \<open>A ground clause is redundant if the set contains the clause rewritten by an equation and
  the equation itself, and the equation is smaller than the clause: the two entail the clause and
  are smaller.\<close>

context ground_superposition_redundancy
begin

lemma redundant_if_rewritten:
  assumes
    \<P>: "\<P> \<in> {Pos, Neg}" and
    t'_less_t: "t' \<prec>\<^sub>t t" and
    equation_less: "{#t \<approx> t'#} \<prec>\<^sub>c add_mset (\<P> (Upair c\<langle>t\<rangle> s)) C" and
    equation_in_N: "{#t \<approx> t'#} \<in> N" and
    rewritten_in_N: "add_mset (\<P> (Upair c\<langle>t'\<rangle> s)) C \<in> N"
  shows "add_mset (\<P> (Upair c\<langle>t\<rangle> s)) C \<in> GRed_F N"
proof -

  have
    "G_entails
      {{#t \<approx> t'#}, add_mset (\<P> (Upair c\<langle>t'\<rangle> s)) C}
      {add_mset (\<P> (Upair c\<langle>t\<rangle> s)) C}"
    using superposition_entails[OF \<P>, of t' t "{#}" c s C] Upair_sym[of t' t]
    by simp

  moreover have "add_mset (\<P> (Upair c\<langle>t'\<rangle> s)) C \<prec>\<^sub>c add_mset (\<P> (Upair c\<langle>t\<rangle> s)) C"
  proof -

    have "\<P> (Upair c\<langle>t'\<rangle> s) \<prec>\<^sub>l \<P> (Upair c\<langle>t\<rangle> s)"
      using t'_less_t \<P> multp_double_doubleI
      by (auto simp: less\<^sub>l_def multp_cancel_add_mset add_mset_commute)

    then show ?thesis
      unfolding less\<^sub>c_def
      by (blast intro: multp_add_mset_one_step)
  qed

  ultimately show ?thesis
    using equation_less equation_in_N rewritten_in_N
    unfolding Red_F_def
    by (auto intro!: exI[of _ "{{#t \<approx> t'#}, add_mset (\<P> (Upair c\<langle>t'\<rangle> s)) C}"])
qed

end

text \<open>Demodulation rewrites a subterm of a clause with an instance of a unit equation. The
  instance is oriented by the term order and smaller than the clause, it has no variables beyond
  those of the clause, and the matcher types the equation in the environment of the clause. As a
  simplification rule, the equation is the side premise, the clause is removed and the rewritten
  clause is added.\<close>

context superposition_calculus
begin

inductive demodulation ::
  "('t, 'v, 'ty) typed_clause set \<Rightarrow> ('t, 'v, 'ty) typed_clause \<Rightarrow> ('t, 'v, 'ty) typed_clause set \<Rightarrow>
    bool" where
  demodulationI:
    "E = {#l \<approx> r#} \<Longrightarrow>
      C = add_mset (\<P> (Upair c\<langle>l \<cdot>t \<sigma>\<rangle> s)) C' \<Longrightarrow>
      C\<^sub>r = add_mset (\<P> (Upair c\<langle>r \<cdot>t \<sigma>\<rangle> s)) C' \<Longrightarrow>
      demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C, C\<^sub>r)}"
    if
      "\<P> \<in> {Pos, Neg}"
      "clause.is_welltyped \<V>\<^sub>E E"
      "\<V>\<^sub>E \<turnstile> \<sigma> : \<V>\<^sub>C on E"
      "r \<cdot>t \<sigma> \<prec>\<^sub>t l \<cdot>t \<sigma>"
      "vars (r \<cdot>t \<sigma>) \<subseteq> clause.vars C"
      "E \<cdot> \<sigma> \<prec>\<^sub>c C"

text \<open>A step of demodulation from an equation to a clause and its rewriting has the premises of
  the rule for them.\<close>

lemma demodulationE:
  assumes "demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C', C\<^sub>r)}"
  obtains (demodulationI) \<P> \<sigma> r l c s C' where
    "\<V>\<^sub>C' = \<V>\<^sub>C"
    "\<P> \<in> {Pos, Neg}"
    "clause.is_welltyped \<V>\<^sub>E E"
    "\<V>\<^sub>E \<turnstile> \<sigma> : \<V>\<^sub>C on E"
    "r \<cdot>t \<sigma> \<prec>\<^sub>t l \<cdot>t \<sigma>"
    "vars (r \<cdot>t \<sigma>) \<subseteq> clause.vars C"
    "E \<cdot> \<sigma> \<prec>\<^sub>c C"
    "E = {#l \<approx> r#}"
    "C = add_mset (\<P> (Upair c\<langle>l \<cdot>t \<sigma>\<rangle> s)) C'"
    "C\<^sub>r = add_mset (\<P> (Upair c\<langle>r \<cdot>t \<sigma>\<rangle> s)) C'"
  using assms
proof (cases rule: demodulation.cases)
  case (demodulationI \<P> \<V>\<^sub>E' E' \<sigma> r l c s C' C\<^sub>r')

  have "\<V>\<^sub>E' = \<V>\<^sub>E" "E' = E" "\<V>\<^sub>C' = \<V>\<^sub>C" "C\<^sub>r' = C\<^sub>r"
    using demodulationI(1, 2)
    by auto

  then show ?thesis
    using that demodulationI(3-11)
    by blast
qed

text \<open>The rewritten clause is welltyped if and only if the clause is, as the two sides of the
  equation have one type under the matcher, and it has no new variables.\<close>

lemma demodulation_is_welltyped:
  assumes "demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C', C\<^sub>r)}"
  shows "clause.is_welltyped \<V>\<^sub>C C \<longleftrightarrow> clause.is_welltyped \<V>\<^sub>C C\<^sub>r"
  using assms
proof (cases rule: demodulationE)
  case (demodulationI \<P> \<sigma> r l c s C')

  obtain \<tau> where
    l: "welltyped \<V>\<^sub>C (l \<cdot>t \<sigma>) \<tau>" and
    r: "welltyped \<V>\<^sub>C (r \<cdot>t \<sigma>) \<tau>"
    using clause.is_welltyped_subst_stability[OF demodulationI(4, 3)]
    unfolding demodulationI(8)
    by auto

  have
    "literal.is_welltyped \<V>\<^sub>C (\<P> (Upair c\<langle>l \<cdot>t \<sigma>\<rangle> s)) \<longleftrightarrow>
      literal.is_welltyped \<V>\<^sub>C (\<P> (Upair c\<langle>r \<cdot>t \<sigma>\<rangle> s))"
    using
      term.welltyped_context_compatible[OF l r]
      term.welltyped_context_compatible[OF r l]
    unfolding \<P>_is_welltyped[OF demodulationI(2)]
    by force

  then show ?thesis
    unfolding demodulationI(9, 10)
    by simp
qed

lemma demodulation_vars_subset:
  assumes "demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C', C\<^sub>r)}"
  shows "clause.vars C\<^sub>r \<subseteq> clause.vars C"
  using assms
proof (cases rule: demodulationE)
  case (demodulationI \<P> \<sigma> r l c s C')

  show ?thesis
    using demodulationI(6) \<P>_simps[OF demodulationI(2)]
    unfolding demodulationI(9, 10)
    by auto
qed

text \<open>A typed ground instance of the clause is rewritten by a typed ground instance of the
  equation, under the premises of the ground lemma above.\<close>

lemma demodulation_ground_instance:
  assumes
    demodulation: "demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C', C\<^sub>r)}" and
    \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>C C \<gamma>"
  obtains \<P>\<^sub>G t' t \<gamma>\<^sub>E c s C\<^sub>G' where
    "\<P>\<^sub>G \<in> {Pos, Neg}"
    "t' \<prec>\<^sub>t\<^sub>G t"
    "clause.is_typed_ground_instance \<V>\<^sub>E E \<gamma>\<^sub>E"
    "clause.to_ground (E \<cdot> \<gamma>\<^sub>E) \<prec>\<^sub>c\<^sub>G clause.to_ground (C \<cdot> \<gamma>)"
    "clause.to_ground (E \<cdot> \<gamma>\<^sub>E) = {#t \<approx> t'#}"
    "clause.to_ground (C \<cdot> \<gamma>) = add_mset (\<P>\<^sub>G (Upair c\<langle>t\<rangle>\<^sub>G s)) C\<^sub>G'"
    "clause.to_ground (C\<^sub>r \<cdot> \<gamma>) = add_mset (\<P>\<^sub>G (Upair c\<langle>t'\<rangle>\<^sub>G s)) C\<^sub>G'"
  using demodulation
proof (cases rule: demodulationE)
  case (demodulationI \<P> \<sigma> r l c s C')

  define \<P>\<^sub>G :: "'t\<^sub>G uprod \<Rightarrow> 't\<^sub>G uprod literal" where
    "\<P>\<^sub>G = (if \<P> = Pos then Pos else Neg)"

  have \<P>\<^sub>G:
    "\<P>\<^sub>G \<in> {Pos, Neg}"
    "\<And>a. literal.to_ground (\<P> a) = \<P>\<^sub>G (atom.to_ground a)"
    using demodulationI(2)
    unfolding \<P>\<^sub>G_def
    by (auto simp: fun_eq_iff)

  have E_\<sigma>: "clause.is_welltyped \<V>\<^sub>C (E \<cdot> \<sigma>)"
    using clause.is_welltyped_subst_stability[OF demodulationI(4, 3)] .

  have "clause.vars (E \<cdot> \<sigma>) \<subseteq> clause.vars C"
    using demodulationI(6) \<P>_simps[OF demodulationI(2)]
    unfolding demodulationI(8, 9)
    by auto

  then have \<gamma>\<^sub>E: "clause.is_typed_ground_instance \<V>\<^sub>E E (\<sigma> \<odot> \<gamma>)"
    using
      clause.is_typed_ground_instance_subst[OF demodulationI(3, 4)]
      clause.is_typed_ground_instance_subset[OF E_\<sigma> _ \<gamma>]
    by fast

  have E_ground: "clause.is_ground (E \<cdot> \<sigma> \<cdot> \<gamma>)"
    using clause.is_typed_ground_instanceD(2)[OF \<gamma>\<^sub>E]
    unfolding clause.subst_comp_subst .

  then have l_\<gamma>: "is_ground (l \<cdot>t \<sigma> \<cdot>t \<gamma>)" and r_\<gamma>: "is_ground (r \<cdot>t \<sigma> \<cdot>t \<gamma>)"
    unfolding demodulationI(8)
    by (auto simp: literal.is_ground_def)

  have C_ground: "clause.is_ground (C \<cdot> \<gamma>)"
    using clause.is_typed_ground_instanceD(2)[OF \<gamma>] .

  have less: "to_ground (r \<cdot>t \<sigma> \<cdot>t \<gamma>) \<prec>\<^sub>t\<^sub>G to_ground (l \<cdot>t \<sigma> \<cdot>t \<gamma>)"
    using term.order.ground_subst_stability[OF r_\<gamma> l_\<gamma> demodulationI(5)] r_\<gamma> l_\<gamma>
    by simp

  have E_less: "clause.to_ground (E \<cdot> \<sigma> \<odot> \<gamma>) \<prec>\<^sub>c\<^sub>G clause.to_ground (C \<cdot> \<gamma>)"
    using
      clause.order.ground_subst_stability[OF E_ground C_ground demodulationI(7)]
      E_ground C_ground clause.order.to_ground_less\<^sub>G
    unfolding clause.subst_comp_subst
    by blast

  have E_\<gamma>:
    "clause.to_ground (E \<cdot> \<sigma> \<odot> \<gamma>) =
      {#to_ground (l \<cdot>t \<sigma> \<cdot>t \<gamma>) \<approx> to_ground (r \<cdot>t \<sigma> \<cdot>t \<gamma>)#}"
    unfolding demodulationI(8) clause.subst_comp_subst
    by simp

  have C_\<gamma>:
    "clause.to_ground (C \<cdot> \<gamma>) =
      add_mset
        (\<P>\<^sub>G (Upair (context_to_ground (c \<cdot>t\<^sub>c \<gamma>))\<langle>to_ground (l \<cdot>t \<sigma> \<cdot>t \<gamma>)\<rangle>\<^sub>G (to_ground (s \<cdot>t \<gamma>))))
        (clause.to_ground (C' \<cdot> \<gamma>))"
    using \<P>_simps[OF demodulationI(2)] \<P>\<^sub>G(2)
    unfolding demodulationI(9)
    by simp

  have C\<^sub>r_\<gamma>:
    "clause.to_ground (C\<^sub>r \<cdot> \<gamma>) =
      add_mset
        (\<P>\<^sub>G (Upair (context_to_ground (c \<cdot>t\<^sub>c \<gamma>))\<langle>to_ground (r \<cdot>t \<sigma> \<cdot>t \<gamma>)\<rangle>\<^sub>G (to_ground (s \<cdot>t \<gamma>))))
        (clause.to_ground (C' \<cdot> \<gamma>))"
    using \<P>_simps[OF demodulationI(2)] \<P>\<^sub>G(2)
    unfolding demodulationI(10)
    by simp

  show ?thesis
    using that[OF \<P>\<^sub>G(1) less \<gamma>\<^sub>E E_less E_\<gamma> C_\<gamma> C\<^sub>r_\<gamma>] .
qed

text \<open>Demodulation is a simplification rule: the clause is redundant in the set of the equation and
  the rewritten clause, as every ground instance is rewritten by a smaller ground instance of the
  equation; and the clause and the equation entail the rewritten clause.\<close>

sublocale_ext demodulation: simplification_rule where rule = demodulation
  via calculus
proof unfold_locales
  fix Ds D Cs
  assume demodulation: "demodulation Ds D Cs"

  then show "D \<in> Red_F_\<G> (Ds \<union> Cs)"
  proof (cases rule: demodulation.cases)
    case (demodulationI \<P> \<V>\<^sub>E E \<sigma> \<V>\<^sub>C r l C c s C' C\<^sub>r)

    have demodulation: "demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C, C\<^sub>r)}"
      using demodulation
      unfolding demodulationI(1-3) .

    have E_in: "(\<V>\<^sub>E, E) \<in> Ds \<union> Cs"
      unfolding demodulationI(1)
      by simp

    have C\<^sub>r_in: "(\<V>\<^sub>C, C\<^sub>r) \<in> Ds \<union> Cs"
      unfolding demodulationI(3)
      by simp

    show ?thesis
      unfolding redundant_iff demodulationI(2)
    proof (intro ballI disjI1)
      fix C\<^sub>G
      assume "C\<^sub>G \<in> ground_instances (\<V>\<^sub>C, C)"

      then obtain \<gamma> where
        \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>C C \<gamma>" and
        C\<^sub>G: "C\<^sub>G = clause.to_ground (C \<cdot> \<gamma>)"
        unfolding ground_instances_Pair
        by blast

      obtain \<P>\<^sub>G t' t \<gamma>\<^sub>E c\<^sub>G s\<^sub>G C\<^sub>G' where
        \<P>\<^sub>G: "\<P>\<^sub>G \<in> {Pos, Neg}" and
        less: "t' \<prec>\<^sub>t\<^sub>G t" and
        \<gamma>\<^sub>E: "clause.is_typed_ground_instance \<V>\<^sub>E E \<gamma>\<^sub>E" and
        E_less: "clause.to_ground (E \<cdot> \<gamma>\<^sub>E) \<prec>\<^sub>c\<^sub>G clause.to_ground (C \<cdot> \<gamma>)" and
        E_\<gamma>\<^sub>E: "clause.to_ground (E \<cdot> \<gamma>\<^sub>E) = {#t \<approx> t'#}" and
        C_\<gamma>: "clause.to_ground (C \<cdot> \<gamma>) = add_mset (\<P>\<^sub>G (Upair c\<^sub>G\<langle>t\<rangle>\<^sub>G s\<^sub>G)) C\<^sub>G'" and
        C\<^sub>r_\<gamma>: "clause.to_ground (C\<^sub>r \<cdot> \<gamma>) = add_mset (\<P>\<^sub>G (Upair c\<^sub>G\<langle>t'\<rangle>\<^sub>G s\<^sub>G)) C\<^sub>G'"
        using demodulation_ground_instance[OF demodulation \<gamma>] .

      have "clause.is_typed_ground_instance \<V>\<^sub>C C\<^sub>r \<gamma>"
        using
          clause.is_typed_ground_instance_subset[OF _ demodulation_vars_subset[OF demodulation] \<gamma>]
          demodulation_is_welltyped[OF demodulation] clause.is_typed_ground_instanceD(1)[OF \<gamma>]
        by fast

      then have C\<^sub>r\<^sub>G:
        "add_mset (\<P>\<^sub>G (Upair c\<^sub>G\<langle>t'\<rangle>\<^sub>G s\<^sub>G)) C\<^sub>G' \<in> \<Union> (ground_instances ` (Ds \<union> Cs))"
        using C\<^sub>r_in
        unfolding C\<^sub>r_\<gamma>[symmetric]
        by fast

      have E\<^sub>G: "{#t \<approx> t'#} \<in> \<Union> (ground_instances ` (Ds \<union> Cs))"
        using E_in \<gamma>\<^sub>E
        unfolding E_\<gamma>\<^sub>E[symmetric]
        by fast

      show "C\<^sub>G \<in> ground.GRed_F (\<Union> (ground_instances ` (Ds \<union> Cs)))"
        unfolding C\<^sub>G C_\<gamma>
        using ground.redundant_if_rewritten[OF \<P>\<^sub>G less E_less[unfolded E_\<gamma>\<^sub>E C_\<gamma>] E\<^sub>G C\<^sub>r\<^sub>G] .
    qed
  qed
next
  fix Ds D Cs
  assume demodulation: "demodulation Ds D Cs"

  then show "entails_\<G> (insert D Ds) Cs"
  proof (cases rule: demodulation.cases)
    case (demodulationI \<P> \<V>\<^sub>E E \<sigma> \<V>\<^sub>C r l C c s C' C\<^sub>r)

    have demodulation: "demodulation {(\<V>\<^sub>E, E)} (\<V>\<^sub>C, C) {(\<V>\<^sub>C, C\<^sub>r)}"
      using demodulation
      unfolding demodulationI(1-3) .

    obtain select\<^sub>G where "select\<^sub>G \<in> select\<^sub>G\<^sub>s"
      using Q_nonempty
      by blast

    then interpret grounded_superposition_calculus where select\<^sub>G = select\<^sub>G
      by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

    have "{(\<V>\<^sub>E, E), (\<V>\<^sub>C, C)} \<TTurnstile>\<^sub>F {(\<V>\<^sub>C, C\<^sub>r)}"
    proof (rule entails_if_ground_instances_entail)
      fix \<gamma>
      assume \<gamma>: "clause.is_typed_ground_instance \<V>\<^sub>C C\<^sub>r \<gamma>"

      have C: "clause.is_welltyped \<V>\<^sub>C C"
        using demodulation_is_welltyped[OF demodulation] clause.is_typed_ground_instanceD(1)[OF \<gamma>]
        by simp

      obtain \<gamma>' where
        \<gamma>': "clause.is_typed_ground_instance \<V>\<^sub>C C \<gamma>'" and
        C\<^sub>r_\<gamma>': "C\<^sub>r \<cdot> \<gamma>' = C\<^sub>r \<cdot> \<gamma>"
        using clause.obtain_typed_ground_instance_extension[OF \<gamma> C] .

      obtain \<P>\<^sub>G t' t \<gamma>\<^sub>E c\<^sub>G s\<^sub>G C\<^sub>G' where
        \<P>\<^sub>G: "\<P>\<^sub>G \<in> {Pos, Neg}" and
        "t' \<prec>\<^sub>t\<^sub>G t" and
        \<gamma>\<^sub>E: "clause.is_typed_ground_instance \<V>\<^sub>E E \<gamma>\<^sub>E" and
        "clause.to_ground (E \<cdot> \<gamma>\<^sub>E) \<prec>\<^sub>c\<^sub>G clause.to_ground (C \<cdot> \<gamma>')" and
        E_\<gamma>\<^sub>E: "clause.to_ground (E \<cdot> \<gamma>\<^sub>E) = {#t \<approx> t'#}" and
        C_\<gamma>': "clause.to_ground (C \<cdot> \<gamma>') = add_mset (\<P>\<^sub>G (Upair c\<^sub>G\<langle>t\<rangle>\<^sub>G s\<^sub>G)) C\<^sub>G'" and
        C\<^sub>r_\<gamma>'\<^sub>G: "clause.to_ground (C\<^sub>r \<cdot> \<gamma>') = add_mset (\<P>\<^sub>G (Upair c\<^sub>G\<langle>t'\<rangle>\<^sub>G s\<^sub>G)) C\<^sub>G'"
        using demodulation_ground_instance[OF demodulation \<gamma>'] .

      have
        "{clause.to_ground (E \<cdot> \<gamma>\<^sub>E), clause.to_ground (C \<cdot> \<gamma>')} \<subseteq>
          \<Union> (ground_instances ` {(\<V>\<^sub>E, E), (\<V>\<^sub>C, C)})"
        using ground_instancesI[OF \<gamma>\<^sub>E] ground_instancesI[OF \<gamma>']
        by blast

      moreover have
        "ground.G_entails
          {clause.to_ground (E \<cdot> \<gamma>\<^sub>E), clause.to_ground (C \<cdot> \<gamma>')}
          {clause.to_ground (C\<^sub>r \<cdot> \<gamma>)}"
        using ground.superposition_entails[OF \<P>\<^sub>G, of t t' "{#}" c\<^sub>G s\<^sub>G C\<^sub>G']
        unfolding E_\<gamma>\<^sub>E C_\<gamma>' C\<^sub>r_\<gamma>'[symmetric] C\<^sub>r_\<gamma>'\<^sub>G
        by simp

      ultimately show
        "\<exists>N\<^sub>G \<subseteq> \<Union> (ground_instances ` {(\<V>\<^sub>E, E), (\<V>\<^sub>C, C)}).
          ground.G_entails N\<^sub>G {clause.to_ground (C\<^sub>r \<cdot> \<gamma>)}"
        by blast
    qed

    then show ?thesis
      unfolding demodulationI(1-3) entails_def
      by (metis insert_commute)
  qed
qed

end

end
