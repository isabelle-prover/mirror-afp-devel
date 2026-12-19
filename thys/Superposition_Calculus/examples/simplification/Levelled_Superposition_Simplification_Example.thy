theory Levelled_Superposition_Simplification_Example
  imports
    Superposition_Calculus_Instances.Levelled_Superposition
    Superposition_Calculus_Simplification.Superposition_Simplification
    Sorted_Free_Term_Examples.Levelled_Nonground_Term_Type_System_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Simplification on levelled terms\<close>

text \<open>The calculus of \<open>Levelled_Superposition_Example\<close>, interpreted again as explained in
  \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation example: lterm_superposition_clause where
  base_welltyped = example.lterm.welltyped and welltyped = "example.lterm.view_welltyped 0"
  by unfold_locales

interpretation example: lterm_superposition_calculus where
  base_welltyped = example.lterm.welltyped and welltyped = "example.lterm.view_welltyped 0" and
  less\<^sub>t = "example.lterm.view_less 0" and
  select_by = select_max and tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

text \<open>The simplification rules and the derivations with them, as in
  \<open>Monomorphic_Superposition_Simplification_Example\<close>.\<close>

thm
  example.subsumption.rule_redundant
  example.subsumption_if_strictly_generalizes
  example.demodulation.rule_redundant
  example.demodulation.rule_sound
  example.tautology.rule_redundant
  example.subsumption_resolution.rule_redundant
  example.subsumption_resolution.rule_sound
  example.duplicate_literal_deletion.rule_redundant
  example.duplicate_literal_deletion.rule_sound
  example.reflexive_literal_deletion.rule_redundant
  example.reflexive_literal_deletion.rule_sound
  example.saturation_steps_sound
  example.saturation_steps_complete


section \<open>Simplification of a dependent clause\<close>

text \<open>Subsumption in the strict and in the equal case, demodulation, subsumption resolution and
  tautology deletion, with clauses over variables on three levels: @{text \<kappa>} on level @{text 2}
  is a kind, @{text \<alpha>s} on level @{text 1} a list of types of kind @{text \<kappa>}, and @{text n}
  and @{text ns} on level @{text 0} are a length of @{text \<alpha>s} and a list of such lengths. They
  are the variables @{text 0} to @{text 3}, and the environment types exactly these four. The
  matcher instantiates the kind and the list of types, and with them the type
  @{text "Len\<langle>\<kappa>\<rangle>(\<alpha>s)"} of @{text n}; its instances are ground.\<close>

abbreviation dependent_env :: "nat lvar \<Rightarrow> (lconst + (example_symbol, nat) lexpr) option" where
  "dependent_env \<equiv>
    [(2, 0) \<mapsto> Inr (3, \<U>), (1, 1) \<mapsto> Inr (2, List (LVar 0)),
      (0, 2) \<mapsto> Inr (1, Len\<langle>LVar 0\<rangle>(LVar 1)), (0, 3) \<mapsto> Inr (1, List (Len\<langle>LVar 0\<rangle>(LVar 1)))]"

abbreviation dependent_matcher :: "(example_symbol, nat) lsubst" where
  "dependent_matcher \<equiv>
    lid((2, 0) := \<U>, (1, 1) := \<llangle>\<rrangle>, (0, 2) := nil_len\<langle>\<U>\<rangle>, (0, 3) := nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>)"

text \<open>The matcher gives every variable that the environment types a ground instance of its
  instantiated type, and the other variables have no type. So it is a typed matcher into the empty
  environment for every clause that is welltyped in the environment, whatever the dependencies of
  its variables.\<close>

lemma dependent_matcher_type_preserving:
  "example.lterm.type_preserving dependent_env Map.empty dependent_matcher"
  by (auto simp: lapply_def lid_def example.welltyped_LVar_iff example.welltyped_LFun_inst_iff
      numeral_2_eq_2 numeral_3_eq_3 split: if_splits)

lemma dependent_matcher:
  assumes "example.clause.is_welltyped dependent_env C"
  shows
    "example.clause.type_preserving_on_dependencies dependent_env dependent_matcher Map.empty C"
  using
    example.clause.is_welltyped_imp_welltyped_env_on[OF assms]
    dependent_matcher_type_preserving
  by blast

text \<open>The unit clause @{text "cons\<langle>Len\<langle>\<kappa>\<rangle>(\<alpha>s)\<rangle>(n, ns) !\<approx> ns"} subsumes a ground clause with one
  literal more, so the subsumption is strict. The ground clause is welltyped, so it has a ground
  instance, which is redundant.\<close>

lemma dependent_subsumption:
  "example.subsumption
    {(dependent_env, {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) !\<approx> LVar 3#})}
    (Map.empty,
      {#cons\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>(nil_len\<langle>\<U>\<rangle>, nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>) !\<approx> nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>,
        len_nat\<langle>\<U>, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>) \<approx> zero#})
    {}"
  (is "example.subsumption {(_, ?D)} (_, ?C) {}")
proof -

  have welltyped: "example.clause.is_welltyped dependent_env ?D"
    by (simp add: example.welltyped_LFun_inst_iff example.welltyped_LVar_iff numeral_2_eq_2
        numeral_3_eq_3)

  have "example.clause.subst ?D dependent_matcher \<subset># ?C"
    by simp

  then show ?thesis
    by (rule example.subsumption_if_strict_instance[OF welltyped dependent_matcher[OF welltyped]])
qed

lemma dependent_subsumed_welltyped:
  "example.clause.is_welltyped Map.empty
    {#cons\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>(nil_len\<langle>\<U>\<rangle>, nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>) !\<approx> nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>,
      len_nat\<langle>\<U>, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>) \<approx> zero#}"
  by (simp add: example.welltyped_LFun_inst_iff numeral_2_eq_2 numeral_3_eq_3)

lemmas dependent_subsumption_redundant =
  example.subsumption.rule_redundant[OF dependent_subsumption]

text \<open>The unit equation @{text "cons\<langle>Len\<langle>\<kappa>\<rangle>(\<alpha>s)\<rangle>(n, ns) \<approx> ns"} rewrites the ground clause with the
  same matcher. The instance of the equation is oriented, since a list is above its tail, and below
  the clause, since a positive literal is below the negative literal of the same atom.\<close>

lemma tail_less_cons: "example.lterm.view_less 0 ts (cons\<langle>\<tau>\<rangle>(t, ts))"
  using
    example.lterm.less_kbo_Node_if_less_eq_arg[where
      n = "LNode 0 List_cons [(1, \<tau>), (0, t), (0, ts)]" and i = 2, OF example.lterm.kbo.refl]
  unfolding example.lterm.view_less_def
  by simp

lemma dependent_demodulation:
  "example.demodulation
    {(dependent_env, {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) \<approx> LVar 3#})}
    (Map.empty,
      {#cons\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>(nil_len\<langle>\<U>\<rangle>, nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>) !\<approx> nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>#})
    {(Map.empty, {#nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle> !\<approx> nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>#})}"
  (is "example.demodulation {(_, {#?l \<approx> ?r#})} (_, {#?A !\<approx> ?B#}) _")
proof -

  have welltyped: "example.clause.is_welltyped dependent_env {#?l \<approx> ?r#}"
    by (simp add: example.welltyped_LFun_inst_iff example.welltyped_LVar_iff numeral_2_eq_2
        numeral_3_eq_3)

  have less:
    "example.lterm.view_less 0 (lterm_subst dependent_matcher 0 ?r)
      (lterm_subst dependent_matcher 0 ?l)"
    using tail_less_cons
    by simp

  have vars:
    "lterm.view_all_vars 0 (lterm_subst dependent_matcher 0 ?r) \<subseteq>
      example.clause.vars {#?A !\<approx> ?B#}"
    by simp

  have E_subst: "example.clause.subst {#?l \<approx> ?r#} dependent_matcher = {#?A \<approx> ?B#}"
    by simp

  have order:
    "example.clause.order.multiset_extension (example.clause.subst {#?l \<approx> ?r#} dependent_matcher)
      {#?A !\<approx> ?B#}"
    unfolding
      E_subst example.less\<^sub>c_def
      multp_singleton_singleton[OF example.uprod_literal.order.transp]
    by (rule example.Pos_less_Neg)

  show ?thesis
    by
      (rule example.demodulationI[where \<P> = Neg and c = "[]" and s = ?B and C' = "{#}",
        OF _ welltyped dependent_matcher[OF welltyped] less vars order])
      (simp_all add: lctxt_apply_def)
qed

lemmas dependent_demodulation_redundant =
  example.demodulation.rule_redundant[OF dependent_demodulation]

text \<open>Both unit clauses are welltyped in the environment.\<close>

lemma dependent_unit_welltyped:
  "example.clause.is_welltyped dependent_env
    {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) \<approx> LVar 3#}"
  "example.clause.is_welltyped dependent_env
    {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) !\<approx> LVar 3#}"
  by (simp_all add: example.welltyped_LFun_inst_iff example.welltyped_LVar_iff numeral_2_eq_2
      numeral_3_eq_3)

text \<open>The unit clause @{text "cons\<langle>Len\<langle>\<kappa>\<rangle>(\<alpha>s)\<rangle>(n, ns) !\<approx> ns"} also subsumes its ground
  instance alone. The instance is then the whole clause, so the tiebreaker of the calculus, the
  strict generalization of clauses, has to order the two: a ground clause generalizes only
  itself.\<close>

lemma dependent_subsumption_equal:
  "example.subsumption
    {(dependent_env, {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) !\<approx> LVar 3#})}
    (Map.empty,
      {#cons\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>(nil_len\<langle>\<U>\<rangle>, nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>) !\<approx> nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>#})
    {}"
  (is "example.subsumption {(_, ?D)} (_, ?C) {}")
proof -

  have C_ground: "example.clause.is_ground ?C"
    by (simp add: example.literal.is_ground_iff)

  have not_generalizes: "\<not> example.clause.generalizes ?C ?D"
    unfolding example.clause.generalizes_def example.clause.subst_ident_if_ground[OF C_ground]
    by simp

  show ?thesis
  proof (rule example.subsumption_if_strictly_generalizes[OF
        refl dependent_unit_welltyped(2) dependent_matcher[OF dependent_unit_welltyped(2)]])

    show "example.clause.subst ?D dependent_matcher \<subseteq># ?C"
      by simp

    show "\<not> example.clause.generalizes ?C ?D"
      using not_generalizes .
  qed
qed

lemmas dependent_subsumption_equal_redundant =
  example.subsumption.rule_redundant[OF dependent_subsumption_equal]

text \<open>The positive unit clause @{text "cons\<langle>Len\<langle>\<kappa>\<rangle>(\<alpha>s)\<rangle>(n, ns) \<approx> ns"} removes the negated
  ground instance from the ground clause of the strict subsumption, which is welltyped. The
  shortened clause makes the ground clause redundant and follows from the two.\<close>

lemma dependent_subsumption_resolution:
  "example.subsumption_resolution
    {(dependent_env, {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) \<approx> LVar 3#})}
    (Map.empty,
      {#cons\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>(nil_len\<langle>\<U>\<rangle>, nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>) !\<approx> nil\<langle>Len\<langle>\<U>\<rangle>(\<llangle>\<rrangle>)\<rangle>,
        len_nat\<langle>\<U>, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>) \<approx> zero#})
    {(Map.empty, {#len_nat\<langle>\<U>, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>) \<approx> zero#})}"
  by
    (rule example.subsumption_resolutionI[where \<P> = Pos and \<P>' = Neg and D' = "{#}" and
      a = "Upair (cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3)) (LVar 3)",
      OF _ dependent_unit_welltyped(1) dependent_matcher[OF dependent_unit_welltyped(1)]])
    simp_all

lemmas dependent_subsumption_resolution_redundant =
  example.subsumption_resolution.rule_redundant[OF dependent_subsumption_resolution]

lemmas dependent_subsumption_resolution_sound =
  example.subsumption_resolution.rule_sound[OF dependent_subsumption_resolution]

text \<open>A clause with an atom that occurs both positive and negative is a tautology.\<close>

lemma dependent_tautology:
  "example.tautology {}
    (dependent_env,
      {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) \<approx> LVar 3,
        cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) !\<approx> LVar 3#})
    {}"
  by
    (rule example.tautology.complementary[where
      s = "cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3)" and t = "LVar 3"])
    simp_all

lemmas dependent_tautology_redundant = example.tautology.rule_redundant[OF dependent_tautology]

text \<open>The deletion is not vacuous: the matcher preserves the types of the variables also into the
  environment of the tautology and grounds it, so the tautology has a typed ground instance.\<close>

lemma dependent_matcher_type_preserving_within:
  "example.lterm.type_preserving dependent_env dependent_env dependent_matcher"
  by (auto simp: lapply_def lid_def example.welltyped_LVar_iff example.welltyped_LFun_inst_iff
      numeral_2_eq_2 numeral_3_eq_3 split: if_splits)

lemma dependent_tautology_ground_instance:
  "example.clause.is_typed_ground_instance dependent_env
    {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) \<approx> LVar 3,
      cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) !\<approx> LVar 3#}
    dependent_matcher"
  (is "example.clause.is_typed_ground_instance _ ?C _")
proof -

  have welltyped: "example.clause.is_welltyped dependent_env ?C"
    by (simp add: example.welltyped_LFun_inst_iff example.welltyped_LVar_iff numeral_2_eq_2
        numeral_3_eq_3)

  have ground: "example.clause.is_ground (example.clause.subst ?C dependent_matcher)"
    by (simp add: example.literal.is_ground_iff)

  show ?thesis
    using
      welltyped ground example.clause.is_welltyped_imp_welltyped_env_on[OF welltyped]
      dependent_matcher_type_preserving_within
    by blast
qed

lemma dependent_tautology_has_ground_instances:
  "example.ground_instances
    (dependent_env,
      {#cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) \<approx> LVar 3,
        cons\<langle>Len\<langle>LVar 0\<rangle>(LVar 1)\<rangle>(LVar 2, LVar 3) !\<approx> LVar 3#}) \<noteq> {}"
  using dependent_tautology_ground_instance
  unfolding example.ground_instances_def fst_conv snd_conv
  by fast

end
