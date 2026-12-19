theory Polymorphic_Superposition_Simplification_Example
  imports
    Superposition_Calculus_Instances.Polymorphic_Superposition
    Superposition_Calculus_Simplification.Superposition_Simplification
    Sorted_Free_Term_Examples.Polymorphic_Nonground_Term_Type_System_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Simplification on polymorphic terms\<close>

text \<open>The calculus of \<open>Polymorphic_Superposition_Example\<close>, interpreted again as explained in
  \<open>Monomorphic_Superposition_Example\<close>.\<close>

interpretation example: pterm_superposition_clause where
  base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped
  by unfold_locales

interpretation example: pterm_superposition_calculus where
  base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped and
  less\<^sub>t = example.pterm.view_less and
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


section \<open>Simplification of a polymorphic clause\<close>

text \<open>Every simplification rule on clauses over the polymorphic lists of the example, in the order
  of \<open>Levelled_Superposition_Simplification_Example\<close>, whose texts explain the lemmas; the texts
  here name the clauses. The side clauses have a type variable \<open>\<alpha>\<close>, an element \<open>x : \<alpha>\<close> and a list
  \<open>xs : List \<alpha>\<close>: the type variable \<open>0\<close> and the term variables \<open>0\<close> and \<open>1\<close>, and the environment
  types exactly these three. The matcher instantiates \<open>\<alpha>\<close> with \<open>Int\<close>, \<open>x\<close> with \<open>zero\<close> and \<open>xs\<close> with
  \<open>nil\<langle>Int\<rangle>\<close>; its instances are ground.\<close>

abbreviation poly_env ::
  "nat + nat \<Rightarrow> (kind + (example_tycon, nat, example_symbol, nat) pexpr) option" where
  "poly_env \<equiv> [Inl 0 \<mapsto> Inl Star, Inr 0 \<mapsto> Inr (Inl (Var 0)), Inr 1 \<mapsto> Inr (Inl (List (Var 0)))]"

abbreviation poly_matcher :: "(example_tycon, nat, example_symbol, nat) psubst" where
  "poly_matcher \<equiv> (Var(0 := Int), PVar(0 := zero, 1 := nil\<langle>Int\<rangle>))"

text \<open>The matcher is typed, as in the levelled example.\<close>

lemma poly_matcher_type_preserving:
  "example.pterm.type_preserving poly_env Map.empty poly_matcher"
proof (intro ballI allI impI, goal_cases)
  case (1 x \<tau>)

  show ?case
  proof (cases x)
    case (Inl \<alpha>)

    show ?thesis
      using 1
      unfolding Inl
      by (simp add: pterm.id_def example.welltyped_type_iff split: if_splits)
  next
    case (Inr y)

    have "example.pterm.welltyped poly_env (Inr (PVar y)) \<tau>"
      using 1
      unfolding Inr
      by (simp add: pterm.id_def)

    then have "y = 0 \<and> \<tau> = Inr (Inl (Var 0)) \<or> y = 1 \<and> \<tau> = Inr (Inl (List (Var 0)))"
      by (simp add: example.welltyped_PVar_iff split: if_splits)

    then show ?thesis
    proof (elim disjE conjE)
      assume "y = 0" "\<tau> = Inr (Inl (Var 0))"

      then show ?thesis
        unfolding Inr
        by (simp add: pterm_arrow_type pterm_arrow_PVar example.welltyped_PFun_iff
            example.welltyped_type_iff)
    next
      assume "y = 1" "\<tau> = Inr (Inl (List (Var 0)))"

      then show ?thesis
        unfolding Inr
        by (auto simp: pterm_arrow_type pterm_arrow_PVar example.welltyped_PFun_iff
            example.welltyped_type_iff)
    qed
  qed
qed

lemma poly_matcher:
  assumes "example.clause.is_welltyped poly_env C"
  shows "example.clause.type_preserving_on_dependencies poly_env poly_matcher Map.empty C"
  using
    example.clause.is_welltyped_imp_welltyped_env_on[OF assms]
    poly_matcher_type_preserving
  by fast

lemma poly_unit_welltyped:
  "example.clause.is_welltyped poly_env {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) \<approx> PVar 1#}"
  "example.clause.is_welltyped poly_env {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) !\<approx> PVar 1#}"
  by (auto simp: example.welltyped_PFun_iff example.welltyped_PVar_iff example.welltyped_type_iff)

text \<open>Strict subsumption by the unit clause \<open>cons\<langle>\<alpha>\<rangle>(x, xs) \<not>\<approx> xs\<close>.\<close>

lemma polymorphic_subsumption:
  "example.subsumption
    {(poly_env, {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) !\<approx> PVar 1#})}
    (Map.empty, {#cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) !\<approx> nil\<langle>Int\<rangle>, zero \<approx> zero#})
    {}"
  (is "example.subsumption {(_, ?D)} (_, ?C) {}")
proof -

  have "example.clause.subst ?D poly_matcher \<subset># ?C"
    by (simp add: pterm_arrow_PVar pterm_arrow_PFun)

  then show ?thesis
    by (rule example.subsumption_if_strict_instance[OF
          poly_unit_welltyped(2) poly_matcher[OF poly_unit_welltyped(2)]])
qed

lemmas polymorphic_subsumption_redundant =
  example.subsumption.rule_redundant[OF polymorphic_subsumption]

text \<open>Subsumption of the ground instance alone, the equal case.\<close>

lemma polymorphic_subsumption_equal:
  "example.subsumption
    {(poly_env, {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) !\<approx> PVar 1#})}
    (Map.empty, {#cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) !\<approx> nil\<langle>Int\<rangle>#})
    {}"
  (is "example.subsumption {(_, ?D)} (_, ?C) {}")
proof (rule example.subsumption_if_strictly_generalizes[OF
      refl poly_unit_welltyped(2) poly_matcher[OF poly_unit_welltyped(2)]])

  show "example.clause.subst ?D poly_matcher \<subseteq># ?C"
    by (simp add: pterm_arrow_PVar pterm_arrow_PFun)

  have C_ground: "example.clause.is_ground ?C"
    using
      pterm.is_ground_Node[of "Inl (Node Int_tycon [])"]
      pterm.is_ground_Node[of "Inr (Term_Node Int_zero [] [])"]
      pterm.is_ground_Node[of "Inr (Term_Node List_nil [Int] [])"]
      pterm.is_ground_Node[of "Inr (Term_Node List_cons [Int] [zero, nil\<langle>Int\<rangle>])"]
    by (auto simp: example.literal.is_ground_iff)

  show "\<not> example.clause.generalizes ?C ?D"
    unfolding example.clause.generalizes_def example.clause.subst_ident_if_ground[OF C_ground]
    by simp
qed

lemmas polymorphic_subsumption_equal_redundant =
  example.subsumption.rule_redundant[OF polymorphic_subsumption_equal]

text \<open>Demodulation by the unit equation \<open>cons\<langle>\<alpha>\<rangle>(x, xs) \<approx> xs\<close> at the ground clause \<open>cons\<langle>Int\<rangle>(zero,
  nil\<langle>Int\<rangle>) \<not>\<approx> nil\<langle>Int\<rangle>\<close>.\<close>

lemma polymorphic_demodulation:
  "example.demodulation
    {(poly_env, {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) \<approx> PVar 1#})}
    (Map.empty, {#cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) !\<approx> nil\<langle>Int\<rangle>#})
    {(Map.empty, {#nil\<langle>Int\<rangle> !\<approx> nil\<langle>Int\<rangle>#})}"
  (is "example.demodulation {(_, {#?l \<approx> ?r#})} (_, {#?A !\<approx> ?B#}) _")
proof -

  note nodes_ground =
    pterm.is_ground_Node[of "Inl (Node Int_tycon [])"]
    pterm.is_ground_Node[of "Inr (Term_Node Int_zero [] [])"]
    pterm.is_ground_Node[of "Inr (Term_Node List_nil [Int] [])"]
    pterm.is_ground_Node[of "Inr (Term_Node List_cons [Int] [zero, nil\<langle>Int\<rangle>])"]

  have less:
    "example.pterm.view_less (snd (pterm.arrow poly_matcher) ?r)
      (snd (pterm.arrow poly_matcher) ?l)"
    using tail_less_cons
    by (auto simp: pterm_arrow_PVar pterm_arrow_PFun)

  have vars:
    "pterm.view_all_vars (snd (pterm.arrow poly_matcher) ?r) \<subseteq> example.clause.vars {#?A !\<approx> ?B#}"
    using nodes_ground
    by (simp add: pterm_arrow_PVar pterm_arrow_PFun)

  have E_subst: "example.clause.subst {#?l \<approx> ?r#} poly_matcher = {#?A \<approx> ?B#}"
    by (simp add: pterm_arrow_PVar pterm_arrow_PFun)

  have order:
    "example.clause.order.multiset_extension (example.clause.subst {#?l \<approx> ?r#} poly_matcher)
      {#?A !\<approx> ?B#}"
    unfolding
      E_subst example.less\<^sub>c_def
      multp_singleton_singleton[OF example.uprod_literal.order.transp]
    by (rule example.Pos_less_Neg)

  show ?thesis
    by (rule example.demodulationI[where \<P> = Neg and c = \<box> and s = ?B and C' = "{#}",
          OF _ poly_unit_welltyped(1) poly_matcher[OF poly_unit_welltyped(1)] less vars order])
      (auto simp: pterm_arrow_PVar pterm_arrow_PFun)
qed

lemmas polymorphic_demodulation_redundant =
  example.demodulation.rule_redundant[OF polymorphic_demodulation]

text \<open>The matcher of a demodulation has to be typed. So the equation \<open>x \<approx> zero\<close> with
  \<open>x : Int\<close> does not rewrite \<open>nil\<langle>Int\<rangle> \<not>\<approx> nil\<langle>Int\<rangle>\<close> at \<open>nil\<langle>Int\<rangle>\<close>, although \<open>x\<close> matches
  \<open>nil\<langle>Int\<rangle>\<close> as an untyped term: no typed matcher maps \<open>x\<close> to a list.\<close>

text \<open>Subsumption resolution by the positive unit clause \<open>cons\<langle>\<alpha>\<rangle>(x, xs) \<approx> xs\<close>, at the ground
  clause of the strict subsumption.\<close>

lemma polymorphic_subsumption_resolution:
  "example.subsumption_resolution
    {(poly_env, {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) \<approx> PVar 1#})}
    (Map.empty, {#cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) !\<approx> nil\<langle>Int\<rangle>, zero \<approx> zero#})
    {(Map.empty, {#zero \<approx> zero#})}"
  by (rule example.subsumption_resolutionI[where \<P> = Pos and \<P>' = Neg and D' = "{#}" and
        a = "Upair (cons\<langle>Var 0\<rangle>(PVar 0, PVar 1)) (PVar 1)",
        OF _ poly_unit_welltyped(1) poly_matcher[OF poly_unit_welltyped(1)]])
    (auto simp: pterm_arrow_PVar pterm_arrow_PFun)

lemmas polymorphic_subsumption_resolution_redundant =
  example.subsumption_resolution.rule_redundant[OF polymorphic_subsumption_resolution]

lemmas polymorphic_subsumption_resolution_sound =
  example.subsumption_resolution.rule_sound[OF polymorphic_subsumption_resolution]

lemma polymorphic_tautology:
  "example.tautology {}
    (poly_env,
      {#cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) \<approx> PVar 1, cons\<langle>Var 0\<rangle>(PVar 0, PVar 1) !\<approx> PVar 1#})
    {}"
  by (rule example.tautology.complementary[where
        s = "cons\<langle>Var 0\<rangle>(PVar 0, PVar 1)" and t = "PVar 1"])
    auto

lemmas polymorphic_tautology_redundant = example.tautology.rule_redundant[OF polymorphic_tautology]

text \<open>A negative literal \<open>t \<not>\<approx> t\<close> is deleted from a welltyped clause, and so is a duplicate
  literal.\<close>

lemma polymorphic_reflexive_literal_deletion:
  "example.reflexive_literal_deletion {}
    (Map.empty, {#nil\<langle>Int\<rangle> !\<approx> nil\<langle>Int\<rangle>, zero \<approx> zero#})
    {(Map.empty, {#zero \<approx> zero#})}"
  by (rule example.reflexive_literal_deletionI[where t = "nil\<langle>Int\<rangle>"])
    (auto simp: example.welltyped_PFun_iff example.welltyped_type_iff)

lemmas polymorphic_reflexive_literal_deletion_redundant =
  example.reflexive_literal_deletion.rule_redundant[OF polymorphic_reflexive_literal_deletion]

lemmas polymorphic_reflexive_literal_deletion_sound =
  example.reflexive_literal_deletion.rule_sound[OF polymorphic_reflexive_literal_deletion]

lemma polymorphic_duplicate_literal_deletion:
  "example.duplicate_literal_deletion {}
    (Map.empty, {#zero \<approx> zero, zero \<approx> zero#})
    {(Map.empty, {#zero \<approx> zero#})}"
  by (rule example.duplicate_literal_deletionI[where C' = "{#}"]) simp

lemmas polymorphic_duplicate_literal_deletion_redundant =
  example.duplicate_literal_deletion.rule_redundant[OF polymorphic_duplicate_literal_deletion]

lemmas polymorphic_duplicate_literal_deletion_sound =
  example.duplicate_literal_deletion.rule_sound[OF polymorphic_duplicate_literal_deletion]

end
