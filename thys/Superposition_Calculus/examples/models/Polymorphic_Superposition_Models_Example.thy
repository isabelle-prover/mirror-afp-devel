theory Polymorphic_Superposition_Models_Example
  imports
    Superposition_Calculus_Instances_Models.Polymorphic_Superposition_Witness
    Sorted_Free_Term_Examples.Polymorphic_Nonground_Term_Type_System_Examples
    First_Order_Clause.Selection_Function_Select_Max
begin


section \<open>Models of superposition on polymorphic terms\<close>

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


section \<open>A structure with a value that no ground term has\<close>

text \<open>Every type has the values \<open>0\<close> and \<open>1\<close>, and the types themselves have the value \<open>2\<close>, the
  only value of kind \<open>\<star>\<close>. Every symbol has the value \<open>0\<close>, so no ground term has the value \<open>1\<close>.\<close>

fun example_operation ::
  "example_tycon \<times> nat + example_symbol \<times> nat \<times> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "example_operation (Inl _) _ = 2"
| "example_operation (Inr _) _ = 0"

definition example_elements :: "nat \<Rightarrow> nat set" where
  "example_elements v = {0, 1}"

definition example_const_elements :: "kind \<Rightarrow> nat set" where
  "example_const_elements \<kappa> = {2}"

interpretation_ext example.pterm: sorted_free_term_operations where
  operation = example_operation and elements = example_elements and
  const_elements = example_const_elements
  via sorted_free_term_type_system
  by unfold_locales

interpretation example: pterm_tf1_algebra where
  type_arity = example_arity and decl = example_decl and operation = example_operation and
  elements = example_elements and const_elements = example_const_elements
proof unfold_locales
  fix sh xs As B vs \<alpha>
  assume sig:
    "(xs, As, B) \<in>
      example.pterm.shaped_sig (pi_sig example.pterm_kinds (tf1_decl example.pterm_decl)) sh"

  from sig[unfolded example.pterm.mem_shaped_sig_iff, THEN conjunct1]
  show "example_operation sh vs \<in> example.pterm.type_elements B \<alpha>"
    by
      (cases sh rule: example.pterm_decl.cases)
      (auto simp: mem_pi_sig_tf1_iff example_elements_def example_const_elements_def
        example.pterm.type_elements_def)
qed


section \<open>Checks of the notion of model\<close>


subsection \<open>A value without a name\<close>

text \<open>As in \<open>Monomorphic_Superposition_Models_Example\<close>, the operations give a structure of the
  calculus (\<^locale>\<open>pterm_superposition_calculus_algebra\<close>).\<close>

interpretation example: pterm_superposition_calculus_algebra where
  type_arity = example_arity and decl = example_decl and operation = example_operation and
  elements = example_elements and const_elements = example_const_elements and
  less\<^sub>t = example.pterm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

lemma example_eval_PFun [simp]: "example.pterm.eval (Inr (PFun g \<tau>s ts)) \<alpha> = 0"
  using example.pterm.eval_Node[of "Inr (Term_Node g \<tau>s ts)" \<alpha>]
  by simp

lemma example_eval_PVar [simp]: "example.pterm.eval (Inr (PVar x)) \<alpha> = \<alpha> (Inr x)"
  using example.pterm.eval_return[OF has_vars_pexpr_out, of "Inr x" \<alpha>]
  by simp

text \<open>The structure models \<open>cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) \<approx> nil\<langle>Int\<rangle>\<close>: both sides have the value
  \<open>0\<close>.\<close>

lemma example_models_cons_nil:
  "example.models {(\<V>, {#Pos (Upair cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) nil\<langle>Int\<rangle>)#})}"
  unfolding example.models_def
  by (simp add: example.satisfies_Pair)

text \<open>The structure does not satisfy \<open>cons\<langle>Int\<rangle>(zero, xs) \<approx> xs\<close> with \<open>xs : List Int\<close>: the value
  \<open>1\<close> is a value of \<open>List Int\<close>, and \<open>cons\<langle>Int\<rangle>(zero, xs)\<close> has the value \<open>0\<close> under it.\<close>

lemma example_not_models_cons_xs:
  "\<not> example.models
    {([Inr xs \<mapsto> Inr (Inl (List Int))], {#Pos (Upair cons\<langle>Int\<rangle>(zero, PVar xs) (PVar xs))#})}"
proof -

  have xs:
    "example.pterm.welltyped [Inr xs \<mapsto> Inr (Inl (List Int))] (Inr (PVar xs))
      (Inr (Inl (List Int)))"
    by (simp add: example.welltyped_PVar_iff example.welltyped_type_iff)

  have cons_xs:
    "example.pterm.welltyped [Inr xs \<mapsto> Inr (Inl (List Int))] (Inr cons\<langle>Int\<rangle>(zero, PVar xs))
      (Inr (Inl (List Int)))"
    by (auto simp: example.welltyped_PVar_iff example.welltyped_PFun_iff
        example.welltyped_type_iff)

  have valuation:
    "example.pterm.typed_valuation_on X [Inr xs \<mapsto> Inr (Inl (List Int))] (\<lambda>_. 1)" for X
    unfolding example.pterm.typed_valuation_on_def
  proof (intro ballI conjI allI impI)
    fix y \<upsilon>
    assume
      "example.pterm.welltyped [Inr xs \<mapsto> Inr (Inl (List Int))] (pterm.apply_subst y pterm.id) \<upsilon>"

    then have "[Inr xs \<mapsto> Inr (Inl (List Int))] y = Some \<upsilon>"
      unfolding
        pterm.apply_subst_id_subst[OF has_vars_pexpr_out]
        example.pterm.welltyped_return_iff[OF has_vars_pexpr_out]
      by simp

    then have "\<upsilon> = Inr (Inl (List Int))"
      by (simp split: if_splits)

    then show "example.pterm.has_type (\<lambda>_. 1) 1 \<upsilon>"
      by (simp add: example.pterm.has_type_def example_elements_def)
  next
    fix y

    show "example.pterm.is_valid_value y 1"
      by (simp add: example.pterm.is_valid_value_def)
  qed

  note env_xs = example.pterm.welltyped_env_on_if_welltyped[OF xs]

  note env_cons_xs = example.pterm.welltyped_env_on_if_welltyped[OF cons_xs]

  show ?thesis
    unfolding example.models_def
    using xs cons_xs env_xs env_cons_xs valuation
    by (fastforce simp: example.satisfies_Pair)
qed


subsection \<open>A refuted set\<close>

text \<open>Two saturation steps reach the empty clause from \<open>nil\<langle>Int\<rangle> \<approx> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>)\<close>
  and \<open>nil\<langle>Int\<rangle> \<not>\<approx> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>)\<close>. First the equation rewrites the negative clause
  to \<open>nil\<langle>Int\<rangle> \<not>\<approx> nil\<langle>Int\<rangle>\<close> by demodulation: a list is above its tail, and a positive literal is
  below the negative literal of the same atom.\<close>

lemma refuted_set_demodulation:
  "example.demodulation
    {(\<V>, {#Pos (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#})}
    (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#})
    {(\<V>, {#Neg (Upair nil\<langle>Int\<rangle> nil\<langle>Int\<rangle>)#})}"
  (is "example.demodulation {(_, {#?r \<approx> ?l#})} (_, {#?A !\<approx> ?B#}) _")
proof -

  note nodes_ground =
    pterm.is_ground_Node[of "Inl (Node Int_tycon [])"]
    pterm.is_ground_Node[of "Inr (Term_Node Int_zero [] [])"]
    pterm.is_ground_Node[of "Inr (Term_Node List_nil [Int] [])"]
    pterm.is_ground_Node[of "Inr (Term_Node List_cons [Int] [zero, nil\<langle>Int\<rangle>])"]

  have welltyped: "example.clause.is_welltyped \<V> {#?r \<approx> ?l#}"
    by (fastforce simp: example.welltyped_PFun_iff example.welltyped_type_iff)

  have ground: "example.clause.is_ground {#?r \<approx> ?l#}"
    using nodes_ground
    by (auto simp: example.literal.is_ground_iff)

  then have type_preserving:
    "example.clause.type_preserving_on_dependencies \<V> pterm.id \<V> {#?r \<approx> ?l#}"
    by (rule example.clause.type_preserving_on_dependencies_if_ground)

  have less:
    "example.pterm.view_less (snd (pterm.arrow pterm.id) ?r) (snd (pterm.arrow pterm.id) ?l)"
    using tail_less_cons
    by auto

  have vars:
    "pterm.view_all_vars (snd (pterm.arrow pterm.id) ?r) \<subseteq> example.clause.vars {#?A !\<approx> ?B#}"
    using nodes_ground
    by simp

  have E_subst: "example.clause.subst {#?r \<approx> ?l#} pterm.id = {#?A \<approx> ?B#}"
    by simp

  have order:
    "example.clause.order.multiset_extension (example.clause.subst {#?r \<approx> ?l#} pterm.id)
      {#?A !\<approx> ?B#}"
    unfolding
      E_subst example.less\<^sub>c_def
      multp_singleton_singleton[OF example.uprod_literal.order.transp]
    by (rule example.Pos_less_Neg)

  show ?thesis
  proof (rule example.demodulationI[where \<P> = Neg and c = \<box> and s = ?A and C' = "{#}",
        OF _ welltyped type_preserving less vars order])

    show "Neg \<in> {Pos, Neg}"
      by simp
  next

    show "{#?r \<approx> ?l#} = {#?l \<approx> ?r#}"
      by simp
  next

    show "{#?A !\<approx> ?B#} = {#(\<lambda>(x, y). PFun x y)\<langle>\<box>;snd (pterm.arrow pterm.id) ?l\<rangle> !\<approx> ?A#}"
      by simp
  next

    show "{#?A !\<approx> ?A#} = {#(\<lambda>(x, y). PFun x y)\<langle>\<box>;snd (pterm.arrow pterm.id) ?r\<rangle> !\<approx> ?A#}"
      by simp
  qed
qed

text \<open>Then equality resolution derives the empty clause from \<open>nil\<langle>Int\<rangle> \<not>\<approx> nil\<langle>Int\<rangle>\<close>, with the
  identity as unifier.\<close>

lemma refuted_set_eq_resolution:
  "example.eq_resolution (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> nil\<langle>Int\<rangle>)#}) (\<V>, {#})"
  (is "example.eq_resolution (_, {#?L#}) _")
proof -

  have nil_ground: "pterm.view.sort_is_viewable nil\<langle>Int\<rangle>"
    using
      pterm.is_ground_Node[of "Inl (Node Int_tycon [])"]
      pterm.is_ground_Node[of "Inr (Term_Node List_nil [Int] [])"]
    by simp

  have nil_welltyped: "example.pterm.typed.view.is_welltyped \<V> nil\<langle>Int\<rangle>"
    by (fastforce simp: example.welltyped_PFun_iff example.welltyped_type_iff)

  have env: "example.pterm.welltyped_env_on {} \<V>"
    by simp

  have within:
    "example.pterm.type_preserving_within (example.pterm.dependency_closure \<V> {}) \<V> pterm.id"
    by simp

  have vars: "pterm.view_all_vars nil\<langle>Int\<rangle> \<union> pterm.view_all_vars nil\<langle>Int\<rangle> \<subseteq> {}"
    using nil_ground
    by simp

  obtain \<mu> where
    imgu: "example.pterm.typed.view.is_typed_imgu \<V> \<mu> {{nil\<langle>Int\<rangle>, nil\<langle>Int\<rangle>}}" and
    absorbed: "pterm.comp \<mu> pterm.id = pterm.id"
    using
      example.term.obtain_absorbed_typed_imgu[OF env within vars nil_welltyped nil_welltyped refl]
    by auto

  have \<mu>_id: "\<mu> = pterm.id"
    using absorbed
    by simp

  have maximal: "example.is_maximal ?L {#?L#}"
    unfolding example.uprod_literal.order.order.is_maximal_in_mset_iff
    by simp

  show ?thesis
  proof (rule example.eq_resolutionI[where l = ?L and D' = "{#}" and t = "nil\<langle>Int\<rangle>" and
        t' = "nil\<langle>Int\<rangle>" and \<mu> = pterm.id])

    show "example.pterm.typed.view.is_typed_imgu \<V> pterm.id {{nil\<langle>Int\<rangle>, nil\<langle>Int\<rangle>}}"
      using imgu
      unfolding \<mu>_id .
  next

    show
      "select_max example.uprod_literal.order.multiset_extension {#?L#} = {#} \<Longrightarrow>
        example.is_maximal (example.literal.subst ?L pterm.id)
          (example.clause.subst {#?L#} pterm.id)"
      using maximal
      by simp
  next
    assume selected: "select_max example.uprod_literal.order.multiset_extension {#?L#} \<noteq> {#}"

    obtain l M where
      split: "select_max example.uprod_literal.order.multiset_extension {#?L#} = add_mset l M"
      using multi_nonempty_split[OF selected]
      by blast

    have "select_max example.uprod_literal.order.multiset_extension {#?L#} = {#?L#}"
      using select_max.select_subset[of example.uprod_literal.order.multiset_extension "{#?L#}"]
      unfolding split
      by simp

    then show
      "example.is_maximal (example.literal.subst ?L pterm.id)
        (example.clause.subst (select_max example.uprod_literal.order.multiset_extension {#?L#})
          pterm.id)"
      using maximal
      by simp
  next

    show "example.clause.is_welltyped \<V> {#?L#}"
      by (fastforce simp: example.welltyped_PFun_iff example.welltyped_type_iff)
  next

    show "{#?L#} = add_mset ?L {#}"
      by simp
  next

    show "?L = nil\<langle>Int\<rangle> !\<approx> nil\<langle>Int\<rangle>"
      by simp
  next

    show "{#} = example.clause.subst {#} pterm.id"
      by simp
  next

    show "\<V> = example.pterm.type_subst_env \<V> pterm.id"
      by simp
  qed
qed

lemma refuted_set_chain:
  "chain example.saturation_step
    (llist_of
      [{(\<V>, {#Pos (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#}),
        (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#})},
       {(\<V>, {#Pos (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#}),
        (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> nil\<langle>Int\<rangle>)#})},
       {(\<V>, {#}), (\<V>, {#Pos (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#}),
        (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> nil\<langle>Int\<rangle>)#})}])"
  (is "chain _ (llist_of [{?E, ?C}, {?E, ?C'}, {?B, ?E, ?C'}])")
proof -

  have "example.simplification {?E} ?C {?C'}"
    using refuted_set_demodulation
    unfolding example.simplification_def
    by auto

  then have "example.saturation_step (insert ?C {?E}) ({?E} \<union> {?C'})"
    by (rule example.saturation_step.simplify) simp

  then have demodulation_step: "example.saturation_step {?E, ?C} {?E, ?C'}"
    by (simp add: insert_commute)

  have "Infer [?C'] ?B \<in> example.inferences"
    using refuted_set_eq_resolution
    unfolding example.inferences_def
    by fast

  then have "example.saturation_step {?E, ?C'} (insert (concl_of (Infer [?C'] ?B)) {?E, ?C'})"
    by (rule example.saturation_step.infer) simp

  then have eq_resolution_step: "example.saturation_step {?E, ?C'} {?B, ?E, ?C'}"
    by simp

  have last: "chain example.saturation_step (LCons {?B, ?E, ?C'} LNil)"
    by (rule chain_singleton)

  have middle: "chain example.saturation_step (LCons {?E, ?C'} (LCons {?B, ?E, ?C'} LNil))"
    using chain_cons[OF last, of "{?E, ?C'}"] eq_resolution_step
    by fastforce

  show ?thesis
    using chain_cons[OF middle, of "{?E, ?C}"] demodulation_step
    by simp
qed

text \<open>A typed evaluation of the types and terms of the signature, for every carrier type
  (\<^locale>\<open>pterm_superposition_calculus_evaluation\<close>).\<close>

locale example_structure =
  pterm_superposition_calculus_evaluation where
    base_welltyped = example.pterm.welltyped and welltyped = example.pterm.view_welltyped and
    less\<^sub>t = "example.pterm.view_less :: (example_tycon, nat, example_symbol, nat) pterm \<Rightarrow> _" and
    select_by = select_max and tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
begin

text \<open>No typed evaluation models \<open>nil\<langle>Int\<rangle> \<approx> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>)\<close> and
  \<open>nil\<langle>Int\<rangle> \<not>\<approx> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>)\<close>: the run of saturation steps above reaches the
  empty clause, and a run from a set with a model never does (\<open>saturation_sound\<close>).\<close>

lemma not_models_refuted_set:
  "\<not> models
    {(\<V>, {#Pos (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#}),
     (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#})}"
proof
  assume models: "models
    {(\<V>, {#Pos (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#}),
     (\<V>, {#Neg (Upair nil\<langle>Int\<rangle> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))#})}"
    (is "models {?E, ?C}")

  let ?C' = "(\<V>, {#Neg (Upair nil\<langle>Int\<rangle> nil\<langle>Int\<rangle>)#})"
  let ?Ns = "llist_of [{?E, ?C}, {?E, ?C'}, {(\<V>, {#}), ?E, ?C'}]"

  have models_first: "models (lhd ?Ns)"
    using models
    by simp

  have length: "enat 2 < llength ?Ns"
    unfolding llength_llist_of
    by simp

  have last: "lnth ?Ns 2 = {(\<V>, {#}), ?E, ?C'}"
    by (simp add: numeral_2_eq_2)

  show False
    using saturation_sound[OF models_first refuted_set_chain[of \<V>] length]
    unfolding last
    by blast
qed


subsection \<open>The empty clause\<close>

text \<open>No typed evaluation satisfies the empty clause, for every environment.\<close>

lemma not_models_empty_clause: "\<not> models {(\<V>, {#})}"
  using not_satisfies_empty
  unfolding models_def
  by simp

end


subsection \<open>A model from ground terms\<close>

text \<open>The calculus does not refute \<open>cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) \<approx> nil\<langle>Int\<rangle>\<close>, since the structure of
  the example models it, and every ground type of the example has a ground term. So the algebra of
  the classes of its model congruence models the clause too, as in
  \<open>Monomorphic_Superposition_Models_Example\<close> (\<^locale>\<open>pterm_superposition_calculus_unrefuted_algebra\<close>).\<close>

interpretation example_unrefuted: pterm_superposition_calculus_unrefuted_algebra where
  type_arity = example_arity and decl = example_decl and less\<^sub>t = example.pterm.view_less and
  select_by = select_max and tiebreakers = "\<lambda>_. example.clause.strictly_generalizes" and
  N = "{(Map.empty, {#Pos (Upair cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) nil\<langle>Int\<rangle>)#})}"
  by unfold_locales (rule example.refutation_sound[OF example_models_cons_nil])

thm example_unrefuted.models_unrefuted example_unrefuted.algebra_models_unrefuted

text \<open>As in \<open>Monomorphic_Superposition_Models_Example\<close>, the value of a ground term is its class,
  e.g.\ of \<open>nil\<langle>Int\<rangle>\<close>.\<close>

lemma example_class_algebra_nil:
  "example_unrefuted.pterm.class_algebra.eval (Inr nil\<langle>Int\<rangle>) \<alpha> =
    example_unrefuted.class_of (Inr nil\<langle>Int\<rangle>)"
  using
    example_unrefuted.pterm.class_algebra_eval_singletons[of "Inr nil\<langle>Int\<rangle>" \<alpha> pterm.id]
    pterm.is_ground_Node[of "Inl (Node Int_tycon [])"]
    pterm.is_ground_Node[of "Inr (Term_Node List_nil [Int] [])"]
  by auto


section \<open>The witness extension\<close>

text \<open>The signature of the example extends by a type constant and the witness \<open>w : \<forall>\<alpha>. \<alpha>\<close>
  (\<^locale>\<open>pterm_tf1_witness_type_system\<close>). The extended signature is registered under the
  qualifier \<open>example.witness\<close>, with its terms, its typing and its clauses; with infinitely many
  variables its terms are renamed apart.\<close>

interpretation example: pterm_tf1_witness_type_system example_arity example_decl
  by unfold_locales

interpretation example.witness: pterm_tf1_infinite_type_system
  "witness_arity example_arity" "witness_decl example_decl"
  by unfold_locales

text \<open>The precedence of the extended signature keeps the keys of the shapes of the example and
  gives the type constant and the witness the two ranks above them.\<close>

fun witness_shape_key ::
  "example_tycon option \<times> nat + example_symbol option \<times> nat \<times> nat \<Rightarrow> nat \<times> nat \<times> nat" where
  "witness_shape_key (Inl (Some g, m)) = shape_key (Inl (g, m))"
| "witness_shape_key (Inl (None, m)) = (5, m, 0)"
| "witness_shape_key (Inr (Some f, m, n)) = shape_key (Inr (f, m, n))"
| "witness_shape_key (Inr (None, m, n)) = (6, m, n)"

lemma shape_key_neq_witness_key: "shape_key s \<noteq> (5, m, n)" "shape_key s \<noteq> (6, m, n)"
  by (cases s rule: shape_key.cases; simp)+

interpretation witness_prec: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = arity_order.lexicographic_extension and
  to_pair = witness_shape_key
proof unfold_locales

  show "inj witness_shape_key"
  proof (rule injI)
    fix s s' :: "example_tycon option \<times> nat + example_symbol option \<times> nat \<times> nat"
    assume "witness_shape_key s = witness_shape_key s'"

    then show "s = s'"
      by (cases s rule: witness_shape_key.cases; cases s' rule: witness_shape_key.cases)
        (simp_all add: inj_eq[OF example_prec.inj] shape_key_neq_witness_key
          shape_key_neq_witness_key[symmetric])
  qed
qed

text \<open>The order and the clauses of the extended signature are set up as those of the example.\<close>

interpretation example.witness: pterm_ground_total_kbo where
  less_prec = witness_prec.lexicographic_extension and shape_weight = "const 1" and
  var_weight = 1
  by unfold_locales simp_all

interpretation example.witness: pterm_superposition_clause where
  base_welltyped = example.witness.pterm.welltyped and
  welltyped = example.witness.pterm.view_welltyped
  by unfold_locales

text \<open>The calculus over the extended signature, together with the structure of the example, as in
  \<open>Monomorphic_Superposition_Models_Example\<close> (\<^locale>\<open>pterm_witness_superposition_calculus_algebra\<close>).\<close>

interpretation example: pterm_witness_superposition_calculus_algebra where
  type_arity = example_arity and decl = example_decl and operation = example_operation and
  elements = example_elements and const_elements = example_const_elements and
  less\<^sub>t = example.witness.pterm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.witness.clause.strictly_generalizes"
proof (unfold_locales, rule example.pterm.nonempty_types_if_elements_nonempty)
  fix \<kappa>

  show "example_const_elements \<kappa> \<noteq> {}"
    by (simp add: example_const_elements_def)
next
  fix v

  show "example_elements v \<noteq> {}"
    by (simp add: example_elements_def)
qed

text \<open>Soundness over the extended signature, as in \<open>Monomorphic_Superposition_Models_Example\<close>.\<close>

thm example.not_refuted_if_models

text \<open>The structure models \<open>cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) \<approx> nil\<langle>Int\<rangle>\<close>, although no ground term of the
  example has the value \<open>1\<close>. So the embedding of this clause does not entail the empty clause on
  the ground instances of the extended signature.\<close>

lemma example_cons_nil_not_refuted:
  "\<not> example.witness.entails_\<G>
    (example.embed.typed_clause_embed ` {(\<V>, {#Pos (Upair cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) nil\<langle>Int\<rangle>)#})})
    {(\<V>', {#})}"
  using example.not_refuted_if_models[OF example_models_cons_nil]
  by fast


section \<open>Models from congruences\<close>

text \<open>Conversely, as in \<open>Monomorphic_Superposition_Models_Example\<close>, the reduct for the model
  congruence of the embedding of \<open>cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) \<approx> nil\<langle>Int\<rangle>\<close> models the clause
  (\<^locale>\<open>pterm_witness_superposition_calculus_unrefuted\<close>).\<close>

interpretation example_witness: pterm_witness_superposition_calculus_unrefuted where
  type_arity = example_arity and decl = example_decl and
  less\<^sub>t = example.witness.pterm.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.witness.clause.strictly_generalizes" and
  N =
    "example.embed.typed_clause_embed `
      {(Map.empty, {#Pos (Upair cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) nil\<langle>Int\<rangle>)#})}"
  by unfold_locales (rule example.not_refuted_if_models[OF example_models_cons_nil])

thm example_witness.reduct_models example_witness.reduct.pterm.nonempty_types

lemma example_cons_nil_reduct_models:
  "example_witness.reduct.models
    {(Map.empty, {#Pos (Upair cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) nil\<langle>Int\<rangle>)#})}"
  using example_witness.reduct_models_unrefuted
  by blast

text \<open>The reduct closes the loop, as in \<open>Monomorphic_Superposition_Models_Example\<close>.\<close>

lemma example_cons_nil_not_refuted_by_reduct:
  "\<not> example.witness.entails_\<G>
    (example.embed.typed_clause_embed `
      {(Map.empty, {#Pos (Upair cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) nil\<langle>Int\<rangle>)#})})
    {(\<V>', {#})}"
  using example_witness.reduct.not_refuted_if_models[OF example_cons_nil_reduct_models]
  by fast

end
