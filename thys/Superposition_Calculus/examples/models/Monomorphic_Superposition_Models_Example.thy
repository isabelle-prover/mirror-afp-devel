theory Monomorphic_Superposition_Models_Example
  imports
    Superposition_Calculus_Instances_Models.Monomorphic_Superposition_Witness
    Sorted_Free_Term_Models_Examples.Monomorphic_Witness_Signature_Examples
    First_Order_Clause.Selection_Function_Select_Max
    Fresh_Identifiers.Fresh_Nat
begin


section \<open>Models of superposition on monomorphic first-order terms\<close>

text \<open>The calculus of \<open>Monomorphic_Superposition_Example\<close>, interpreted again as explained there.\<close>

interpretation example: term_superposition_clause where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped
  by unfold_locales

interpretation example: term_superposition_calculus where
  base_welltyped = example.term.welltyped and
  welltyped = example.term.view_welltyped and
  less\<^sub>t = example.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales


section \<open>A structure with a value that no ground term has\<close>

text \<open>Both types have the values \<open>0\<close> and \<open>1\<close>. Every symbol has the value \<open>0\<close>, so no ground term
  has the value \<open>1\<close>. The carriers of the types are \<open>example_const_elements\<close>; a monomorphic
  signature has no type that is a term, whose carrier \<open>example_elements\<close> would give.\<close>

definition example_operation :: "example_symbol \<times> nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "example_operation sh vs = 0"

definition example_elements :: "nat \<Rightarrow> nat set" where
  "example_elements v = {0, 1}"

definition example_const_elements :: "example_type \<Rightarrow> nat set" where
  "example_const_elements c = {0, 1}"

interpretation_ext example.term: sorted_free_term_operations where
  operation = example_operation and elements = example_elements and
  const_elements = example_const_elements
  via sorted_free_term_type_system
  by unfold_locales

lemma example_operation_type_elements:
  "example_operation sh vs \<in> example.term.type_elements B \<alpha>"
  by (cases B)
    (auto simp: example_operation_def example_const_elements_def example_elements_def
      example.term.type_elements_def)

interpretation example: term_monomorphic_algebra where
  \<F> = example_sig and operation = example_operation and elements = example_elements and
  const_elements = example_const_elements
  by unfold_locales (rule example_operation_type_elements)


section \<open>Checks of the notion of model\<close>

text \<open>The operations give a structure of the calculus
  (\<^locale>\<open>term_superposition_calculus_algebra\<close>): they are a typed evaluation
  (\<^locale>\<open>term_monomorphic_algebra\<close>), and the kernel of an evaluation by operations is a
  congruence.\<close>

interpretation example: term_superposition_calculus_algebra where
  \<F> = example_sig and operation = example_operation and elements = example_elements and
  const_elements = example_const_elements and less\<^sub>t = example.term.view_less and
  select_by = select_max and tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

lemma example_eval_Fun [simp]: "example.term.eval (Fun f ts) \<alpha> = 0"
  using example.term.eval_Node[of "Node f ts" \<alpha>]
  by (simp add: example_operation_def)

lemma example_eval_Var [simp]: "example.term.eval (Var x) \<alpha> = \<alpha> x"
  using example.term.eval_return[OF has_vars_term_out, of x \<alpha>]
  by simp

text \<open>The structure models \<open>zero \<oplus> zero \<approx> zero\<close>: both sides have the value \<open>0\<close>.\<close>

lemma example_models_add_zero:
  "example.models {(\<V>, {#Pos (Upair (zero \<oplus> zero) zero)#})}"
  unfolding example.models_def
  using example.satisfies_Pair[of \<V> "{#Pos (Upair (zero \<oplus> zero) zero)#}"]
  by auto

text \<open>The structure does not satisfy \<open>x \<oplus> x \<approx> x\<close> with \<open>x : Nat\<close>: the value \<open>1\<close> is a value of
  \<open>Nat\<close>, and \<open>x \<oplus> x\<close> has the value \<open>0\<close> under it. The valuation that gives every variable the
  value \<open>1\<close> is typed for every environment.\<close>

lemma example_valuation: "example.term.typed_valuation_on X \<V> (\<lambda>_. 1)"
  unfolding example.term.typed_valuation_on_def
  by (simp add: example.term.has_type_def example.term.is_valid_value_def
    example.term.type_elements_def example_elements_def example_const_elements_def
    split: sum.splits)

lemma example_not_models_add_x:
  "\<not> example.models {([x \<mapsto> Inl Nat], {#Pos (Upair (Var x \<oplus> Var x) (Var x))#})}"
proof -

  have x: "example.term.welltyped [x \<mapsto> Inl Nat] (Var x) (Inl Nat)"
    by (simp add: example.welltyped_Var_iff)

  have add_x: "example.term.welltyped [x \<mapsto> Inl Nat] (Var x \<oplus> Var x) (Inl Nat)"
    by (auto simp: example.welltyped_Var_iff example.welltyped_Fun_iff list_all2_Cons1)

  have welltyped:
    "example.clause.is_welltyped [x \<mapsto> Inl Nat] {#Pos (Upair (Var x \<oplus> Var x) (Var x))#}"
    unfolding example.clause.is_welltyped_add example.literal.is_welltyped_literal
      example.atom.is_welltyped_Upair
    using x add_x example.clause.is_welltyped_empty
    by auto

  note env = example.clause.is_welltyped_imp_welltyped_env_on[OF welltyped]

  have false: "\<not> example.true_under (\<lambda>_. 1) {#Pos (Upair (Var x \<oplus> Var x) (Var x))#}"
    by simp

  show ?thesis
    unfolding example.models_def
    using
      example.satisfies_Pair[of "[x \<mapsto> Inl Nat]" "{#Pos (Upair (Var x \<oplus> Var x) (Var x))#}"]
      false welltyped env example_valuation
    by fast
qed


subsection \<open>A model from ground terms\<close>

text \<open>The calculus does not refute \<open>zero \<oplus> zero \<approx> zero\<close>, since the structure of the example
  models it. So the clause has a second model, built from ground terms
  (\<^locale>\<open>term_superposition_calculus_unrefuted\<close>): the classes of its model congruence. Both
  types of the example have ground terms, so the algebra of these classes models the clause too
  (\<^locale>\<open>term_superposition_calculus_unrefuted_algebra\<close>).\<close>

interpretation example_unrefuted: term_superposition_calculus_unrefuted_algebra where
  \<F> = example_sig and less\<^sub>t = example.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes" and
  N = "{(Map.empty, {#Pos (Upair (zero \<oplus> zero) zero)#})}"
  by unfold_locales (rule example.refutation_sound[OF example_models_add_zero])

thm example_unrefuted.models_unrefuted example_unrefuted.algebra_models_unrefuted

text \<open>The operations of the algebra take classes to the class of a node with members of the classes
  as arguments. So the value of a ground term is its class, e.g.\ of \<open>zero\<close>.\<close>

lemma example_class_algebra_zero:
  "example_unrefuted.typing.term.class_algebra.eval zero \<alpha> = example_unrefuted.class_of zero"
  using
    example_unrefuted.typing.term.class_algebra_eval_singletons[of zero \<alpha> Var]
    term.all_vars_Node[of "Term_Node.Node Zero []"]
  by force


section \<open>The witness extension\<close>

text \<open>The term example extends the signature by a witness of every type and orders the terms of
  the extended signature, under the qualifier \<open>example.witness\<close>. The clauses of the extended
  signature are set up as those of the example.\<close>

interpretation example.witness: term_superposition_clause where
  base_welltyped = example.witness.term.welltyped and
  welltyped = example.witness.term.view_welltyped
  by unfold_locales

text \<open>The calculus over the extended signature, together with the structure of the example
  (\<^locale>\<open>term_witness_superposition_calculus_algebra\<close>). The interpretation supplies the
  operations of the example and the order, selection and tiebreakers of the extended signature.
  One goal remains, that the types of the structure are non-empty: they are, since its carriers
  are.\<close>

interpretation example: term_witness_superposition_calculus_algebra where
  \<F> = example_sig and operation = example_operation and elements = example_elements and
  const_elements = example_const_elements and less\<^sub>t = example.witness.term.view_less and
  select_by = select_max and tiebreakers = "\<lambda>_. example.witness.clause.strictly_generalizes"
proof (unfold_locales, rule example.term.nonempty_types_if_elements_nonempty)
  fix c

  show "example_const_elements c \<noteq> {}"
    by (simp add: example_const_elements_def)
next
  fix v

  show "example_elements v \<noteq> {}"
    by (simp add: example_elements_def)
qed

text \<open>The calculus over the extended signature refutes the embedding of no set of typed clauses
  that the structure models.\<close>

thm example.not_refuted_if_models

text \<open>The structure models \<open>zero \<oplus> zero \<approx> zero\<close>. So the embedding of this clause does not entail
  the empty clause on the ground instances of the extended signature.\<close>

lemma example_add_zero_not_refuted:
  "\<not> example.witness.entails_\<G>
    (example.embed.typed_clause_embed ` {(\<V>, {#Pos (Upair (zero \<oplus> zero) zero)#})})
    {(\<V>', {#})}"
  using example.not_refuted_if_models[OF example_models_add_zero]
  by fast


section \<open>Models from congruences\<close>

text \<open>Conversely, a congruence on the ground terms of the extended signature gives operations of
  the example signature with non-empty types: the reduct of the algebra of its classes
  (\<^locale>\<open>term_witness_superposition_calculus_congruence\<close>). The calculus over the extended
  signature does not refute the embedding of \<open>zero \<oplus> zero \<approx> zero\<close>, so the reduct for its model
  congruence models the clause (\<^locale>\<open>term_witness_superposition_calculus_unrefuted\<close>).\<close>

interpretation example_witness: term_witness_superposition_calculus_unrefuted where
  \<F> = example_sig and less\<^sub>t = example.witness.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.witness.clause.strictly_generalizes" and
  N = "example.embed.typed_clause_embed ` {(Map.empty, {#Pos (Upair (zero \<oplus> zero) zero)#})}"
  by unfold_locales (rule example.not_refuted_if_models[OF example_models_add_zero])

thm example_witness.reduct_models example_witness.reduct.typing.term.nonempty_types

lemma example_add_zero_reduct_models:
  "example_witness.reduct.models {(Map.empty, {#Pos (Upair (zero \<oplus> zero) zero)#})}"
  using example_witness.reduct_models_unrefuted
  by blast

text \<open>The reduct closes the loop: given to \<open>not_refuted_if_models\<close>, it shows that the embedding of
  the clause is not refuted.\<close>

lemma example_add_zero_not_refuted_by_reduct:
  "\<not> example.witness.entails_\<G>
    (example.embed.typed_clause_embed ` {(Map.empty, {#Pos (Upair (zero \<oplus> zero) zero)#})})
    {(\<V>', {#})}"
  using example_witness.reduct.not_refuted_if_models[OF example_add_zero_reduct_models]
  by fast

end
