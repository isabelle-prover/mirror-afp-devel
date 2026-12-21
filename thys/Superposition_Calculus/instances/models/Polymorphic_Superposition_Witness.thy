theory Polymorphic_Superposition_Witness
  imports
    Polymorphic_Superposition_Models
    Superposition_Calculus_Models.Superposition_Extension
    Sorted_Free_Term_Instances_Models.Polymorphic_Witness_Algebra
begin


section \<open>Models of polymorphic clauses by superposition over a signature with witnesses\<close>

text \<open>The clauses of the signature and those of the signature with witnesses are typed equational
  clauses, and the embedding is a homomorphism of typed clauses
  (\<^locale>\<open>equational_typed_clause_homomorphism\<close>).\<close>

context pterm_tf1_witness_type_system
begin

sublocale_ext equational_typed_clause
  via pterm.typed.view: based_typed_substitution
  by unfold_locales

sublocale_ext witness: equational_typed_clause
  via witness.pterm.typed.view: based_typed_substitution
  by unfold_locales

sublocale_ext embed: equational_typed_clause_homomorphism
  via
    equational_typed_clause,
    witness: equational_typed_clause \<mapsto> target: equational_typed_clause,
    embed.view: based_typed_substitution_homomorphism \<mapsto>
      "term": based_typed_substitution_homomorphism
  by unfold_locales

end

text \<open>Operations of the signature with non-empty types extend to the signature with witnesses: the
  witness gets a value of every type. The operations model a set of clauses exactly if the extended
  operations model its embedding (\<^locale>\<open>clause_evaluation_expansion\<close>). In the other direction, a
  structure of the signature with witnesses that has non-empty types restricts to the signature: the
  restriction has non-empty types and models a set of clauses exactly if the structure models its
  embedding (\<^locale>\<open>clause_evaluation_restriction\<close>).\<close>

context pterm_tf1_nonempty_witness_algebra
begin

sublocale_ext clause_evaluation
  via equational_typed_clause, pterm: typed_evaluation
  by unfold_locales

sublocale_ext witness: clause_evaluation
  via witness: equational_typed_clause, embed.target: typed_evaluation
  by unfold_locales

sublocale_ext embed: clause_evaluation_expansion
  via
    embed: equational_typed_clause_homomorphism,
    witness: clause_evaluation \<mapsto> target: clause_evaluation,
    embed.typed: typed_evaluation_expansion
  by unfold_locales

theorem models_iff_witness_models: "models N \<longleftrightarrow> witness.models (embed.typed_clause_embed ` N)"
  using embed.models_iff_target_models pterm_exists_nonground
  by blast

end

text \<open>The calculus over the signature extended by a witness for every type, with the typing of the
  extended signature, is a calculus over an extension of the signature
  (\<^locale>\<open>superposition_calculus_extension\<close>).\<close>

locale_ext pterm_witness_superposition_calculus =
  pterm_tf1_witness_type_system where type_arity = type_arity and decl = decl +
  witness: pterm_superposition_calculus where less\<^sub>t = less\<^sub>t
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t ::
      "('tyf option, 'tyv, 'f option, 'v :: infinite) pterm \<Rightarrow>
        ('tyf option, 'tyv, 'f option, 'v) pterm \<Rightarrow> bool"
  via witness: equational_typed_clause
begin

sublocale_ext embed: superposition_calculus_extension
  via
    embed: equational_typed_clause_homomorphism \<mapsto> equational_typed_clause_homomorphism,
    witness: superposition_calculus \<mapsto> target: superposition_calculus
  by unfold_locales

end

text \<open>The calculus over the signature with witnesses refutes the embedding of no set of typed
  clauses that operations with non-empty types model, for every carrier type: the expansion of the
  operations is a structure of the calculus (\<^locale>\<open>superposition_calculus_extension_structure\<close>).\<close>

locale_ext pterm_witness_superposition_calculus_algebra =
  pterm_witness_superposition_calculus where
    type_arity = type_arity and decl = decl and less\<^sub>t = less\<^sub>t +
  pterm_tf1_nonempty_witness_algebra
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t ::
      "('tyf option, 'tyv, 'f option, 'v :: infinite) pterm \<Rightarrow>
        ('tyf option, 'tyv, 'f option, 'v) pterm \<Rightarrow> bool"
  via pterm_tf1_witness_type_system
begin

sublocale_ext witness: pterm_superposition_calculus_algebra
  via witness: pterm_tf1_algebra
  by unfold_locales

sublocale_ext embed: superposition_calculus_extension_structure
  via
    embed: superposition_calculus_extension,
    embed: clause_evaluation_expansion,
    witness.pterm.all_vars.view: kernel_congruence \<mapsto> target: kernel_congruence
  by unfold_locales

theorem not_refuted_if_models:
  assumes N: "models N" and B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> witness.entails_\<G> (embed.typed_clause_embed ` N) {B}"
  using embed.not_refuted_if_models[OF _ N B] pterm_exists_nonground
  by blast

end

text \<open>Conversely, as in \<open>Monomorphic_Superposition_Witness\<close>, a congruence on the ground terms of
  the signature with witnesses gives a typed evaluation of the signature with non-empty types
  (\<^locale>\<open>superposition_calculus_extension_congruence\<close>).\<close>

locale_ext pterm_witness_superposition_calculus_congruence =
  pterm_witness_superposition_calculus where
    type_arity = type_arity and decl = decl and less\<^sub>t = less\<^sub>t +
  witness: superposition_calculus_congruence
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t ::
      "('tyf option, 'tyv, 'f option, 'v :: infinite) pterm \<Rightarrow>
        ('tyf option, 'tyv, 'f option, 'v) pterm \<Rightarrow> bool"
  via witness: superposition_calculus_models
begin

sublocale_ext embed: superposition_calculus_extension_congruence
  via
    embed: superposition_calculus_extension,
    witness: superposition_calculus_congruence \<mapsto> target: superposition_calculus_congruence
  by unfold_locales

theorem restrict_class_models:
  assumes
    "refl I"
    "upair ` I \<TTurnstile>s \<Union> (witness.ground_instances ` embed.typed_clause_embed ` N)"
  shows "embed.restrict.models N"
  using embed.restrict_class_models[of N] assms pterm_exists_nonground
  by blast

theorem restrict_class_nonempty_types: embed.restrict.nonempty_types
  using embed.restrict_class_nonempty_types pterm_exists_nonground
  by blast

text \<open>As in \<open>Monomorphic_Superposition_Witness\<close>, the classes of the congruence are an algebra of
  the signature with witnesses (\<^locale>\<open>pterm_superposition_calculus_class_algebra\<close>),
  here since it has a ground term of every ground type.\<close>

sublocale_ext witness: pterm_superposition_calculus_class_algebra
  via witness: pterm_tf1_inhabited_type_system, witness: superposition_calculus_congruence
  by unfold_locales

text \<open>As in \<open>Monomorphic_Superposition_Witness\<close>, the reduct of the class algebra to the signature
  is a typed evaluation of the calculus over the signature with witnesses
  (\<^locale>\<open>pterm_witness_superposition_calculus_algebra\<close>).\<close>

definition reduct_operation where
  "reduct_operation sh = witness.pterm.class_operation (map_sum (apfst Some) (apfst Some) sh)"

sublocale_ext reduct: sorted_free_term_algebra_homomorphism where operation = reduct_operation
  via
    embed: sorted_free_term_signature_homomorphism \<mapsto> sorted_free_term_signature_homomorphism,
    witness.pterm.class_algebra: sorted_free_term_algebra \<mapsto> target: sorted_free_term_algebra
  by unfold_locales (simp add: reduct_operation_def)

sublocale_ext reduct: pterm_witness_superposition_calculus_algebra
  via
    pterm_witness_superposition_calculus,
    reduct: sorted_free_term_algebra \<mapsto> pterm: sorted_free_term_algebra
proof unfold_locales

  show reduct.nonempty_types
    using
      reduct.typed.nonempty_types_if_target_nonempty_types[
        OF pterm_exists_nonground witness.pterm.class_algebra_nonempty_types] .
qed

text \<open>As in \<open>Monomorphic_Superposition_Witness\<close>, the class algebra expands the reduct on the typed
  clauses too (\<^locale>\<open>clause_evaluation_expansion\<close>).\<close>

sublocale_ext reduct.class_algebra: clause_evaluation_expansion
  via
    embed: equational_typed_clause_homomorphism,
    witness.class_algebra: clause_evaluation \<mapsto> target: clause_evaluation,
    reduct.typed: typed_evaluation_expansion
  by unfold_locales

theorem reduct_models:
  assumes
    refl: "refl I" and
    entails: "upair ` I \<TTurnstile>s \<Union> (witness.ground_instances ` embed.typed_clause_embed ` N)"
  shows "reduct.models N"
  using witness.class_algebra_models[OF refl entails]
  unfolding reduct.class_algebra.models_iff_target_models[OF pterm_exists_nonground] .

end

text \<open>The reduct for the model congruence of a set that the calculus does not refute, as in
  \<open>Monomorphic_Superposition_Witness\<close>.\<close>

locale_ext pterm_witness_superposition_calculus_unrefuted =
  pterm_witness_superposition_calculus where
    type_arity = type_arity and decl = decl and less\<^sub>t = less\<^sub>t +
  witness: superposition_calculus_unrefuted
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t ::
      "('tyf option, 'tyv, 'f option, 'v :: infinite) pterm \<Rightarrow>
        ('tyf option, 'tyv, 'f option, 'v) pterm \<Rightarrow> bool"
  via witness: superposition_calculus_models
begin

sublocale_ext pterm_witness_superposition_calculus_congruence
  via witness: superposition_calculus_congruence
  by unfold_locales

theorem reduct_models_unrefuted:
  assumes "embed.typed_clause_embed ` M \<subseteq> N"
  shows "reduct.models M"
proof (rule reduct_models[OF witness.model_congruence(1)])

  show
    "upair ` witness.model_congruence \<TTurnstile>s
      \<Union> (witness.ground_instances ` embed.typed_clause_embed ` M)"
    using witness.model_congruence(5) assms
    by fast
qed

end


section \<open>Main results\<close>

text \<open>Soundness and completeness for every TF1 signature, also one with a type that has no ground
  term. The calculus runs on the signature with witnesses (\<^locale>\<open>pterm_tf1_witness_type_system\<close>),
  in which every ground type has a ground term. A set of clauses of the signature is refuted if the
  calculus refutes its embedding. A model gives every type a non-empty set of values and every
  symbol of the signature an operation.

  \<open>Soundness.\<close> If a set of clauses has a model, it is not refuted (\<open>not_refuted_if_models\<close> in
  \<^locale>\<open>pterm_witness_superposition_calculus_algebra\<close>).

  \<open>Completeness.\<close> If a set of clauses is not refuted, it has a model (\<open>reduct_models_unrefuted\<close> in
  \<^locale>\<open>pterm_witness_superposition_calculus_unrefuted\<close>).

  So a set of clauses is refuted exactly if it has no model.\<close>

end
