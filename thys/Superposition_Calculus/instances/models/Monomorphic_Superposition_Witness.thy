theory Monomorphic_Superposition_Witness
  imports
    Monomorphic_Superposition_Models
    Superposition_Calculus_Models.Superposition_Extension
    Sorted_Free_Term_Instances_Models.Monomorphic_Witness_Algebra
begin


section \<open>Models of monomorphic clauses by superposition over a signature with witnesses\<close>

text \<open>The signature is extended by a witness, a new constant, for every type, and the calculus runs
  on the extended signature. The embedding of the clauses is a homomorphism of typed clauses
  (\<^locale>\<open>equational_typed_clause_homomorphism\<close>), so this is a calculus over an extension of the
  signature (\<^locale>\<open>superposition_calculus_extension\<close>).

  The first-order terms and the term level of the calculus both use the qualifier \<open>term\<close>, so the
  typing of a signature is imported under the qualifier \<open>typing\<close>.\<close>

locale_ext term_witness_superposition_calculus =
  typing: term_monomorphic_witness_type_system where \<F> = \<F> +
  witness: term_superposition_calculus where less\<^sub>t = less\<^sub>t
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f + 'ty, 'v :: infinite) term \<Rightarrow> ('f + 'ty, 'v) term \<Rightarrow> bool"
  via typing.witness.term.typed.view: based_typed_substitution
begin

sublocale_ext equational_typed_clause
  via typing.term.typed.view: based_typed_substitution
  by unfold_locales

sublocale_ext embed: equational_typed_clause_homomorphism
  via
    equational_typed_clause,
    witness: equational_typed_clause \<mapsto> target: equational_typed_clause,
    typing.embed.view: based_typed_substitution_homomorphism \<mapsto>
      "term": based_typed_substitution_homomorphism
  by unfold_locales

sublocale_ext embed: superposition_calculus_extension
  via
    embed: equational_typed_clause_homomorphism \<mapsto> equational_typed_clause_homomorphism,
    witness: superposition_calculus \<mapsto> target: superposition_calculus
  by unfold_locales

end

text \<open>Operations of the signature with non-empty types extend to the signature with witnesses, and
  they model a set of clauses exactly if the extended operations model its embedding
  (\<^locale>\<open>clause_evaluation_expansion\<close>). The extended operations are a structure of the calculus over the
  signature with witnesses. So this calculus does not refute the embedding of a set of clauses that
  the operations model (\<^locale>\<open>superposition_calculus_extension_structure\<close>).\<close>

locale_ext term_witness_superposition_calculus_algebra =
  term_witness_superposition_calculus where \<F> = \<F> and less\<^sub>t = less\<^sub>t +
  typing: term_monomorphic_nonempty_witness_algebra
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f + 'ty, 'v :: infinite) term \<Rightarrow> ('f + 'ty, 'v) term \<Rightarrow> bool"
  via typing: term_monomorphic_witness_type_system
begin

sublocale_ext clause_evaluation
  via equational_typed_clause, typing.term: typed_evaluation
  by unfold_locales

sublocale_ext witness: term_superposition_calculus_algebra
  via typing.witness: term_monomorphic_algebra \<mapsto> typing: term_monomorphic_algebra
  by unfold_locales

sublocale_ext embed: clause_evaluation_expansion
  via
    embed: equational_typed_clause_homomorphism,
    witness: clause_evaluation \<mapsto> target: clause_evaluation,
    typing.embed.typed: typed_evaluation_expansion
  by unfold_locales

theorem models_iff_witness_models: "models N \<longleftrightarrow> witness.models (embed.typed_clause_embed ` N)"
  using embed.models_iff_target_models term_exists_nonground
  by meson

sublocale_ext embed: superposition_calculus_extension_structure
  via
    embed: superposition_calculus_extension,
    embed: clause_evaluation_expansion,
    typing.witness.term.all_vars.view: kernel_congruence \<mapsto> target: kernel_congruence
  by unfold_locales

theorem not_refuted_if_models:
  assumes N: "models N" and B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> witness.entails_\<G> (embed.typed_clause_embed ` N) {B}"
  using embed.not_refuted_if_models[OF _ N B] term_exists_nonground
  by blast

end

text \<open>Conversely, a congruence on the ground terms of the signature with witnesses gives the
  structure of its classes. Restricted to the signature, this structure has non-empty types
  (\<^locale>\<open>superposition_calculus_extension_congruence\<close>), and it models a set of clauses if the congruence
  entails the ground instances of its embedding. The calculus gives such a congruence for every set
  whose embedding it does not refute (\<^locale>\<open>interpretation_class_calculus\<close>).\<close>

locale_ext term_witness_superposition_calculus_congruence =
  term_witness_superposition_calculus where \<F> = \<F> and less\<^sub>t = less\<^sub>t +
  witness: superposition_calculus_congruence
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f + 'ty, 'v :: infinite) term \<Rightarrow> ('f + 'ty, 'v) term \<Rightarrow> bool"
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
  using embed.restrict_class_models[of N] assms term_exists_nonground
  by blast

theorem restrict_class_nonempty_types: embed.restrict.nonempty_types
  using embed.restrict_class_nonempty_types term_exists_nonground
  by blast

text \<open>Every type has a ground term in the signature with witnesses, so the classes of the
  congruence are an algebra of it (\<^locale>\<open>term_superposition_calculus_class_algebra\<close>).\<close>

sublocale_ext witness: term_superposition_calculus_class_algebra
  via
    typing.witness: term_monomorphic_inhabited_type_system \<mapsto>
      typing: term_monomorphic_inhabited_type_system,
    witness: superposition_calculus_congruence
  by unfold_locales

text \<open>The reduct of the class algebra to the signature takes the operation of the embedding of a
  shape. The class algebra expands the reduct
  (\<^locale>\<open>sorted_free_term_algebra_homomorphism\<close>), so the reduct respects the signature and
  has non-empty types: it is a typed evaluation of the calculus over the signature with witnesses
  (\<^locale>\<open>term_witness_superposition_calculus_algebra\<close>).\<close>

definition reduct_operation where
  "reduct_operation sh = witness.typing.term.class_operation (apfst Inl sh)"

sublocale_ext reduct: sorted_free_term_algebra_homomorphism where operation = reduct_operation
  via
    typing.embed: sorted_free_term_signature_homomorphism \<mapsto>
      sorted_free_term_signature_homomorphism,
    witness.typing.term.class_algebra: sorted_free_term_algebra \<mapsto> target: sorted_free_term_algebra
  by unfold_locales (simp add: reduct_operation_def)

sublocale_ext reduct: term_witness_superposition_calculus_algebra
  via
    term_witness_superposition_calculus,
    reduct: sorted_free_term_algebra \<mapsto> typing.term: sorted_free_term_algebra
proof unfold_locales

  show reduct.nonempty_types
    using
      reduct.typed.nonempty_types_if_target_nonempty_types[
        OF term_exists_nonground witness.typing.term.class_algebra_nonempty_types] .
qed

text \<open>The class algebra expands the reduct on the typed clauses too
  (\<^locale>\<open>clause_evaluation_expansion\<close>): the reduct models a set of typed clauses exactly if
  the class algebra models its embedding. So the reduct models every set of typed clauses whose
  embedding has its ground instances entailed by the congruence.\<close>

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
  unfolding reduct.class_algebra.models_iff_target_models[OF term_exists_nonground] .

end

text \<open>A set of typed clauses of the signature with witnesses that the calculus does not refute has
  its model congruence (\<^locale>\<open>superposition_calculus_unrefuted\<close>). The reduct of the algebra of
  its classes models every set of typed clauses of the signature whose embedding is in the set.\<close>

locale_ext term_witness_superposition_calculus_unrefuted =
  term_witness_superposition_calculus where \<F> = \<F> and less\<^sub>t = less\<^sub>t +
  witness: superposition_calculus_unrefuted
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f + 'ty, 'v :: infinite) term \<Rightarrow> ('f + 'ty, 'v) term \<Rightarrow> bool"
  via witness: superposition_calculus_models
begin

sublocale_ext term_witness_superposition_calculus_congruence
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

end
