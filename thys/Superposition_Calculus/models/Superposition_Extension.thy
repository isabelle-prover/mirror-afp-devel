theory Superposition_Extension
  imports
    Superposition_Models
    First_Order_Clause_Models.Typed_Clause_Homomorphism
begin


section \<open>Superposition over an extension of the signature\<close>

text \<open>The typed clauses of one signature are mapped to those of another one, along a homomorphism
  of typed clauses (\<^locale>\<open>equational_typed_clause_homomorphism\<close>), and the target has the
  superposition calculus.
  The source has typed clauses only: its signature need not be inhabited.\<close>

locale_ext superposition_calculus_extension =
  equational_typed_clause_homomorphism +
  target: superposition_calculus
  via target: equational_typed_clause

text \<open>A typed evaluation of the target that is a structure of the target calculus: its kernel is
  a congruence (\<^locale>\<open>kernel_congruence\<close>). It expands a typed evaluation of the source
  (\<^locale>\<open>clause_evaluation_expansion\<close>). With variables, the target calculus refutes the
  image of no set of typed clauses that the source evaluation models.\<close>

locale_ext superposition_calculus_extension_structure =
  superposition_calculus_extension +
  clause_evaluation_expansion +
  target: kernel_congruence
  via target.term: based_substitution_all_vars_view, equational_typed_clause_homomorphism
begin

sublocale_ext target: clause_calculus_structure_congruence
  via target: clause_calculus_structures, target: clause_evaluation
  by unfold_locales

theorem not_refuted_if_models:
  assumes
    exists_nonground: term.base.exists_nonground and
    N: "source.models N" and
    B: "B \<in> \<bottom>\<^sub>F"
  shows "\<not> target.entails_\<G> (typed_clause_embed ` N) {B}"
  using target.refutation_sound[OF _ B] N
  unfolding models_iff_target_models[OF exists_nonground] .

end

text \<open>A congruence on the ground terms of the target gives the structure of its classes
  (\<^locale>\<open>superposition_calculus_congruence\<close>). Restricted to the source, this structure is a typed
  evaluation of the source. With variables, it has non-empty types, and it models a set of clauses
  if the congruence entails the ground instances of its image. The target calculus gives such a
  congruence for every set whose image it does not refute (\<^locale>\<open>interpretation_class_calculus\<close>).\<close>

locale_ext superposition_calculus_extension_congruence =
  superposition_calculus_extension +
  target: superposition_calculus_congruence
  via target: superposition_calculus
begin

sublocale_ext clause_evaluation_restriction
  via target.class: clause_evaluation \<mapsto> target: clause_evaluation
  by unfold_locales

theorem restrict_class_models:
  assumes
    exists_nonground: term.base.exists_nonground and
    refl: "refl I" and
    entails: "upair ` I \<TTurnstile>s \<Union> (target.ground_instances ` typed_clause_embed ` N)"
  shows "restrict.models N"
  using target.class_structure_models[OF refl entails]
  unfolding models_restrict_iff[OF exists_nonground] .

theorem restrict_class_nonempty_types:
  assumes exists_nonground: term.base.exists_nonground
  shows restrict.nonempty_types
  using
    exists_nonground nonempty_types_restrict target.class_nonempty_types
    term.base.target_exists_nonground target.term.base_exists_nonground_iff_exists_nonground
  by blast

end

end
