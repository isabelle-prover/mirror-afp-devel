theory Monomorphic_Superposition_Models
  imports
    Superposition_Calculus_Instances.Monomorphic_Superposition
    Superposition_Calculus_Models.Single_Sorted_Superposition_Models
    Sorted_Free_Term_Instances_Models.Monomorphic_Nonground_Term_Algebra
    Sorted_Free_Term_Models.Sorted_Free_Term_Class_Algebra
begin


section \<open>Models of superposition on monomorphic first-order terms\<close>

text \<open>The calculi on monomorphic first-order terms, typed and untyped, are single-sorted, so they
  have the models of \<^locale>\<open>superposition_calculus_models\<close>
  (\<^theory>\<open>Superposition_Calculus_Models.Single_Sorted_Superposition_Models\<close>).\<close>

text \<open>A congruence on the ground terms gives the structure of its classes
  (\<^locale>\<open>superposition_calculus_congruence\<close>), a model of the sets of typed clauses whose
  ground instances the congruence entails.\<close>

locale_ext term_superposition_calculus_congruence =
  term_superposition_calculus +
  superposition_calculus_congruence
  via superposition_calculus_models

text \<open>A typed evaluation of the terms gives the satisfaction of the typed clauses
  (\<^locale>\<open>superposition_calculus_evaluation\<close>). The terms have variables, so the evaluation is a
  structure of the calculus (\<^locale>\<open>superposition_calculus_structure\<close>): the calculus refutes no
  set of typed clauses that the evaluation models.\<close>

locale_ext term_superposition_calculus_evaluation =
  term_superposition_calculus +
  superposition_calculus_evaluation
  via superposition_calculus
begin

sublocale_ext superposition_calculus_structure
  via superposition_calculus_evaluation
  by unfold_locales

end

text \<open>Operations for the shapes of the terms that respect a monomorphic signature
  (\<^locale>\<open>term_monomorphic_algebra\<close>) give a typed evaluation of the calculus with the typing of
  the signature, so the calculus refutes no set of typed clauses that the operations model. The
  free term stack of first-order terms and the term level of the calculus both have the qualifier
  \<open>term\<close>, so the locale imports the operations under the qualifier \<open>typing\<close>.\<close>

locale_ext term_superposition_calculus_algebra =
  typing: term_monomorphic_algebra where \<F> = \<F> +
  term_superposition_calculus_evaluation where less\<^sub>t = less\<^sub>t
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f, 'v :: infinite) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool"
  via typing.term: typed_evaluation, typing.term.typed.view: based_typed_substitution

text \<open>A congruence on the ground terms of a monomorphic signature in which every type has a ground
  term (\<^locale>\<open>term_monomorphic_inhabited_type_system\<close>). Its classes are an algebra of the signature
  (\<^locale>\<open>sorted_free_term_congruence_classes\<close>): the operation of a symbol maps the classes of arguments
  to the class of the term with these arguments. So the algebra is a typed evaluation of the
  calculus (\<^locale>\<open>term_superposition_calculus_algebra\<close>).\<close>

locale_ext term_superposition_calculus_class_algebra =
  typing: term_monomorphic_inhabited_type_system where \<F> = \<F> +
  term_superposition_calculus_congruence where less\<^sub>t = less\<^sub>t
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f, 'v :: infinite) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool"
  via typing.term.typed.view: based_typed_substitution
begin

sublocale_ext typing.term: sorted_free_term_congruence_classes
  via
    typing.term: sorted_free_term_base_pi_type_system,
    term_entailment \<mapsto> all_vars.view: term_entailment
  by unfold_locales

sublocale_ext class_algebra: term_superposition_calculus_algebra
  via
    term_superposition_calculus,
    typing.term.class_algebra: sorted_free_term_algebra \<mapsto> typing.term: sorted_free_term_algebra
  by unfold_locales

text \<open>The algebra evaluates the clauses as the classes do
  (\<^locale>\<open>clause_evaluation_agreement\<close>), since it agrees with the class structure on the
  expressions (\<^locale>\<open>typed_evaluation_agreement\<close>). So the algebra models every set of typed
  clauses whose ground instances the congruence entails.\<close>

sublocale_ext class_algebra: clause_evaluation_agreement
  via
    class_algebra: clause_evaluation \<mapsto> clause_evaluation,
    "class": clause_evaluation \<mapsto> other: clause_evaluation
  by unfold_locales

theorem class_algebra_models:
  assumes
    refl: "refl I" and
    entails: "upair ` I \<TTurnstile>s \<Union> (ground_instances ` N)"
  shows "class_algebra.models N"
  using class_algebra.models_if_other_models[OF class_structure_models[OF refl entails]] .

end

text \<open>A set of typed clauses that the calculus does not refute has its model congruence
  (\<^locale>\<open>superposition_calculus_unrefuted\<close>), a congruence on the ground terms.\<close>

locale_ext term_superposition_calculus_unrefuted =
  term_superposition_calculus +
  superposition_calculus_unrefuted
  via superposition_calculus_models
begin

sublocale_ext term_superposition_calculus_congruence
  via superposition_calculus_congruence
  by unfold_locales

end

text \<open>Over a monomorphic signature whose types have ground terms, the algebra of the classes of
  the model congruence models the set.\<close>

locale_ext term_superposition_calculus_unrefuted_algebra =
  typing: term_monomorphic_inhabited_type_system where \<F> = \<F> +
  term_superposition_calculus_unrefuted where less\<^sub>t = less\<^sub>t
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    less\<^sub>t :: "('f, 'v :: infinite) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool"
  via typing.term.typed.view: based_typed_substitution
begin

sublocale_ext term_superposition_calculus_class_algebra
  via typing: term_monomorphic_inhabited_type_system, term_superposition_calculus_congruence
  by unfold_locales

theorem algebra_models_unrefuted: "class_algebra.models N"
  using class_algebra_models[OF model_congruence(1, 5)] .

end

end
