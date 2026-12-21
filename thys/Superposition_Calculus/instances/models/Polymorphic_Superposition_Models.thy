theory Polymorphic_Superposition_Models
  imports
    Superposition_Calculus_Instances.Polymorphic_Superposition
    Superposition_Calculus_Models.Superposition_Saturation_Models
    Sorted_Free_Term_Instances_Models.Polymorphic_Nonground_Term_Algebra
    Sorted_Free_Term_Models.Sorted_Free_Term_Class_Algebra
begin


section \<open>Models of superposition on polymorphic terms\<close>

text \<open>The calculus on polymorphic terms has the models of \<^locale>\<open>superposition_calculus_models\<close>:
  a term variable only occurs in terms, as the types have type variables only.\<close>

context pterm_superposition_calculus
begin

sublocale_ext superposition_calculus_models
  via superposition_calculus
  by unfold_locales

end

text \<open>The structure of the classes of a congruence on the ground terms, as in
  \<open>Monomorphic_Superposition_Models\<close>.\<close>

locale_ext pterm_superposition_calculus_congruence =
  pterm_superposition_calculus +
  superposition_calculus_congruence
  via superposition_calculus_models

text \<open>A typed evaluation of the types and terms (\<^locale>\<open>superposition_calculus_evaluation\<close>) is a
  structure of the calculus, as in \<open>Monomorphic_Superposition_Models\<close>.\<close>

locale_ext pterm_superposition_calculus_evaluation =
  pterm_superposition_calculus +
  superposition_calculus_evaluation
  via superposition_calculus
begin

sublocale_ext superposition_calculus_structure
  via superposition_calculus_evaluation
  by unfold_locales

end

text \<open>One operation for every type and term symbol, respecting the declarations of a TF1 signature
  (\<^locale>\<open>pterm_tf1_algebra\<close>), gives every term a value. So the calculus refutes no set of clauses that
  the operations model. The terms of the calculus have the type \<^typ>\<open>'v\<close> of term variables of
  \<^locale>\<open>pterm_tf1_algebra\<close>.\<close>

locale_ext pterm_superposition_calculus_algebra =
  pterm_tf1_algebra where type_arity = type_arity and decl = decl +
  pterm_superposition_calculus_evaluation where less\<^sub>t = less\<^sub>t
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t :: "('tyf, 'tyv, 'f, 'v :: infinite) pterm \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow> bool"
  via pterm: typed_evaluation, pterm.typed.view: based_typed_substitution

text \<open>A congruence on the ground terms of a TF1 signature whose ground types have ground terms
  (\<^locale>\<open>pterm_tf1_inhabited_type_system\<close>), with the typing of the signature. As in
  \<open>Monomorphic_Superposition_Models\<close>, its classes are an algebra of the signature and so a typed
  evaluation of the calculus (\<^locale>\<open>pterm_superposition_calculus_algebra\<close>).\<close>

locale_ext pterm_superposition_calculus_class_algebra =
  pterm_tf1_inhabited_type_system where type_arity = type_arity and decl = decl +
  pterm_tf1_infinite_type_system where type_arity = type_arity and decl = decl +
  pterm_superposition_calculus_congruence where less\<^sub>t = less\<^sub>t
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t :: "('tyf, 'tyv, 'f, 'v :: infinite) pterm \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow> bool"
  via pterm.typed.view: based_typed_substitution
begin

sublocale_ext pterm: sorted_free_term_congruence_classes
  via
    pterm: sorted_free_term_base_pi_typed_substitution,
    term_entailment \<mapsto> all_vars.view: term_entailment
  by unfold_locales

sublocale_ext class_algebra: pterm_superposition_calculus_algebra
  via
    pterm_superposition_calculus,
    pterm.class_algebra: sorted_free_term_algebra \<mapsto> pterm: sorted_free_term_algebra
  by unfold_locales

text \<open>As in \<open>Monomorphic_Superposition_Models\<close>, the algebra evaluates the clauses as the classes do
  (\<^locale>\<open>clause_evaluation_agreement\<close>).\<close>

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

text \<open>The model congruence of a set of typed clauses that the calculus does not refute, as in
  \<open>Monomorphic_Superposition_Models\<close>.\<close>

locale_ext pterm_superposition_calculus_unrefuted =
  pterm_superposition_calculus +
  superposition_calculus_unrefuted
  via superposition_calculus_models
begin

sublocale_ext pterm_superposition_calculus_congruence
  via superposition_calculus_congruence
  by unfold_locales

end

text \<open>Over a TF1 signature whose ground types have ground terms, the algebra of the classes models
  the set, as in \<open>Monomorphic_Superposition_Models\<close>.\<close>

locale_ext pterm_superposition_calculus_unrefuted_algebra =
  pterm_tf1_inhabited_type_system where type_arity = type_arity and decl = decl +
  pterm_tf1_infinite_type_system where type_arity = type_arity and decl = decl +
  pterm_superposition_calculus_unrefuted where less\<^sub>t = less\<^sub>t
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv :: infinite list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    less\<^sub>t :: "('tyf, 'tyv, 'f, 'v :: infinite) pterm \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow> bool"
  via pterm.typed.view: based_typed_substitution
begin

sublocale_ext pterm_superposition_calculus_class_algebra
  via pterm_tf1_inhabited_type_system, pterm_superposition_calculus_congruence
  by unfold_locales

theorem algebra_models_unrefuted: "class_algebra.models N"
  using class_algebra_models[OF model_congruence(1, 5)] .

end


section \<open>Main results\<close>

text \<open>Soundness and completeness of the calculus on polymorphic terms. A model gives every type a
  set of values and, once the variables have values, every term a value.

  \<open>Soundness.\<close> If a set of clauses has a model, it is not refuted (\<open>refutation_sound\<close> in
  \<^locale>\<open>pterm_superposition_calculus_evaluation\<close>), and no run of saturation steps from it reaches the
  empty clause (\<open>saturation_sound\<close>).

  \<open>Completeness.\<close> If a set of clauses is not refuted, it has a model in which every type has a value
  (\<open>models_unrefuted\<close> and \<open>class_nonempty_types\<close> in \<^locale>\<open>pterm_superposition_calculus_unrefuted\<close>). If
  every ground type has a ground term, it also has such a model given by one operation for every
  symbol (\<open>algebra_models_unrefuted\<close> in \<^locale>\<open>pterm_superposition_calculus_unrefuted_algebra\<close>,
  \<open>pterm.class_algebra_nonempty_types\<close>).

  \<open>Saturation.\<close> A saturated set without the empty clause is not refuted
  (\<open>not_refuted_if_saturated\<close>), and neither is the first set of a fair run of saturation steps that
  never reaches the empty clause (\<open>not_refuted_if_fair_saturation\<close>). So both have a model.

  Theory \<open>Polymorphic_Superposition_Witness\<close> gives a model by operations for every signature.\<close>

end
