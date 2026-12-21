theory Typed_Clause_Homomorphism
  imports Clause_Satisfaction
begin


section \<open>Homomorphisms of typed literals and clauses\<close>

text \<open>A homomorphism of typed atoms lifts to the atoms of equational clauses, to literals and to
  clauses: each container lifting is taken twice, and the homomorphism of the containers is the
  map of the container at the homomorphism of the elements.\<close>

locale uprod_typed_substitution_homomorphism_lifting =
  uprod_typed_substitution_lifting +
  sub: based_typed_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and vars = sub_vars and
    subst' = sub_subst' and is_ground' = sub_is_ground' and vars' = sub_vars' and
    embed = sub_embed and welltyped = sub_welltyped and welltyped' = sub_welltyped' +
  target: uprod_typed_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and apply_subst = apply_subst' and
    type_vars = type_vars' and sub_subst = sub_subst' and sub_is_ground = sub_is_ground' and
    sub_vars = sub_vars' and base_subst = base_subst' and base_is_ground = base_is_ground' and
    base_vars = base_vars' and is_viewable = is_viewable' and to_view = to_view' and
    from_view = from_view' and subst_to_view = subst_to_view' and
    subst_from_view = subst_from_view' and base_welltyped = base_welltyped' and
    sub_welltyped = sub_welltyped'
  for sub_subst' sub_is_ground' sub_vars' sub_embed sub_welltyped'
begin

sublocale endomap_abstract_substitution_homomorphism_lifting where
  map = map_uprod and to_set = set_uprod and map' = map_uprod and to_set' = set_uprod and
  map_to = map_uprod
  by unfold_locales

sublocale homogeneous_typed_substitution_homomorphism_lifting where
  to_set = set_uprod and subst = subst and to_set' = set_uprod and subst' = target.subst and
  embed = embed
  by unfold_locales

end

locale literal_typed_substitution_homomorphism_lifting =
  literal_typed_substitution_lifting +
  sub: typed_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and vars = sub_vars and
    subst' = sub_subst' and is_ground' = sub_is_ground' and vars' = sub_vars' and
    embed = sub_embed and is_welltyped = sub_is_welltyped and
    is_welltyped' = sub_is_welltyped' +
  target: literal_typed_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and apply_subst = apply_subst' and
    type_vars = type_vars' and sub_subst = sub_subst' and sub_is_ground = sub_is_ground' and
    sub_vars = sub_vars' and base_subst = base_subst' and base_is_ground = base_is_ground' and
    base_vars = base_vars' and base_welltyped = base_welltyped' and
    sub_is_welltyped = sub_is_welltyped'
  for sub_subst' sub_is_ground' sub_vars' sub_embed sub_is_welltyped'
begin

sublocale endomap_abstract_substitution_homomorphism_lifting where
  map = map_literal and to_set = set_literal and map' = map_literal and to_set' = set_literal and
  map_to = map_literal
  by unfold_locales

sublocale typed_substitution_homomorphism_lifting where
  to_set = set_literal and subst = subst and to_set' = set_literal and subst' = target.subst and
  embed = embed
  by unfold_locales

end

locale multiset_typed_substitution_homomorphism_lifting =
  multiset_typed_substitution_lifting +
  sub: typed_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and vars = sub_vars and
    subst' = sub_subst' and is_ground' = sub_is_ground' and vars' = sub_vars' and
    embed = sub_embed and is_welltyped = sub_is_welltyped and
    is_welltyped' = sub_is_welltyped' +
  target: multiset_typed_substitution_lifting where
    comp_subst = comp_subst' and id_subst = id_subst' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and apply_subst = apply_subst' and
    type_vars = type_vars' and sub_subst = sub_subst' and sub_is_ground = sub_is_ground' and
    sub_vars = sub_vars' and base_subst = base_subst' and base_is_ground = base_is_ground' and
    base_vars = base_vars' and base_welltyped = base_welltyped' and
    sub_is_welltyped = sub_is_welltyped'
  for sub_subst' sub_is_ground' sub_vars' sub_embed sub_is_welltyped'
begin

sublocale endomap_abstract_substitution_homomorphism_lifting where
  map = image_mset and to_set = set_mset and map' = image_mset and to_set' = set_mset and
  map_to = image_mset
  by unfold_locales

sublocale typed_substitution_homomorphism_lifting where
  to_set = set_mset and subst = subst and to_set' = set_mset and subst' = target.subst and
  embed = embed
  by unfold_locales

end

text \<open>A homomorphism of the typed atoms of clauses lifts to the literals and the clauses. A typed
  clause is mapped with its environment. A clause and its image have the same variables, and with
  variables, the image is welltyped in the image of an environment exactly if the clause is
  welltyped.\<close>

locale typed_clause_homomorphism =
  typed_clause +
  literal.sub: typed_substitution_homomorphism where
    subst = sub_subst and is_ground = sub_is_ground and vars = sub_vars and
    subst' = sub_subst' and is_ground' = sub_is_ground' and vars' = sub_vars' and
    embed = sub_embed and is_welltyped = sub_is_welltyped and
    is_welltyped' = sub_is_welltyped' +
  target: typed_clause where
    comp_subst = comp_subst' and id_subst = id_subst' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and type_vars = type_vars' and apply_subst = apply_subst' and
    base_subst = base_subst' and base_is_ground = base_is_ground' and base_vars = base_vars' and
    base_welltyped = base_welltyped' and sub_subst = sub_subst' and
    sub_is_ground = sub_is_ground' and sub_vars = sub_vars' and
    sub_is_welltyped = sub_is_welltyped'
  for sub_subst' sub_is_ground' sub_vars' sub_embed sub_is_welltyped'
begin

sublocale_ext literal: literal_typed_substitution_homomorphism_lifting
  via literal.sub: typed_substitution_homomorphism \<mapsto> sub: typed_substitution_homomorphism
  by unfold_locales

sublocale_ext clause: multiset_typed_substitution_homomorphism_lifting
  via literal: typed_substitution_homomorphism \<mapsto> sub: typed_substitution_homomorphism
  by unfold_locales

definition typed_clause_embed where
  "typed_clause_embed \<equiv> map_prod literal.sub.base.env_embed clause.embed"

end

text \<open>A homomorphism of the typed terms of equational clauses maps the atoms term by term.\<close>

locale equational_typed_clause_homomorphism =
  equational_typed_clause where subst = subst and apply_subst = apply_subst +
  target: equational_typed_clause where
    comp_subst = comp_subst' and id_subst = id_subst' and is_ground = is_ground' and
    vars = vars' and base_subst = base_subst' and base_is_ground = base_is_ground' and
    base_vars = base_vars' and is_viewable = is_viewable' and to_view = to_view' and
    from_view = from_view' and subst_to_view = subst_to_view' and
    subst_from_view = subst_from_view' and type_subst = type_subst' and
    type_is_ground = type_is_ground' and type_vars = type_vars' and apply_subst = apply_subst' and
    base_welltyped = base_welltyped' and welltyped = welltyped' and subst = subst' +
  "term": based_typed_substitution_homomorphism where
    subst = subst and apply_subst = apply_subst and apply_subst' = apply_subst'
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>v\<close> 69) and
    apply_subst' :: "'v \<Rightarrow> 'subst' \<Rightarrow> 'base'"
begin

sublocale_ext atom: uprod_typed_substitution_homomorphism_lifting
  via
    atom: uprod_typed_substitution_lifting \<mapsto> uprod_typed_substitution_lifting,
    target.atom: uprod_typed_substitution_lifting \<mapsto> target: uprod_typed_substitution_lifting,
    "term": based_typed_substitution_homomorphism \<mapsto> sub: based_typed_substitution_homomorphism
  by unfold_locales

sublocale_ext typed_clause_homomorphism
  via atom: typed_substitution_homomorphism \<mapsto> literal.sub: typed_substitution_homomorphism
  by unfold_locales

end


section \<open>The restriction of the satisfaction of clauses along a homomorphism\<close>

text \<open>The restriction of a typed evaluation of the terms of the target decides the truth of the
  clauses of the source: a clause is true in the restriction exactly if its image is true. With
  variables, the restriction satisfies a typed clause exactly if the evaluation satisfies its
  image, and it models a set of typed clauses exactly if the evaluation models the images.\<close>

locale_ext clause_evaluation_restriction =
  equational_typed_clause_homomorphism +
  target: clause_evaluation +
  typed_evaluation_restriction
  via target: equational_typed_clause, term.base: base_typed_substitution_homomorphism
begin

sublocale_ext restrict: clause_evaluation
  via restrict: typed_evaluation
  by unfold_locales

lemma true_under_restrict_iff: "target.true_under \<alpha> (clause.embed C) \<longleftrightarrow> restrict.true_under \<alpha> C"
  unfolding clause.embed_def
  unfolding literal.embed_def
  unfolding atom.embed_def target.true_under_def restrict.true_under_def restrict_eval_def
    multiset.map_comp Clausal_Logic.literal.map_comp uprod.map_comp comp_def term.from_embed ..

lemma satisfies_restrict_iff:
  assumes term.base.exists_nonground
  shows "target.satisfies (term.base.env_embed \<V>, clause.embed C) \<longleftrightarrow> restrict.satisfies (\<V>, C)"
  unfolding target.satisfies_Pair restrict.satisfies_Pair clause.is_welltyped_embed_iff[OF assms]
    clause.vars_embed term.base.dependency_closure_env_embed[OF assms]
    term.base.is_welltyped_embed_var_iff[OF assms] typed_valuation_on_restrict_iff[OF assms]
    true_under_restrict_iff ..

lemma models_restrict_iff:
  assumes term.base.exists_nonground
  shows "target.models (typed_clause_embed ` N) \<longleftrightarrow> restrict.models N"
  using satisfies_restrict_iff[OF assms]
  unfolding target.models_def restrict.models_def typed_clause_embed_def
  by auto

end

text \<open>A typed evaluation of the target expands a typed evaluation of the source, if its restriction
  is the evaluation of the source (\<^locale>\<open>typed_evaluation_expansion\<close>). With variables, the
  source models a set of typed clauses exactly if the target models their images.\<close>

locale_ext clause_evaluation_expansion =
  clause_evaluation_restriction +
  typed_evaluation_expansion
  via typed_evaluation_restriction
begin

sublocale_ext source: clause_evaluation where eval = source_eval and has_type = source_has_type
  via equational_typed_clause
  unfolding restrict_eval_eq[symmetric] restrict_has_type_eq[symmetric]
  by unfold_locales

lemma models_iff_target_models:
  assumes term.base.exists_nonground
  shows "source.models N \<longleftrightarrow> target.models (typed_clause_embed ` N)"
  unfolding models_restrict_iff[OF assms] restrict_eval_eq restrict_has_type_eq ..

end

end
