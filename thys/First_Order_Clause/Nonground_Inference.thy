theory Nonground_Inference
  imports
    Clause_Substitution_Lifting
    Inference_Functor
begin


section \<open>Inferences\<close>

text \<open>Inferences as a lifting of their clauses.\<close>

locale inference_substitution_lifting =
  clause_substitution_lifting +
  inference: endomap_abstract_substitution_lifting where
    map = map_inference and to_set = set_inference and
    sub_subst = clause.subst and sub_is_ground = clause.is_ground
begin

no_named_notation subst: inference.subst
named_notation inference_subst: inference.subst

lemma subst_inference [simp]:
  "Infer Ps C \<cdot>\<iota> \<sigma> = Infer (map (\<lambda>P. P \<cdot> \<sigma>) Ps) (C \<cdot> \<sigma>)"
  unfolding inference.subst_def
  by simp

lemma inference_is_ground_clause_is_ground [simp]:
  "inference.is_ground (Infer Ps C) \<longleftrightarrow> list_all clause.is_ground Ps \<and> clause.is_ground C"
  using Ball_set inference.is_ground_def
  by auto

end

text \<open>The groundings of an inference are the groundings of its clauses.\<close>

locale inference_grounding_lifting =
  inference_substitution_lifting +
  clause_grounding_lifting +
  inference: endomap_grounding_lifting where
    map = map_inference and to_set = set_inference and
    ground_map = map_inference and ground_to_set = set_inference and
    map_to_ground = map_inference and map_from_ground = map_inference and
    sub_subst = clause.subst and sub_is_ground = clause.is_ground and
    sub_to_ground = clause.to_ground and sub_from_ground = clause.from_ground and
    sub_subst_to_ground = clause.ground.subst_to and
    sub_subst_from_ground = clause.ground.subst_from and
    sub_ground_subst = clause.ground.subst'
begin

lemma inference_from_ground_clause_from_ground [simp]:
  "inference.from_ground (Infer Ps C) = Infer (map clause.from_ground Ps) (clause.from_ground C)"
  by (simp add: inference.from_ground_eq)

lemma inference_to_ground_clause_to_ground [simp]:
  "inference.to_ground (Infer Ps C) = Infer (map clause.to_ground Ps) (clause.to_ground C)"
  by (simp add: inference.to_ground_eq)

end

text \<open>The variables of an inference are the variables of its clauses.\<close>

locale inference_substitution_action_lifting =
  inference_substitution_lifting +
  clause_substitution_action_lifting +
  inference: substitution_action_lifting where
    subst = inference.subst and to_set = set_inference and
    sub_subst = clause.subst and sub_is_ground = clause.is_ground and sub_vars = clause.vars
begin

lemma vars_inference [simp]:
  "inference.vars (Infer Ps C) = \<Union> (clause.vars ` set Ps) \<union> clause.vars C"
  unfolding inference.vars_def
  by auto

end

end
