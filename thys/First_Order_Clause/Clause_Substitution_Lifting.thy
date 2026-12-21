theory Clause_Substitution_Lifting
  imports Literal_Substitution_Lifting
begin


section \<open>Clauses\<close>

text \<open>Clauses are two stacked liftings: the clauses lift the literals, and the literals lift the
  atoms.\<close>

locale clause_substitution_lifting =
  literal: literal_substitution_lifting +
  clause: endomap_abstract_substitution_lifting where
    map = image_mset and to_set = set_mset and
    sub_subst = literal.subst and sub_is_ground = literal.is_ground
begin

no_named_notation subst: literal.subst
named_notation literal_subst: literal.subst
named_notation subst: clause.subst

end

text \<open>The groundings of a clause are the groundings of its literals.\<close>

locale clause_grounding_lifting =
  clause_substitution_lifting +
  literal: literal_grounding_lifting +
  clause: grounding_lifting_to_multiset where
    sub_subst = literal.subst and sub_is_ground = literal.is_ground and
    sub_to_ground = literal.to_ground and sub_from_ground = literal.from_ground and
    sub_subst_to_ground = literal.ground.subst_to and
    sub_subst_from_ground = literal.ground.subst_from and
    sub_ground_subst = literal.ground.subst'

text \<open>The variables of a clause are the variables of its literals.\<close>

locale clause_substitution_action_lifting =
  clause_substitution_lifting +
  literal: literal_substitution_action_lifting +
  clause: substitution_action_lifting_to_multiset where
    sub_subst = literal.subst and sub_is_ground = literal.is_ground and sub_vars = literal.vars
begin

text \<open>Lemmas for literals of either polarity \<open>\<P>\<close>.\<close>

lemma \<P>_simps:
  assumes "\<P> \<in> {Pos, Neg}"
  shows
    "\<And>a \<sigma>. \<P> a \<cdot>l \<sigma> = \<P> (sub_subst a \<sigma>)"
    "\<And>a. literal.vars (\<P> a) = sub_vars a"
    "\<And>a. atm_of (\<P> a) = a"
  using assms
  by auto

end

end
