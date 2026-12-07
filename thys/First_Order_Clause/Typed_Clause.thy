theory Typed_Clause
  imports
    Abstract_Substitution.Typed_Substitution_Lifting
    Clause_Substitution_Lifting
begin


section \<open>Typed literals and clauses\<close>

text \<open>A literal is welltyped if its atom is.\<close>

locale literal_typed_substitution_lifting =
  literal_substitution_action_lifting +
  typed_substitution_lifting where subst = subst and to_set = set_literal
begin

lemma is_welltyped_literal [simp]:
  "is_welltyped \<V> (Pos a) \<longleftrightarrow> sub_is_welltyped \<V> a"
  "is_welltyped \<V> (Neg a) \<longleftrightarrow> sub_is_welltyped \<V> a"
  unfolding is_welltyped_def
  by simp_all

lemma is_welltyped_atm_of: "is_welltyped \<V> l \<longleftrightarrow> sub_is_welltyped \<V> (atm_of l)"
  by (cases l) simp_all

end

text \<open>A multiset is welltyped if all its elements are.\<close>

locale multiset_typed_substitution_lifting =
  substitution_action_lifting_to_multiset +
  typed_substitution_lifting where subst = subst and to_set = set_mset
begin

sublocale_ext natural_magma_with_empty_typed_substitution_lifting where subst = subst
  via natural_magma_with_empty
  by unfold_locales

end


section \<open>Typed clauses\<close>

text \<open>Typed clauses pair a clause with the environment that types its variables. The atoms are
  typed over a base, and literals and clauses lift their typing.\<close>

type_synonym ('a, 'v, 'ty) typed_clause = "('v \<rightharpoonup> 'ty) \<times> 'a clause"

locale typed_clause =
  base: base_typed_substitution where
    subst = base_subst and vars = base_vars and is_ground = base_is_ground and
    welltyped = base_welltyped +
  clause_substitution_action_lifting where sub_vars = sub_vars +
  literal.sub: typed_substitution where
    subst = sub_subst and vars = sub_vars and is_ground = sub_is_ground and
    is_welltyped = sub_is_welltyped and base_vars = base_vars
  for
    base_vars :: "'base \<Rightarrow> 'v set" and
    sub_vars :: "'a \<Rightarrow> 'v set" and
    sub_is_welltyped
begin

sublocale literal: literal_typed_substitution_lifting
  by unfold_locales

sublocale_ext clause: multiset_typed_substitution_lifting
  via literal: typed_substitution \<mapsto> sub: typed_substitution
  by unfold_locales

lemma \<P>_is_welltyped:
  assumes "\<P> \<in> {Pos, Neg}"
  shows "literal.is_welltyped \<V> (\<P> a) \<longleftrightarrow> sub_is_welltyped \<V> a"
  using assms
  by auto

end

text \<open>Non-equational clauses: the atoms are the typed expressions themselves, e.g.\ terms. The
  literals lift the substitutions of the atoms, and then literals and clauses lift their typing.\<close>

locale nonequational_typed_clause =
  "term": based_typed_substitution where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

sublocale literal: literal_substitution_action_lifting where
  sub_subst = "(\<cdot>t)" and sub_vars = vars and sub_is_ground = is_ground
  by unfold_locales

sublocale_ext typed_clause
  via "term": typed_substitution \<mapsto> literal.sub: typed_substitution
  by unfold_locales

end

end
