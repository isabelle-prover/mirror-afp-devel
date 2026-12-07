theory Equational_Typed_Clause
  imports
    Typed_Clause
    Equational_Clause
begin


section \<open>Typed equational clauses\<close>

text \<open>Both sides of an equational atom have the same type.\<close>

locale uprod_typed_substitution_lifting =
  uprod_substitution_action_lifting +
  homogeneous_typed_substitution_lifting where subst = subst and to_set = set_uprod
begin

lemma is_welltyped_Upair [simp]:
  "is_welltyped \<V> (Upair t t') \<longleftrightarrow> (\<exists>\<tau>. sub_welltyped \<V> t \<tau> \<and> sub_welltyped \<V> t' \<tau>)"
  unfolding is_welltyped_def
  by simp

end

text \<open>Typed equational clauses pair an equational clause with the environment that types its
  variables.\<close>

type_synonym ('t, 'v, 'ty) typed_clause = "('v \<rightharpoonup> 'ty) \<times> 't clause"

locale equational_typed_clause =
  equational_clause where subst = subst +
  "term": based_typed_substitution where subst = subst
  for subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69)
begin

sublocale_ext atom: uprod_typed_substitution_lifting
  via "term": based_typed_substitution
  by unfold_locales

sublocale_ext typed_clause
  via atom: typed_substitution \<mapsto> literal.sub: typed_substitution
  by unfold_locales

end

end
