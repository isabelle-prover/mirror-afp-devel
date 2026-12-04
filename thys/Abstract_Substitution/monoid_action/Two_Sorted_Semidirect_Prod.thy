theory Two_Sorted_Semidirect_Prod
  imports
    Monoid_Semidirect_Prod
    Bipointed
begin


section \<open>Semidirect products on two sorts\<close>

text \<open>Expressions of two sorts, e.g.\ types and terms, are the sum of two carriers. The first monoid
  acts on both carriers and the second one on the second carrier
  (@{locale right_monoid_action_semidirect_prod}), so a pair of their elements acts on the sum and
  keeps the sort of an expression.\<close>

locale two_sorted_semidirect_prod = right_monoid_action_semidirect_prod + bipointed
begin

lemma apply_Inl [simp]: "apply (Inl a) \<sigma> = Inl (first_apply a (fst \<sigma>))"
  by (simp add: apply_def arrow_def)

lemma apply_Inr [simp]: "apply (Inr a) \<sigma> = Inr (second_apply (lifted_apply a (fst \<sigma>)) (snd \<sigma>))"
  by (simp add: apply_def arrow_def)

lemma sort_apply_pair [simp]: "sort (apply e \<sigma>) = sort e"
  by (cases e) simp_all

text \<open>A pair acts as its arrow, a pair of functions.\<close>

lemma arrow_apply_eq_apply: "endomap_pair.apply e (arrow \<sigma>) = apply e \<sigma>"
  by (cases e) (simp_all add: arrow_def)

end

end
