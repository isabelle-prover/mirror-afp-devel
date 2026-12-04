theory Two_Sorted_Substitution
  imports
    Monoid_Action.Two_Sorted_Semidirect_Prod
    Sorted_Variable_Substitution
begin


section \<open>Substitutions of two sorts\<close>

text \<open>Each sort of a @{locale two_sorted_semidirect_prod} has its own variables, which determine
  its substitutions, and its own updates. The substitutions of the first sort leave the variables
  of the second sort unchanged.\<close>

locale two_sorted_variable_substitution =
  two_sorted_semidirect_prod where
    first_comp = first_comp and second_comp = second_comp and first_apply = first_apply and
    second_apply = second_apply +
  first: variable_generated_action where
    apply_subst = first_apply_subst and id_subst = first_id and subst = first_apply and
    guard = True and comp_subst = first_comp +
  second: variable_generated_action where
    apply_subst = second_apply_subst and id_subst = second_id and subst = second_apply and
    guard = True and comp_subst = second_comp
  for
    first_comp :: "'b \<Rightarrow> 'b \<Rightarrow> 'b" and
    second_comp :: "'b' \<Rightarrow> 'b' \<Rightarrow> 'b'" and
    first_apply :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" and
    second_apply :: "'a' \<Rightarrow> 'b' \<Rightarrow> 'a'" and
    first_apply_subst :: "'v \<Rightarrow> 'b \<Rightarrow> 'a" and
    second_apply_subst :: "'w \<Rightarrow> 'b' \<Rightarrow> 'a'" +
  assumes
    lifted_apply_id_subst [simp]:
      "\<And>y f. lifted_apply (second_apply_subst y second_id) f = second_apply_subst y second_id"
begin

fun apply_subst :: "'v + 'w \<Rightarrow> 'b \<times> 'b' \<Rightarrow> 'a + 'a'" where
  "apply_subst (Inl y) \<sigma> = Inl (first_apply_subst y (fst \<sigma>))"
| "apply_subst (Inr y) \<sigma> = Inr (second_apply_subst y (snd \<sigma>))"

lemma act_apply_subst: "second_apply_subst y (act g f) = lifted_apply (second_apply_subst y g) f"
  using exchange[of "second_apply_subst y second_id" g f]
  by (simp add: second.apply_subst_subst)

text \<open>The pairs are substitutions of the sum. The laws hold under every guard, so the sublocales
  also contain the instances of a user that guards with its own condition.\<close>

sublocale variable_generated_action where
  apply_subst = apply_subst and id_subst = id and
  subst = "\<lambda>e \<sigma>. endomap_pair.apply e (arrow \<sigma>)" and guard = guard and comp_subst = comp
  for guard
proof unfold_locales
  fix \<sigma> \<sigma>' :: "'b \<times> 'b'"
  assume "\<And>x. apply_subst x \<sigma> = apply_subst x \<sigma>'"

  from this[of "Inl x" for x] this[of "Inr y" for y] show "\<sigma> = \<sigma>'"
    by (auto intro: prod_eqI first.subst_ext[OF TrueI] second.subst_ext[OF TrueI])
next

  show "endomap_pair.apply (apply_subst x id) (arrow \<sigma>) = apply_subst x \<sigma>" for x \<sigma>
    by (cases x)
      (simp_all add: arrow_apply_eq_apply id_def first.apply_subst_subst second.apply_subst_subst)
next

  show
    "endomap_pair.apply e (arrow (comp \<sigma> \<sigma>')) =
      endomap_pair.apply (endomap_pair.apply e (arrow \<sigma>)) (arrow \<sigma>')"
    "endomap_pair.apply e (arrow id) = e"
    for e \<sigma> \<sigma>'
    by (simp_all add: arrow_apply_eq_apply action.action_compatibility)
qed

sublocale apply_subst: generic_comp_subst_iff where
  apply_subst = apply_subst and comp_subst = comp and
  subst = "\<lambda>e \<sigma>. endomap_pair.apply e (arrow \<sigma>)" and guard = guard
  for guard
proof unfold_locales
  fix x and \<sigma> \<sigma>' :: "'b \<times> 'b'"

  have "first_apply_subst y (first_comp f f') = first_apply (first_apply_subst y f) f'" for y f f'
    using first.action_compatibility[of "first_apply_subst y first_id" f f']
    by (simp add: first.apply_subst_subst)

  moreover have
    "second_apply_subst y (second_comp g g') = second_apply (second_apply_subst y g) g'" for y g g'
    using second.action_compatibility[of "second_apply_subst y second_id" g g']
    by (simp add: second.apply_subst_subst)

  ultimately show "apply_subst x (comp \<sigma> \<sigma>') = endomap_pair.apply (apply_subst x \<sigma>) (arrow \<sigma>')"
    by (cases x) (simp_all add: arrow_apply_eq_apply comp_def act_apply_subst)
qed

sublocale apply_subst: generic_sort_apply_subst where
  apply_subst = apply_subst and var_sort = sort and base_sort = sort and guard = guard
  for guard
proof unfold_locales

  show "sort (apply_subst x \<sigma>) = sort x" for x \<sigma>
    by (cases x) simp_all
qed

end

locale two_sorted_substitution_update =
  two_sorted_semidirect_prod where
    second_comp = second_comp and first_apply = first_apply and
    lifted_apply = lifted_apply +
  first: generic_apply_subst_update where
    apply_subst = first_apply_subst and subst_update = first_subst_update and guard = True and
    is_valid_update = "\<lambda>_ _. True" and id_subst = first_id +
  second: generic_apply_subst_update where
    apply_subst = second_apply_subst and subst_update = second_subst_update and guard = True and
    is_valid_update = "\<lambda>_ _. True" and id_subst = second_id
  for
    second_comp :: "'b' \<Rightarrow> 'b' \<Rightarrow> 'b'" and
    first_apply :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" and
    lifted_apply :: "'a' \<Rightarrow> 'b \<Rightarrow> 'a'" and
    first_apply_subst :: "'v \<Rightarrow> 'b \<Rightarrow> 'a" and
    second_apply_subst :: "'w \<Rightarrow> 'b' \<Rightarrow> 'a'" and
    first_subst_update :: "'b \<Rightarrow> 'v \<Rightarrow> 'a \<Rightarrow> 'b" and
    second_subst_update :: "'b' \<Rightarrow> 'w \<Rightarrow> 'a' \<Rightarrow> 'b'"
begin

fun subst_update :: "'b \<times> 'b' \<Rightarrow> 'v + 'w \<Rightarrow> 'a + 'a' \<Rightarrow> 'b \<times> 'b'" where
  "subst_update \<sigma> (Inl x) (Inl a) = (first_subst_update (fst \<sigma>) x a, snd \<sigma>)"
| "subst_update \<sigma> (Inr y) (Inr b) = (fst \<sigma>, second_subst_update (snd \<sigma>) y b)"
| "subst_update \<sigma> _ _ = \<sigma>"

end

locale two_sorted_variable_substitution_update =
  two_sorted_variable_substitution +
  two_sorted_substitution_update
begin

sublocale apply_subst: generic_apply_subst_update where
  apply_subst = apply_subst and subst_update = subst_update and guard = guard and
  is_valid_update = "\<lambda>x u. sort x = sort u" and id_subst = id
  for guard
proof unfold_locales

  show "apply_subst x (subst_update \<sigma> x u) = u" if "sort x = sort u" for x u \<sigma>
    using that first_neq_second
    by (cases x; cases u) (simp_all add: first.subst_update_same second.subst_update_same)

  show "apply_subst x (subst_update \<sigma> y u) = apply_subst x \<sigma>" if "x \<noteq> y" for x y u \<sigma>
    using that
    by (cases x; cases y; cases u)
      (simp_all add: first.subst_update_other second.subst_update_other)
qed

end

end
