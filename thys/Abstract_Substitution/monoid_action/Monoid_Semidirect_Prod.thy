theory Monoid_Semidirect_Prod
  imports
    Monoid_Action
    Const_Function
begin


section \<open>Semidirect products of monoids\<close>

text \<open>The first monoid acts on the second by monoid homomorphisms. The product of two monoids is the
  case of the trivial action.\<close>

locale monoid_semidirect_prod =
  first: monoid first_comp first_id +
  second: monoid second_comp second_id
  for first_comp first_id second_comp second_id +
  fixes act :: "'b \<Rightarrow> 'a \<Rightarrow> 'b"
  assumes
    act_comp: "\<And>b a a'. act b (first_comp a a') = act (act b a) a'" and
    act_id: "\<And>b. act b first_id = b" and
    act_second_comp: "\<And>b b' a. act (second_comp b b') a = second_comp (act b a) (act b' a)" and
    act_second_id: "\<And>a. act second_id a = second_id"
begin

definition comp :: "'a \<times> 'b \<Rightarrow> 'a \<times> 'b \<Rightarrow> 'a \<times> 'b" where
  "comp a b \<equiv> (first_comp (fst a) (fst b), second_comp (act (snd a) (fst b)) (snd b))"

definition id where
  "id \<equiv> (first_id, second_id)"

sublocale monoid comp id
  by
    unfold_locales
    (auto simp:
      id_def comp_def first.assoc second.assoc act_comp act_id act_second_comp act_second_id)

end


section \<open>Products of monoids\<close>

locale monoid_prod =
  first: monoid first_comp first_id +
  second: monoid second_comp second_id
  for first_comp first_id second_comp second_id
begin

sublocale monoid_semidirect_prod where act = "\<lambda>b _. b"
  by unfold_locales (rule refl)+

end


section \<open>Semidirect products of monoid actions\<close>

text \<open>The semidirect product acts on the sum of the two carriers: the first monoid acts on the first
  carrier, and on the second carrier it acts through the lifted action before the second monoid
  acts.\<close>

locale right_monoid_action_semidirect_prod =
  monoid_semidirect_prod where first_comp = first_comp and second_comp = second_comp +
  first: right_monoid_action first_comp first_id first_apply +
  lifted: right_monoid_action first_comp first_id lifted_apply +
  second: right_monoid_action second_comp second_id second_apply
  for
    first_comp :: "'b \<Rightarrow> 'b \<Rightarrow> 'b" and
    second_comp :: "'b' \<Rightarrow> 'b' \<Rightarrow> 'b'" and
    first_apply :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" and
    lifted_apply :: "'a' \<Rightarrow> 'b \<Rightarrow> 'a'" and
    second_apply :: "'a' \<Rightarrow> 'b' \<Rightarrow> 'a'" +
  assumes
    exchange:
      "\<And>a f g. lifted_apply (second_apply a g) f = second_apply (lifted_apply a f) (act g f)"
begin

definition arrow :: "'b \<times> 'b' \<Rightarrow> ('a \<Rightarrow> 'a) \<times> ('a' \<Rightarrow> 'a')" where
  "arrow a \<equiv> (\<lambda>x. first_apply x (fst a), \<lambda>y. second_apply (lifted_apply y (fst a)) (snd a))"

definition "apply" :: "'a + 'a' \<Rightarrow> 'b \<times> 'b' \<Rightarrow> 'a + 'a'" where
  "apply e a \<equiv> map_sum (fst (arrow a)) (snd (arrow a)) e"

lemma arrow_comp:
  "arrow (comp a b) = (fst (arrow b) \<circ> fst (arrow a), snd (arrow b) \<circ> snd (arrow a))"
  by (auto simp:
      arrow_def comp_def fun_eq_iff exchange first.action_compatibility
      lifted.action_compatibility second.action_compatibility)

lemma arrow_id: "arrow id = (\<lambda>x. x, \<lambda>y. y)"
  by (auto simp: arrow_def id_def)

sublocale action: right_monoid_action comp id "apply"
proof unfold_locales

  show "apply a (comp f g) = apply (apply a f) g" for a f g
    by (cases a) (auto simp: apply_def arrow_comp)

  show "apply a id = a" for a
    by (cases a) (auto simp: apply_def arrow_id)
qed

end


section \<open>Products of monoid actions\<close>

text \<open>Two monoid actions give an action of the product monoid on the sum of the two carriers: each
  component acts on its summand.\<close>

locale right_monoid_action_prod =
  first: right_monoid_action first_comp first_id first_apply +
  second: right_monoid_action second_comp second_id second_apply
  for
    first_comp first_id second_comp second_id and
    first_apply :: "'a \<Rightarrow> 'b \<Rightarrow> 'a" and
    second_apply :: "'a' \<Rightarrow> 'b' \<Rightarrow> 'a'"
begin

sublocale monoid_prod
  by unfold_locales

sublocale right_monoid_action_semidirect_prod where act = "\<lambda>b _. b" and lifted_apply = const
  by unfold_locales simp_all

end

text \<open>Pairs of functions act on the sum of their domains.\<close>

global_interpretation endomap_pair: right_monoid_action_prod "(\<circ>>)" id "(\<circ>>)" id fun_apply fun_apply
  by unfold_locales auto

lemma endomap_pair_apply [simp]:
  "endomap_pair.apply (Inl a) \<phi> = Inl (fst \<phi> a)"
  "endomap_pair.apply (Inr b) \<phi> = Inr (snd \<phi> b)"
  by (simp_all add: endomap_pair.apply_def endomap_pair.arrow_def)

end
