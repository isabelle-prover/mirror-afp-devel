theory Abstract_Substitution
  imports
    Monoid_Action.View
    Monoid_Action.Const_Function
    Monoid_Action.Locale_Witness
    Abstract_Substitution_Notation
    Monoid_Action.Locale_Ext
begin

abbreviation set_prod where
  "set_prod \<equiv> \<lambda>(t, t'). {t, t'}"

lemma Union_set_prod_Union_Times:
  "\<Union> (set_prod ` (\<Union>X \<in> XX. X \<times> X)) = \<Union> XX"
  by auto


section \<open>Assumption-free Substitution\<close>

locale abstract_substitution_ops =
  fixes
    subst :: "'x \<Rightarrow> 's \<Rightarrow> 'x" (infixl \<open>\<cdot>\<close> 69) and
    id_subst :: 's and
    comp_subst :: "'s \<Rightarrow> 's \<Rightarrow> 's" (infixl \<open>\<odot>\<close> 70) and
    is_ground :: "'x \<Rightarrow> bool"
begin

definition subst_set :: "'x set \<Rightarrow> 's \<Rightarrow> 'x set" where
  "subst_set X \<sigma> = (\<lambda>x. subst x \<sigma>) ` X"

definition subst_list :: "'x list \<Rightarrow> 's \<Rightarrow> 'x list" where
  "subst_list xs \<sigma> = map (\<lambda>x. subst x \<sigma>) xs"

definition is_ground_set :: "'x set \<Rightarrow> bool" where
  "is_ground_set X \<longleftrightarrow> (\<forall>x \<in> X. is_ground x)"

definition is_ground_subst :: "'s \<Rightarrow> bool" where
  "is_ground_subst \<gamma> \<longleftrightarrow> (\<forall>x. is_ground (x \<cdot> \<gamma>))"

definition generalizes :: "'x \<Rightarrow> 'x \<Rightarrow> bool" where
  "generalizes x y \<longleftrightarrow> (\<exists>\<sigma>. x \<cdot> \<sigma> = y)"

definition specializes :: "'x \<Rightarrow> 'x \<Rightarrow> bool" where
  "specializes x y \<equiv> generalizes y x"

definition strictly_generalizes :: "'x \<Rightarrow> 'x \<Rightarrow> bool" where
  "strictly_generalizes x y \<longleftrightarrow> generalizes x y \<and> \<not> generalizes y x"

definition strictly_specializes :: "'x \<Rightarrow> 'x \<Rightarrow> bool" where
  "strictly_specializes x y \<equiv> strictly_generalizes y x"

definition instances :: "'x \<Rightarrow> 'x set" where
  "instances x = {y. generalizes x y}"

definition instances_set :: "'x set \<Rightarrow> 'x set" where
  "instances_set X = (\<Union>x \<in> X. instances x)"

definition ground_instances :: "'x \<Rightarrow> 'x set" where
  "ground_instances x = {x\<^sub>\<G> \<in> instances x. is_ground x\<^sub>\<G>}"

definition ground_instances_set :: "'x set \<Rightarrow> 'x set" where
  "ground_instances_set X = {x\<^sub>\<G> \<in> instances_set X. is_ground x\<^sub>\<G>}"

abbreviation exists_nonground where
  "exists_nonground \<equiv> \<exists>e. \<not>is_ground e"

lemma ground_instances_set_eq_Union_ground_instances:
  "ground_instances_set X = (\<Union>x \<in> X. ground_instances x)"
  unfolding ground_instances_set_def ground_instances_def instances_set_def
  by auto

lemma ground_instances_eq_Collect_subst_grounding:
  "ground_instances x = {x \<cdot> \<gamma> | \<gamma>. is_ground (x \<cdot> \<gamma>)}"
  by (auto simp: ground_instances_def instances_def generalizes_def)

lemma mem_ground_instancesE [elim]:
  fixes x x\<^sub>G :: 'x
  assumes "x\<^sub>G \<in> ground_instances x"
  obtains \<gamma> :: 's where "x\<^sub>G = x \<cdot> \<gamma>" and "is_ground (x \<cdot> \<gamma>)"
  using assms
  unfolding ground_instances_eq_Collect_subst_grounding mem_Collect_eq
  by iprover

lemma mem_ground_instances_setE [elim]:
  fixes x\<^sub>G :: 'x and X :: "'x set"
  assumes "x\<^sub>G \<in> ground_instances_set X"
  obtains x :: 'x and \<gamma> :: 's where "x \<in> X" and "x\<^sub>G = x \<cdot> \<gamma>" and "is_ground (x \<cdot> \<gamma>)"
  using assms
  unfolding ground_instances_set_eq_Union_ground_instances
  by blast

definition is_unifier :: "'s \<Rightarrow> 'x set \<Rightarrow> bool" where
  "is_unifier \<upsilon> X \<longleftrightarrow> X = {} \<or> card (subst_set X \<upsilon>) = 1"

definition is_unifier_set :: "'s \<Rightarrow> 'x set set \<Rightarrow> bool" where
  "is_unifier_set \<upsilon> XX \<longleftrightarrow> (\<forall>X \<in> XX. is_unifier \<upsilon> X)"

definition is_mgu :: "'s \<Rightarrow> 'x set set \<Rightarrow> bool" where
  "is_mgu \<mu> XX \<longleftrightarrow> is_unifier_set \<mu> XX \<and> (\<forall>\<upsilon>. is_unifier_set \<upsilon> XX \<longrightarrow> (\<exists>\<sigma>. \<mu> \<odot> \<sigma> = \<upsilon>))"

definition is_imgu :: "'s \<Rightarrow> 'x set set \<Rightarrow> bool" where
  "is_imgu \<mu> XX \<longleftrightarrow> is_unifier_set \<mu> XX \<and> (\<forall>\<tau>. is_unifier_set \<tau> XX \<longrightarrow> \<mu> \<odot> \<tau> = \<tau>)"

lemma is_unifier_iff: "is_unifier \<sigma> X \<longleftrightarrow> (\<forall>x \<in> X. \<forall>y \<in> X. x \<cdot> \<sigma> = y \<cdot> \<sigma>)"
proof (rule iffI)

  show "is_unifier \<sigma> X \<Longrightarrow> (\<forall>x \<in> X. \<forall>y \<in> X. x \<cdot> \<sigma> = y \<cdot> \<sigma>)"
    unfolding is_unifier_def subst_set_def
    by (smt (verit, best) all_not_in_conv card_1_singletonE imageI singletonD)
next

  show "(\<forall>x \<in> X. \<forall>y \<in> X. x \<cdot> \<sigma> = y \<cdot> \<sigma>) \<Longrightarrow> is_unifier \<sigma> X"
    unfolding is_unifier_def subst_set_def
    by (smt (verit, del_insts) ex_in_conv image_iff is_singletonI' is_singleton_altdef)
qed

lemma is_unifier_singleton [simp]: "is_unifier \<upsilon> {x}"
  by (simp add: is_unifier_iff)

lemma is_unifier_empty [simp]: "is_unifier \<sigma> {}"
  by (simp add: is_unifier_iff)

lemma is_unifier_set_empty [simp]: "is_unifier_set \<sigma> {}"
  by (simp add: is_unifier_set_def)

lemma is_unifier_set_insert:
  "is_unifier_set \<sigma> (insert X XX) \<longleftrightarrow> is_unifier \<sigma> X \<and> is_unifier_set \<sigma> XX"
  by (simp add: is_unifier_set_def)

lemma is_unifier_set_insert_singleton [simp]:
  "is_unifier_set \<sigma> (insert {x} XX) \<longleftrightarrow> is_unifier_set \<sigma> XX"
  by (simp add: is_unifier_set_def)

lemma is_mgu_insert_singleton [simp]: "is_mgu \<mu> (insert {x} XX) \<longleftrightarrow> is_mgu \<mu> XX"
  by (simp add: is_mgu_def)

lemma is_imgu_insert_singleton [simp]: "is_imgu \<mu> (insert {x} XX) \<longleftrightarrow> is_imgu \<mu> XX"
  by (simp add: is_imgu_def)

lemma subst_set_empty [simp]: "subst_set {} \<sigma> = {}"
  by (simp only: subst_set_def image_empty)

lemma subst_set_insert [simp]: "subst_set (insert x X) \<sigma> = insert (x \<cdot> \<sigma>) (subst_set X \<sigma>)"
  by (simp only: subst_set_def image_insert)

lemma subst_set_union [simp]: "subst_set (X1 \<union> X2) \<sigma> = subst_set X1 \<sigma> \<union> subst_set X2 \<sigma>"
  by (simp only: subst_set_def image_Un)

lemma subst_list_Nil [simp]: "subst_list [] \<sigma> = []"
  by (simp only: subst_list_def list.map)

lemma subst_list_insert [simp]: "subst_list (x # xs) \<sigma> = (x \<cdot> \<sigma>) # (subst_list xs \<sigma>)"
  by (simp only: subst_list_def list.map)

lemma subst_list_append [simp]: "subst_list (xs\<^sub>1 @ xs\<^sub>2) \<sigma> = subst_list xs\<^sub>1 \<sigma> @ subst_list xs\<^sub>2 \<sigma>"
  by (simp only: subst_list_def map_append)

lemma is_unifier_set_union:
  "is_unifier_set \<upsilon> (XX\<^sub>1 \<union> XX\<^sub>2) \<longleftrightarrow> is_unifier_set \<upsilon> XX\<^sub>1 \<and> is_unifier_set \<upsilon> XX\<^sub>2"
  by (auto simp: is_unifier_set_def)

lemma is_unifier_subset: "is_unifier \<upsilon> A \<Longrightarrow> B \<subseteq> A \<Longrightarrow> is_unifier \<upsilon> B"
  unfolding is_unifier_iff
  by auto

lemma is_ground_set_subset: "is_ground_set A \<Longrightarrow> B \<subseteq> A \<Longrightarrow> is_ground_set B"
  by (auto simp: is_ground_set_def)

lemma is_ground_set_ground_instances [simp]: "is_ground_set (ground_instances x)"
  by (simp add: ground_instances_def is_ground_set_def)

lemma is_ground_set_ground_instances_set [simp]: "is_ground_set (ground_instances_set x)"
  by (simp add: ground_instances_set_def is_ground_set_def)

lemma is_unifier_two_iff [simp]:
  "is_unifier \<upsilon> {x, y} \<longleftrightarrow> x \<cdot> \<upsilon> = y \<cdot> \<upsilon>"
  unfolding is_unifier_def
  using insertCI
  by fastforce

lemma is_unifier_set_two_iff [simp]:
  "is_unifier_set \<upsilon> {{x, y}} \<longleftrightarrow> x \<cdot> \<upsilon> = y \<cdot> \<upsilon>"
  unfolding is_unifier_set_def
  by simp

lemma is_imgu_two_iff: "is_imgu \<mu> {{x, y}} \<longleftrightarrow> x \<cdot> \<mu> = y \<cdot> \<mu> \<and> (\<forall>\<tau>. x \<cdot> \<tau> = y \<cdot> \<tau> \<longrightarrow> \<mu> \<odot> \<tau> = \<tau>)"
  unfolding is_imgu_def is_unifier_set_def is_unifier_iff
  by auto

lemma is_unifier_set_set_prod_iff:
  "is_unifier_set \<upsilon> (set_prod ` P) \<longleftrightarrow> (\<forall>(x, y) \<in> P. x \<cdot> \<upsilon> = y \<cdot> \<upsilon>)"
  unfolding is_unifier_set_def
  by auto

lemma is_unifier_set_set_prod_Union_Times:
  "is_unifier_set \<upsilon> (set_prod ` (\<Union>X \<in> XX. X \<times> X)) \<longleftrightarrow> is_unifier_set \<upsilon> XX"
  unfolding is_unifier_set_set_prod_iff is_unifier_set_def is_unifier_iff
  by auto

lemma is_imgu_cong:
  assumes "\<And>\<tau>. is_unifier_set \<tau> XX \<longleftrightarrow> is_unifier_set \<tau> YY"
  shows "is_imgu \<mu> XX \<longleftrightarrow> is_imgu \<mu> YY"
  using assms
  unfolding is_imgu_def
  by simp

lemma obtain_imgu_absorption:
  assumes "is_unifier_set \<upsilon> XX" "is_imgu \<mu> XX"
  obtains \<sigma> where "\<upsilon> = \<mu> \<odot> \<sigma>"
  using assms
  unfolding is_imgu_def
  by metis

end


section \<open>Basic Substitution\<close>

locale abstract_substitution_monoid = monoid comp_subst id_subst
  for
    comp_subst :: "'s \<Rightarrow> 's \<Rightarrow> 's" (infixl \<open>\<odot>\<close> 70) and
    id_subst :: 's
begin

abbreviation is_renaming where
 "is_renaming \<equiv> is_right_invertible"

lemmas is_renaming_def = is_right_invertible_def

abbreviation renaming_inverse where
  "renaming_inverse \<equiv> right_inverse"

lemmas renaming_inverse_def = right_inverse_def

lemmas is_renaming_id_subst = neutral_is_right_invertible

definition is_idem :: "'s \<Rightarrow> bool" where
  "is_idem a \<longleftrightarrow> comp_subst a a = a"

lemma is_idem_id_subst [simp]: "is_idem id_subst"
  by (simp add: is_idem_def)

lemma exists_renaming [intro]: "\<exists>\<rho>. is_renaming \<rho>"
  using neutral_is_right_invertible
  by blast

lemma exists_idem [intro]: "\<exists>\<sigma>. is_idem \<sigma>"
  using is_idem_id_subst
  by blast

end

locale abstract_substitution =
  abstract_substitution_monoid where id_subst = id_subst +
  comp_subst: right_monoid_action comp_subst id_subst subst +
  abstract_substitution_ops subst id_subst comp_subst is_ground
  for
    id_subst :: 's and
    subst :: "'x \<Rightarrow> 's \<Rightarrow> 'x" (infixl \<open>\<cdot>\<close> 69) and

    \<comment> \<open>Predicate identifying the fixed elements w.r.t. the monoid action\<close>
    is_ground :: "'x \<Rightarrow> bool" +
  assumes
    all_subst_ident_if_ground: "is_ground x \<Longrightarrow> (\<forall>\<sigma>. x \<cdot> \<sigma> = x)"
begin

sublocale comp_subst_set: right_monoid_action comp_subst id_subst subst_set
  using comp_subst.lifting_monoid_action_to_set unfolding subst_set_def .

sublocale comp_subst_list: right_monoid_action comp_subst id_subst subst_list
  using comp_subst.lifting_monoid_action_to_list unfolding subst_list_def .


subsection \<open>Substitution Composition\<close>

lemmas subst_comp_subst [simp] = comp_subst.action_compatibility
lemmas subst_set_comp_subst [simp] = comp_subst_set.action_compatibility
lemmas subst_list_comp_subst [simp] = comp_subst_list.action_compatibility


subsection \<open>Substitution Identity\<close>

lemmas subst_id_subst = comp_subst.action_neutral
lemmas subst_set_id_subst = comp_subst_set.action_neutral
lemmas subst_list_id_subst = comp_subst_list.action_neutral

lemma subst_inv:
  assumes "\<sigma> \<odot> \<sigma>_inv = id_subst"
  shows "e \<cdot> \<sigma> \<cdot> \<sigma>_inv = e"
  using assms
  by (metis subst_comp_subst subst_id_subst)

lemma is_mgu_id_subst_empty [simp]: "is_mgu id_subst {}"
  by (simp add: is_mgu_def)

lemma is_imgu_id_subst_empty [simp]: "is_imgu id_subst {}"
  by (simp add: is_imgu_def)

lemma is_unifier_id_subst: "is_unifier id_subst X \<longleftrightarrow> X = {} \<or> card X = 1"
  unfolding is_unifier_def
  by auto

lemma is_unifier_set_id_subst: "is_unifier_set id_subst XX \<longleftrightarrow> (\<forall>X \<in> XX. X = {} \<or> card X = 1)"
  by (simp add: is_unifier_set_def is_unifier_id_subst)

lemma is_mgu_id_subst: "is_mgu id_subst XX \<longleftrightarrow> (\<forall>X \<in> XX. X = {} \<or> card X = 1)"
  by (simp add: is_mgu_def is_unifier_set_id_subst)

lemma is_imgu_id_subst: "is_imgu id_subst XX \<longleftrightarrow> (\<forall>X \<in> XX. X = {} \<or> card X = 1)"
  by (simp add: is_imgu_def is_unifier_set_id_subst)


subsection \<open>Generalization\<close>

(* We use the locale preordering instead of the class locale preorder, because new qualified
   interpretations of preorder fail in every theory that imports
   Complete_Non_Orders.Binary_Relations (e.g. via Sorted_Terms.Sorted_Terms), observed with
   Isabelle2026:
   In context preorder, Binary_Relations declares subclass qorder (class qorder has
   sublocale order: quasi_ordering UNIV) and sublocale order: strict_quasi_ordering UNIV.
   Both reuse the qualifier order of HOL's sublocale order: preordering less_eq less in
   class preorder, and both sides declare a fact refl (Binary_Relations.reflexive.refl and
   Orderings.partial_preordering.refl). For the class itself this is harmless, since the two
   facts live in different theories (Orderings.order.refl and Binary_Relations.order.refl).
   An interpretation Q: preorder le less in a theory T, however, declares both as
   T.Q.order.refl and fails with
     Duplicate fact declaration T.Q.order.refl vs. T.Q.order.refl
     The above error(s) occurred while activating facts of locale instance
     Q.order : reflexive UNIV le *)
sublocale generalizes: preordering generalizes strictly_generalizes
  by
    unfold_locales
    (auto intro: subst_id_subst subst_comp_subst simp: strictly_generalizes_def generalizes_def)

lemma generalizes_preorder: "class.preorder generalizes strictly_generalizes"
  using generalizes.strict_iff_not generalizes.refl generalizes.trans
  by unfold_locales assumption+

lemma generalizes_antisym_if:
  assumes "\<And>\<sigma>\<^sub>1 \<sigma>\<^sub>2 x. x \<cdot> \<sigma>\<^sub>1 \<odot> \<sigma>\<^sub>2 = x \<Longrightarrow> x \<cdot> \<sigma>\<^sub>1 = x"
  shows "\<And>x y. generalizes x y \<Longrightarrow> generalizes y x \<Longrightarrow> x = y"
  using assms
  by (metis generalizes_def subst_comp_subst)

lemma order_generalizes_if:
  assumes "\<And>\<sigma>\<^sub>1 \<sigma>\<^sub>2 x. x \<cdot> \<sigma>\<^sub>1 \<odot> \<sigma>\<^sub>2 = x \<Longrightarrow> x \<cdot> \<sigma>\<^sub>1 = x"
  shows "class.order generalizes strictly_generalizes"
proof -

  interpret preorder generalizes strictly_generalizes
    using generalizes_preorder .

  show ?thesis
    using generalizes_antisym_if assms
    by unfold_locales iprover
qed


subsection \<open>Substituting on Ground Expressions\<close>

lemma subst_ident_if_ground [simp]: "is_ground x \<Longrightarrow> x \<cdot> \<sigma> = x"
  using all_subst_ident_if_ground
  by simp

lemma subst_set_ident_if_ground [simp]: "is_ground_set X \<Longrightarrow> subst_set X \<sigma> = X"
  unfolding is_ground_set_def subst_set_def by simp


subsection \<open>Instances of Ground Expressions\<close>

lemma instances_ident_if_ground [simp]: "is_ground x \<Longrightarrow> instances x = {x}"
  unfolding instances_def generalizes_def by simp

lemma instances_set_ident_if_ground [simp]: "is_ground_set X \<Longrightarrow> instances_set X = X"
  unfolding instances_set_def is_ground_set_def by simp

lemma ground_instances_ident_if_ground [simp]: "is_ground x \<Longrightarrow> ground_instances x = {x}"
  unfolding ground_instances_def by auto

lemma ground_instances_set_ident_if_ground [simp]: "is_ground_set X \<Longrightarrow> ground_instances_set X = X"
  unfolding is_ground_set_def ground_instances_set_eq_Union_ground_instances by simp


subsection \<open>Unifier of Ground Expressions\<close>

lemma ground_eq_ground_if_unifiable:
  assumes "is_unifier \<upsilon> {t\<^sub>1, t\<^sub>2}" "is_ground t\<^sub>1" "is_ground t\<^sub>2"
  shows "t\<^sub>1 = t\<^sub>2"
  using assms
  by (simp add: card_Suc_eq is_unifier_def le_Suc_eq subst_set_def)

corollary ground_eq_ground_if_mgu:
  assumes "is_mgu \<mu> {{t\<^sub>1, t\<^sub>2}}" "is_ground t\<^sub>1" "is_ground t\<^sub>2"
  shows "t\<^sub>1 = t\<^sub>2"
  using assms ground_eq_ground_if_unifiable
  unfolding is_mgu_def is_unifier_set_insert
  by blast

corollary ground_eq_ground_if_imgu:
  assumes "is_imgu \<mu> {{t\<^sub>1, t\<^sub>2}}" "is_ground t\<^sub>1" "is_ground t\<^sub>2"
  shows "t\<^sub>1 = t\<^sub>2"
  using assms ground_eq_ground_if_unifiable
  unfolding is_imgu_def is_unifier_set_insert
  by blast

lemma ball_eq_constant_if_unifier:
  assumes "x \<in> X" "is_unifier \<upsilon> X" "is_ground_set X"
  shows "\<forall>y \<in> X. y = x"
  using assms
  by (simp add: is_ground_set_def is_unifier_iff)

lemma is_mgu_unifies:
  assumes "is_mgu \<mu> XX"
  shows "\<forall>X \<in> XX. \<forall>t \<in> X. \<forall>t' \<in> X. t \<cdot> \<mu> = t' \<cdot> \<mu>"
  using assms is_unifier_iff
  unfolding is_mgu_def is_unifier_set_def
  by blast

corollary is_mgu_unifies_pair:
  assumes "is_mgu \<mu> {{t, t'}}"
  shows "t \<cdot> \<mu> = t' \<cdot> \<mu>"
  using is_mgu_unifies[OF assms]
  by (meson insert_iff)

lemmas subst_mgu_eq_subst_mgu = is_mgu_unifies_pair

lemma is_imgu_unifies:
  assumes "is_imgu \<mu> XX"
  shows "\<forall>X \<in> XX. \<forall>t \<in> X. \<forall>t' \<in> X. t \<cdot> \<mu> = t' \<cdot> \<mu>"
  using assms is_unifier_iff
  unfolding is_imgu_def is_unifier_set_def
  by blast

corollary is_imgu_unifies_pair:
  assumes "is_imgu \<mu> {{t, t'}}"
  shows "t \<cdot> \<mu> = t' \<cdot> \<mu>"
  using is_imgu_unifies[OF assms]
  by (metis insertCI)

lemmas subst_imgu_eq_subst_imgu = is_imgu_unifies_pair


subsection \<open>Ground Substitutions\<close>

lemma is_ground_subst_comp_left: "is_ground_subst \<sigma> \<Longrightarrow> is_ground_subst (\<sigma> \<odot> \<tau>)"
  by (simp add: is_ground_subst_def)

lemma is_ground_subst_comp_right: "is_ground_subst \<tau> \<Longrightarrow> is_ground_subst (\<sigma> \<odot> \<tau>)"
  by (simp add: is_ground_subst_def)

lemma is_ground_subst_is_ground:
  assumes "is_ground_subst \<gamma>"
  shows "is_ground (t \<cdot> \<gamma>)"
  using assms is_ground_subst_def
  by blast


subsection \<open>IMGU is Idempotent and an MGU\<close>

lemma is_imgu_iff_is_idem_and_is_mgu: "is_imgu \<mu> XX \<longleftrightarrow> is_idem \<mu> \<and> is_mgu \<mu> XX"
  by (auto simp: is_imgu_def is_idem_def is_mgu_def simp flip: assoc)


subsection \<open>IMGU can be used before unification\<close>

lemma subst_imgu_subst_unifier:
  assumes unif: "is_unifier \<upsilon> X" and imgu: "is_imgu \<mu> {X}" and "x \<in> X"
  shows "x \<cdot> \<mu> \<cdot> \<upsilon> = x \<cdot> \<upsilon>"
proof -

  have "x \<cdot> \<mu> \<cdot> \<upsilon> = x \<cdot> \<mu> \<odot> \<upsilon>"
    by simp

  also have "\<dots> = x \<cdot> \<upsilon>"
    using imgu unif
    by (simp add: is_imgu_def is_unifier_set_def)

  finally show ?thesis .
qed


subsection \<open>Unifiers of Substituted Sets\<close>

lemma is_unifier_subst_set: "is_unifier \<upsilon> (subst_set X \<sigma>) \<longleftrightarrow> is_unifier (\<sigma> \<odot> \<upsilon>) X"
  unfolding is_unifier_iff subst_set_def
  by simp

lemma is_unifier_set_subst_set:
  "is_unifier_set \<upsilon> ((\<lambda>X. subst_set X \<sigma>) ` XX) \<longleftrightarrow> is_unifier_set (\<sigma> \<odot> \<upsilon>) XX"
  unfolding is_unifier_set_def
  by (simp add: is_unifier_subst_set)


subsection \<open>Groundings Idempotence\<close>

lemma image_ground_instances_ground_instances:
  "ground_instances ` ground_instances x = (\<lambda>x. {x}) ` ground_instances x"
  using image_cong ground_instances_ident_if_ground ground_instances_def
  by simp

lemma grounding_of_set_grounding_of_set_idem [simp]:
  "ground_instances_set (ground_instances_set X) = ground_instances_set X"
  unfolding
    ground_instances_set_eq_Union_ground_instances UN_UN_flatten
    image_ground_instances_ground_instances
  by simp


subsection \<open>Instances of Substitution\<close>

lemma instances_subst:
  "instances (x \<cdot> \<sigma>) \<subseteq> instances x"
proof (rule subsetI)
  fix x\<^sub>\<sigma> assume "x\<^sub>\<sigma> \<in> instances (x \<cdot> \<sigma>)"

  then show "x\<^sub>\<sigma> \<in> instances x"
    by (metis CollectD CollectI generalizes_def instances_def subst_comp_subst)
qed

lemma instances_set_subst_set:
  "instances_set (subst_set X \<sigma>) \<subseteq> instances_set X"
  unfolding instances_set_def subst_set_def
  using instances_subst
  by auto

lemma ground_instances_subst:
  "ground_instances (x \<cdot> \<sigma>) \<subseteq> ground_instances x"
  unfolding ground_instances_def
  using instances_subst
  by auto

lemma ground_instances_set_subst_set:
  "ground_instances_set (subst_set X \<sigma>) \<subseteq> ground_instances_set X"
  unfolding ground_instances_set_def
  using instances_set_subst_set
  by auto


subsection \<open>Instances of Renamed Expressions\<close>

lemma instances_subst_ident_if_renaming [simp]:
  "is_renaming \<rho> \<Longrightarrow> instances (x \<cdot> \<rho>) = instances x"
  by (metis instances_subst is_renaming_def subset_antisym subst_comp_subst subst_id_subst)

lemma instances_set_subst_set_ident_if_renaming [simp]:
  "is_renaming \<rho> \<Longrightarrow> instances_set (subst_set X \<rho>) = instances_set X"
  by (simp add: instances_set_def subst_set_def)

lemma ground_instances_subst_ident_if_renaming [simp]:
  "is_renaming \<rho> \<Longrightarrow> ground_instances (x \<cdot> \<rho>) = ground_instances x"
  by (simp add: ground_instances_def)

lemma ground_instances_set_subst_set_ident_if_renaming [simp]:
  "is_renaming \<rho> \<Longrightarrow> ground_instances_set (subst_set X \<rho>) = ground_instances_set X"
  by (simp add: ground_instances_set_def)

abbreviation subst_option :: "'x option \<Rightarrow> 's \<Rightarrow> 'x option" where
  "subst_option e \<sigma> \<equiv> map_option (\<lambda>e. e \<cdot> \<sigma>) e"

end


subsection \<open>Properties of abstract substitutions\<close>

locale exists_imgu = abstract_substitution +
  assumes "\<And>\<upsilon> e e'. exists_nonground \<Longrightarrow> e \<cdot> \<upsilon> = e' \<cdot> \<upsilon> \<Longrightarrow> \<exists>\<mu>. is_imgu \<mu> {{e, e'}}"
begin

lemma exists_imgu:
  assumes "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
  shows "\<exists>\<mu>. is_imgu \<mu> {{e, e'}}"
proof (cases exists_nonground)
  case True

  then show ?thesis
    by (metis assms exists_imgu_axioms exists_imgu_axioms_def exists_imgu_def)
next
  case False

  then have "e = e'"
    using assms
    by simp

  then show ?thesis
    by (metis insert_absorb2 is_imgu_id_subst_empty is_imgu_insert_singleton)
qed

lemma obtains_imgu:
  assumes "e \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
  obtains \<mu> where "is_imgu \<mu> {{e, e'}}"
  using exists_imgu[OF assms]
  by metis

lemma exists_imgu_set:
  assumes
    finite_E: "finite E" and
    unifier: "is_unifier \<upsilon> E"
  shows "\<exists>\<mu>. is_imgu \<mu> {E}"
  using finite_E
proof (cases E)
  case emptyI

  then show ?thesis
    using is_imgu_id_subst
    by blast
next
  case (insertI E' e)

  then have "E \<noteq> {}"
    by simp

  with finite_E show ?thesis
    using unifier
  proof (induction E rule: finite_ne_induct)
    case (singleton e)

    then show ?case
      using is_imgu_id_subst_empty is_imgu_insert_singleton
      by blast
  next
    case (insert e E')

    then obtain \<mu> where \<mu>: "is_imgu \<mu> {E'}"
      by (meson finite_insert is_unifier_subset subset_insertI)

    then have "card (subst_set E' \<mu>) = 1"
      by (simp add: is_imgu_def is_unifier_def subst_set_def insert is_unifier_set_insert le_Suc_eq)

    then obtain e' where E'_\<mu>: "subst_set E' \<mu> = {e'}"
      using card_1_singletonE
      by blast

    then have e': "e \<in> E' \<Longrightarrow> e \<cdot> \<mu> = e'" for e
      unfolding subst_set_def
      by auto

    have \<mu>_absorbs_\<tau>: "e \<cdot> \<mu> \<cdot> \<upsilon> =  e \<cdot> \<upsilon>" for e
        using \<mu> insert.prems insert.hyps(1)
        unfolding is_imgu_def is_unifier_set_def
        by (metis is_unifier_subset comp_subst.action_compatibility
             singletonD subset_insertI)

    obtain \<mu>' where \<mu>': "is_imgu \<mu>' {{e \<cdot> \<mu>, e'}}"
    proof (rule obtains_imgu)

      obtain e'' where "e'' \<in> E'"
        using insert.hyps(2)
        by auto

      moreover then have e': "e' = e'' \<cdot> \<mu>"
        using e'
        by presburger

      ultimately show "e \<cdot> \<mu> \<cdot> \<upsilon> = e' \<cdot> \<upsilon>"
        using \<mu>_absorbs_\<tau>
        by (metis insert.prems insertCI is_unifier_iff)
    qed

    define \<mu>'' where "\<mu>'' = \<mu> \<odot> \<mu>'"

    show ?case
    proof (rule exI)

      show "is_imgu \<mu>'' {insert e E'}"
      proof (unfold is_imgu_def, intro conjI allI impI)

        show "is_unifier_set \<mu>'' {insert e E'}"
          using \<mu>'
          unfolding \<mu>''_def
          by (simp add: e' is_unifier_iff is_unifier_set_insert subst_imgu_eq_subst_imgu)
      next
        fix \<tau>
        assume "is_unifier_set \<tau> {insert e E'}"

        moreover then have "is_unifier_set \<tau> {{e \<cdot> \<mu>, e'}}"
          using \<mu>
          unfolding is_imgu_def is_unifier_set_insert
          by (metis E'_\<mu> is_unifier_def is_unifier_subset subst_set_insert empty_iff insertCI
              subset_insertI subst_set_comp_subst)

        ultimately show "\<mu>'' \<odot> \<tau> = \<tau>"
          using \<mu> \<mu>'
          unfolding \<mu>''_def is_imgu_def is_unifier_set_insert
          by (metis is_unifier_subset assoc subset_insertI)
      qed
    qed
  qed
qed

lemma exists_imgu_sets:
  assumes
    finite_EE: "finite EE" and
    finite_E: "\<forall>E \<in> EE. finite E" and
    unifier: "is_unifier_set \<upsilon> EE"
  shows "\<exists>\<mu>. is_imgu \<mu> EE"
using finite_EE finite_E unifier
proof (induction EE rule: finite_induct)
  case empty

  then show ?case
    by (metis is_imgu_id_subst_empty)
next
  case (insert E EE)

  obtain \<mu> where \<mu>: "is_imgu \<mu> EE"
    using insert.IH insert.prems is_unifier_set_insert
    by force

  let ?E_\<mu> = "subst_set E \<mu>"

  obtain \<mu>' where \<mu>': "is_imgu \<mu>' {?E_\<mu>}"
  proof -

    have "finite ?E_\<mu>"
      unfolding subst_set_def
      using insert.prems(1)
      by simp

    moreover have "\<mu> \<odot> \<upsilon> = \<upsilon>"
      using \<mu> insert.prems(2)
      unfolding is_imgu_def is_unifier_set_def
      by blast

    then have "is_unifier \<upsilon> ?E_\<mu>"
      using insert.prems(2)
      unfolding is_unifier_set_def is_unifier_iff subst_set_def
      by (smt (verit, ccfv_threshold) comp_subst.action_compatibility image_iff
          insertCI)

    ultimately show ?thesis
      using that exists_imgu_set
      by blast
  qed

  define \<mu>'' where "\<mu>'' = \<mu> \<odot> \<mu>'"

  show ?case
  proof (unfold is_imgu_def, intro exI conjI allI impI)

    show "is_unifier_set \<mu>'' (insert E EE)"
      using \<mu> \<mu>' insert.prems(1)
      unfolding \<mu>''_def is_imgu_def is_unifier_iff is_unifier_set_def
      by (metis comp_subst.action_compatibility insert_absorb insert_iff
          subst_set_insert)
  next
    fix \<tau>
    assume "is_unifier_set \<tau> (insert E EE)"

    then show "\<mu>'' \<odot> \<tau> = \<tau>"
      using \<mu> \<mu>'
      unfolding \<mu>''_def is_imgu_def is_unifier_set_insert is_unifier_def
      by (metis subst_set_empty assoc is_unifier_set_empty subst_set_comp_subst)
  qed
qed

end

locale exists_ground_subst = abstract_substitution +
  assumes exists_ground_subst: "\<exists>\<gamma>. is_ground_subst \<gamma>"
begin

lemma obtain_ground_subst:
  obtains \<gamma> where "is_ground_subst \<gamma>"
  using exists_ground_subst
  by metis

lemma ground_subst_extension:
  assumes "is_ground (e \<cdot> \<gamma>)"
  obtains \<gamma>'
  where "e \<cdot> \<gamma> = e \<cdot> \<gamma>'" and "is_ground_subst \<gamma>'"
  using obtain_ground_subst assms
  by (metis all_subst_ident_if_ground is_ground_subst_comp_right subst_comp_subst)

end

locale exists_ground = abstract_substitution +
  assumes exists_ground: "\<exists>e. is_ground e"

locale generic_abstract_substitution_view =
  abstract_substitution where is_ground = is_ground +
  view: arrow_view where
    id = id_subst and id' = id_subst and to_arrow = id_subst and from_arrow = id_subst and
    comp = comp_subst and comp' = comp_subst and comp_to_from = comp_subst and
    comp_from_to = comp_subst and comp_a_to = comp_subst and
    comp_to_b = comp_subst and comp_b_from = comp_subst and comp_from_a = comp_subst and
    "apply" = subst and apply_to = subst_to_view and apply_from = subst_from_view and
    apply' = view_subst and to = to_view and "from" = from_view
  for
    is_ground :: "'exprs \<Rightarrow> bool" and
    to_view :: "'exprs \<Rightarrow> 'expr" and
    from_view :: "'expr \<Rightarrow> 'exprs" and
    view_subst (infixl \<open>\<cdot>\<^sub>V\<close> 69) and
    subst_to_view subst_from_view +
  fixes view_is_ground
  assumes
    view_is_ground_eq: "\<And>e. view_is_ground e \<longleftrightarrow> is_ground (from_view e)"
begin

lemma view_subst_eq: "e \<cdot>\<^sub>V \<sigma> = to_view (from_view e \<cdot> \<sigma>)"
  using
    view.apply_comp_a_to_if view.apply_comp_from_to view.from_arrow_eq view.from_is_viewable
    view.to_arrow_eq left_neutral right_neutral
  by metis

lemma is_viewable_subst:
  assumes "is_viewable e"
  shows "is_viewable (e \<cdot> \<sigma>)"
  using
    assms view.apply_comp_to_from_if view.from_arrow_eq view.from_is_viewable right_neutral
  by metis

lemma from_view_to_view_subst: "from_view (to_view (from_view e \<cdot> \<sigma>)) = from_view e \<cdot> \<sigma>"
  using view.from_to is_viewable_subst view.from_is_viewable
  by blast

sublocale view: abstract_substitution where
  is_ground = view_is_ground and subst = view_subst
  using is_viewable_subst view_subst_eq view_is_ground_eq
  by unfold_locales simp_all

lemma exists_nonground_if_exists_nonground_view [intro]:
  "view.exists_nonground \<Longrightarrow> exists_nonground"
  unfolding view_is_ground_eq
  by fastforce

lemma is_ground_from_view:
  assumes "view_is_ground e"
  shows "is_ground (from_view e)"
  using assms
  unfolding view_is_ground_eq .

end

text \<open>The canonical view: its conversions are the view functions composed with the substitution.
  The assumptions are unnamed, their names belong to the facts of
  @{locale generic_abstract_substitution_view}.\<close>

locale abstract_substitution_view =
  abstract_substitution where is_ground = is_ground +
  view: view where to = to_view and "from" = from_view
  for
    is_ground :: "'exprs \<Rightarrow> bool" and
    to_view :: "'exprs \<Rightarrow> 'expr" and
    from_view :: "'expr \<Rightarrow> 'exprs" +
  fixes view_subst (infixl \<open>\<cdot>\<^sub>V\<close> 69) and view_is_ground
  assumes
    "\<And>e \<sigma>. e \<cdot>\<^sub>V \<sigma> = to_view (from_view e \<cdot> \<sigma>)"
    "\<And>e. view_is_ground e \<longleftrightarrow> is_ground (from_view e)"
    "\<And>e \<sigma>. is_viewable e \<Longrightarrow> is_viewable (e \<cdot> \<sigma>)"
begin

abbreviation (input) subst_to_view where
  "subst_to_view e \<sigma> \<equiv> to_view (e \<cdot> \<sigma>)"

abbreviation (input) subst_from_view where
  "subst_from_view e \<sigma> \<equiv> from_view e \<cdot> \<sigma>"

sublocale generic_abstract_substitution_view where
  subst_to_view = subst_to_view and subst_from_view = subst_from_view
  using abstract_substitution_view_axioms
  unfolding abstract_substitution_view_def abstract_substitution_view_axioms_def
  by unfold_locales auto

end

locale generic_grounding =
  abstract_substitution where is_ground = is_ground +
  arrow_view where
    id = id_subst and id' = id_subst and to_arrow = id_subst and from_arrow = id_subst and
    comp = comp_subst and comp' = comp_subst and
    comp_to_from = comp_subst and comp_from_to = comp_subst and comp_a_to = comp_subst and
    comp_to_b = comp_subst and comp_b_from = comp_subst and comp_from_a = comp_subst and
    "apply" = subst and apply_to = subst_to_ground and apply_from = subst_from_ground and
    apply' = ground_subst and to = to_ground and "from" = from_ground and is_viewable = is_ground
  for
    is_ground :: "'expr \<Rightarrow> bool" and
    to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G" and
    from_ground :: "'expr\<^sub>G \<Rightarrow> 'expr" and
    subst_to_ground subst_from_ground ground_subst
begin

text \<open>The substitutions act trivially on the ground expressions.\<close>

lemma ground_subst_ident [simp]: "ground_subst e\<^sub>G \<sigma> = e\<^sub>G"
  using
    apply_comp_from_to apply_comp_from_a apply_comp_a_to_if from_arrow_eq to_arrow_eq
    from_is_viewable to_from all_subst_ident_if_ground left_neutral right_neutral
  by metis

lemma ground_subst_eq_const: "ground_subst = const"
  by force

definition grounded_instances :: "'expr \<Rightarrow> 'expr\<^sub>G set" where
  "grounded_instances e = { to_ground (e \<cdot> \<gamma>) | \<gamma>. is_ground (e \<cdot> \<gamma>) }"

lemma grounded_instances_eq_ground_instances:
  "grounded_instances e = to_ground ` ground_instances e"
  unfolding grounded_instances_def ground_instances_def generalizes_def instances_def
  by blast

sublocale exists_ground
  using exists_viewable
  by unfold_locales simp

end

locale grounding =
  abstract_substitution where is_ground = is_ground +
  view where to = to_ground and "from" = from_ground and is_viewable = is_ground
  for
    is_ground :: "'expr \<Rightarrow> bool" and
    to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G" and
    from_ground :: "'expr\<^sub>G \<Rightarrow> 'expr"
begin

abbreviation (input) subst_to_ground where
  "subst_to_ground e \<sigma> \<equiv> to_ground (e \<cdot> \<sigma>)"

abbreviation (input) subst_from_ground where
  "subst_from_ground e _ \<equiv> from_ground e"

sublocale generic_grounding where
  subst_to_ground = subst_to_ground and subst_from_ground = subst_from_ground and
  ground_subst = const
  by unfold_locales auto

end

locale_ext generic_abstract_substitution_grounding_view =
  generic_grounding +
  generic_abstract_substitution_view +
  view.ground: arrow_view where
    "apply" = view_subst and apply_to = view_subst_to_ground and
    apply_from = view_subst_from_ground and apply' = ground_view_subst and to = view_to_ground and
    "from" = view_from_ground and is_viewable = view_is_ground
  for
    view_subst_to_ground view_subst_from_ground view_to_ground view_from_ground ground_view_subst
  via arrow_view \<mapsto> arrow_view
begin

sublocale_ext view_conversion where
  to = to_view and "from" = from_view and is_convertible' = "\<lambda>e\<^sub>G. is_viewable (from_ground e\<^sub>G)"
  via view \<mapsto> view': view, view.ground: view \<mapsto> conversion: view
  by unfold_locales (auto simp: view_is_ground_eq)

abbreviation to_view\<^sub>G where
  "to_view\<^sub>G \<equiv> convert_to'"

lemmas to_view\<^sub>G_def = convert_to'_def

abbreviation from_view\<^sub>G where
  "from_view\<^sub>G \<equiv> convert_from'"

lemmas from_view\<^sub>G_def = convert_from'_def

sublocale_ext view: generic_grounding
  via view.ground: arrow_view
  by unfold_locales

end

locale abstract_substitution_grounding_view =
  grounding +
  abstract_substitution_view +
  view.ground: view where
    is_viewable = view_is_ground and to = view_to_ground and "from" = view_from_ground
  for view_to_ground view_from_ground
begin

text \<open>The generic view comes first, so that the conversion of the view to the ground expressions
  is registered as \<open>view.ground\<close> and not next to the conversion to the view.\<close>

sublocale_ext generic_abstract_substitution_grounding_view where
  view_subst_to_ground = "\<lambda>e \<sigma>. view_to_ground (e \<cdot>\<^sub>V \<sigma>)" and
  view_subst_from_ground = "\<lambda>e _. view_from_ground e" and ground_view_subst = const
  via generic_grounding, generic_abstract_substitution_view
  by unfold_locales auto

sublocale_ext view: grounding
  via view: generic_grounding
  by unfold_locales

end

text \<open>Grounding commutes with a view: grounding the view of an expression is the view of grounding
  the expression.\<close>

locale view_grounding =
  fixes
    "from" :: "'e \<Rightarrow> 'es" and
    to_ground :: "'es \<Rightarrow> 'es\<^sub>G" and
    view_to_ground :: "'e \<Rightarrow> 'e\<^sub>G" and
    ground_from :: "'e\<^sub>G \<Rightarrow> 'es\<^sub>G"
  assumes from_view_to_ground [simp]: "\<And>e. ground_from (view_to_ground e) = to_ground (from e)"

locale all_ground =
  abstract_substitution +
  assumes all_ground: "\<And>e. is_ground e"
begin

sublocale ground.view: view where to = id and "from" = id and is_viewable = "\<lambda>b. is_ground (from b)"
  for "from" :: "'expr \<Rightarrow> _"
  by unfold_locales (auto simp: all_ground)

lemma subst_ground: "t \<cdot> \<sigma> = t"
  using all_ground
  by (rule subst_ident_if_ground)

lemma not_exists_nonground: "\<not> exists_nonground"
  using all_ground
  by blast

lemma is_unifier_iff_all_ground: "is_unifier \<sigma> X \<longleftrightarrow> (\<forall>x \<in> X. \<forall>y \<in> X. x = y)"
  unfolding is_unifier_iff subst_ground ..

lemma is_imgu_two_iff_all_ground: "is_imgu \<mu> {{e, e'}} \<longleftrightarrow> e = e' \<and> \<mu> = id_subst"
  unfolding is_imgu_two_iff subst_ground
  by (auto dest: spec[of _ id_subst])

end

text \<open>Constant actions are substitutions on expressions that are all ground, e.g.\ the substitution
  of types without type variables. This is a witness rather than a sublocale of
  \<^locale>\<open>abstract_substitution_monoid\<close>: as a sublocale it would add an instance with its own
  expression type to every monoid instance, its facts would land under the qualifier of whichever
  path reaches the monoid first, and it would influence performance.\<close>

lemma const_abstract_substitution [locale_witness]:
  assumes "abstract_substitution_monoid comp_subst id_subst"
  shows "abstract_substitution comp_subst id_subst const (const True)"
proof -

  interpret abstract_substitution_monoid comp_subst id_subst
    using assms .

  show ?thesis
    by unfold_locales auto
qed

locale based_abstract_substitution =
  abstract_substitution where
    is_ground = is_ground and id_subst = "id_subst :: 'subst" +
  base: abstract_substitution where
    subst = base_subst and is_ground = base_is_ground
  for
    is_ground :: "'expr \<Rightarrow> bool" and
    base_subst :: "'base \<Rightarrow> 'subst \<Rightarrow> 'base" (infixl \<open>\<cdot>b\<close> 69) and
    base_is_ground :: "'base \<Rightarrow> bool" +
  assumes
    base_exists_nonground_iff_exists_nonground: "base.exists_nonground \<longleftrightarrow> exists_nonground"
begin

lemma lift_base_exists_nonground:
  assumes "P base.exists_nonground"
  shows "P exists_nonground"
  using assms
  unfolding base_exists_nonground_iff_exists_nonground .

end

locale abstract_substitution_operation =
  left: abstract_substitution where subst = left_subst and is_ground = left_is_ground +
  abstract_substitution where subst = subst
  for
    left_subst :: "'a \<Rightarrow> 'subst \<Rightarrow> 'a" and
    left_is_ground :: "'a \<Rightarrow> bool" and
    subst :: "'b \<Rightarrow> 'subst \<Rightarrow> 'b" +
  fixes operation :: "'a \<Rightarrow> 'b \<Rightarrow> 'b"
  assumes
    subst_operation [simp]:
      "\<And>a b \<sigma>. subst (operation a b) \<sigma> = operation (left_subst a \<sigma>) (subst b \<sigma>)"

locale grounding_operation =
  grounding where to_ground = to_ground +
  left: view where
    to = left_to_ground and "from" = left_from_ground and is_viewable = left_is_ground
  for
    to_ground :: "'b \<Rightarrow> 'b\<^sub>G" and
    left_to_ground :: "'a \<Rightarrow> 'a\<^sub>G" and
    left_from_ground :: "'a\<^sub>G \<Rightarrow> 'a" and
    left_is_ground :: "'a \<Rightarrow> bool" +
  fixes
    operation :: "'a \<Rightarrow> 'b \<Rightarrow> 'b" and
    ground_operation :: "'a\<^sub>G \<Rightarrow> 'b\<^sub>G \<Rightarrow> 'b\<^sub>G"
  assumes
    to_ground_operation [simp]:
      "\<And>a b. to_ground (operation a b) = ground_operation (left_to_ground a) (to_ground b)" and
    is_ground_operation [simp]:
      "\<And>a b. is_ground (operation a b) \<longleftrightarrow> left_is_ground a \<and> is_ground b"
begin

lemma from_ground_operation [simp]:
  "from_ground (ground_operation a b) = operation (left_from_ground a) (from_ground b)"
  by (metis from_is_viewable from_to is_ground_operation left.from_is_viewable left.to_from
      to_from to_ground_operation)

end

text \<open>A homomorphism of substitutions maps the expressions of one abstract substitution to those of
  another one, along a map of the substitutions. It commutes with the substitutions and keeps
  groundness; it need not keep the identity and the composition of the substitutions.\<close>

locale abstract_substitution_homomorphism =
  abstract_substitution where
    comp_subst = comp_subst and id_subst = id_subst and subst = subst and is_ground = is_ground +
  target: abstract_substitution where
    comp_subst = comp_subst' and id_subst = id_subst' and subst = subst' and
    is_ground = is_ground' +
  right_action_homomorphism where
    action = subst and action' = subst' and embed = embed and monoid_embed = subst_embed
  for
    comp_subst :: "'subst \<Rightarrow> 'subst \<Rightarrow> 'subst" (infixl \<open>\<odot>\<close> 70) and
    id_subst :: 'subst and
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    is_ground :: "'expr \<Rightarrow> bool" and
    comp_subst' :: "'subst' \<Rightarrow> 'subst' \<Rightarrow> 'subst'" and
    id_subst' :: 'subst' and
    subst' :: "'expr' \<Rightarrow> 'subst' \<Rightarrow> 'expr'" and
    is_ground' :: "'expr' \<Rightarrow> bool" and
    embed :: "'expr \<Rightarrow> 'expr'" and
    subst_embed :: "'subst \<Rightarrow> 'subst'" +
  assumes is_ground_embed: "\<And>e. is_ground' (embed e) \<longleftrightarrow> is_ground e"
begin

lemmas embed_subst = embed_action

lemma target_exists_nonground:
  assumes exists_nonground
  shows target.exists_nonground
  using assms is_ground_embed
  by blast

end

end
