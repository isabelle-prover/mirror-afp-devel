theory Monoid_Action
  imports Monoid_Action_Notation
begin

text \<open>Functions act on their arguments by application and compose from left to right, and a map
  that takes the function first is turned into one that takes the container first. These are the
  encodings of function arrows as monoid actions.\<close>

abbreviation (input) fcomp (infixl \<open>\<circ>>\<close> 60) where
  "f \<circ>> g \<equiv> g \<circ> f"

abbreviation (input) fun_apply where
  "fun_apply a f \<equiv> f a"

abbreviation (input) fun_map where
  "\<And>map. fun_map map b f \<equiv> map f b"


section \<open>General Results on Groups\<close>

lemma (in monoid) right_inverse_idem:
  fixes inv
  assumes right_inverse:  "\<And>a. a \<^bold>* inv a = \<^bold>1"
  shows "\<And>a. inv (inv a) = a"
    by (metis assoc right_inverse right_neutral)

lemma (in monoid) left_inverse_if_right_inverse:
  fixes inv
  assumes
    right_inverse:  "\<And>a. a \<^bold>* inv a = \<^bold>1"
  shows "inv a \<^bold>* a = \<^bold>1"
  by (metis right_inverse_idem right_inverse)

lemma (in monoid) group_wrt_right_inverse:
  fixes inv
  assumes right_inverse:  "\<And>a. a \<^bold>* inv a = \<^bold>1"
  shows "group (\<^bold>*) \<^bold>1 inv"
proof unfold_locales

  show "\<And>a. \<^bold>1 \<^bold>* a = a"
    by simp
next

  show "\<And>a. inv a \<^bold>* a = \<^bold>1"
    by (metis left_inverse_if_right_inverse right_inverse)
qed


section \<open>Monoid\<close>

definition (in monoid) is_left_invertible where
  "is_left_invertible a \<longleftrightarrow> (\<exists>a_inv. a_inv \<^bold>* a = \<^bold>1)"

definition (in monoid) is_right_invertible where
  "is_right_invertible a \<longleftrightarrow> (\<exists>a_inv. a \<^bold>* a_inv = \<^bold>1)"

definition (in monoid) left_inverse where
  "is_left_invertible a \<Longrightarrow> left_inverse a = (SOME a_inv. a_inv \<^bold>* a = \<^bold>1)"

definition (in monoid) right_inverse where
  "is_right_invertible a \<Longrightarrow> right_inverse a = (SOME a_inv. a \<^bold>* a_inv = \<^bold>1)"

lemma (in monoid) comp_left_inverse [simp]:
  "is_left_invertible a \<Longrightarrow> left_inverse a \<^bold>* a = \<^bold>1"
  by (auto simp: is_left_invertible_def left_inverse_def intro: someI_ex)

lemma (in monoid) comp_right_inverse [simp]:
  "is_right_invertible a \<Longrightarrow> a \<^bold>* right_inverse a = \<^bold>1"
  by (auto simp: is_right_invertible_def right_inverse_def intro: someI_ex)

lemma (in monoid) neutral_is_left_invertible [simp]:
  "is_left_invertible \<^bold>1"
  by (simp add: is_left_invertible_def)

lemma (in monoid) neutral_is_right_invertible [simp]:
  "is_right_invertible \<^bold>1"
  by (simp add: is_right_invertible_def)


section \<open>Semigroup Action\<close>

text \<open>We define both left and right semigroup actions. Left semigroup actions seem to be prevalent
  in algebra, but right semigroup actions directly uses the usual notation of
  term/atom/literal/clause substitution.\<close>

locale left_semigroup_action = semigroup +
  fixes action :: "'a \<Rightarrow> 'b \<Rightarrow> 'b" (infixr \<open>\<cdot>\<close> 69)
  assumes action_compatibility: "\<And>a b x. a \<^bold>* b \<cdot> x = a \<cdot> b \<cdot> x"

text \<open>The compatibility of a right action with a composition, without the laws of the composition.\<close>

locale right_compatible_action =
  fixes
    f :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" (infixl \<open>\<^bold>*\<close> 70) and
    action :: "'b \<Rightarrow> 'a \<Rightarrow> 'b" (infixl \<open>\<cdot>\<close> 69)
  assumes action_compatibility: "\<And>x a b. x \<cdot> a \<^bold>* b = x \<cdot> a \<cdot> b"

locale right_semigroup_action = semigroup + right_compatible_action

lemma (in right_semigroup_action) lifting_semigroup_action_to_set:
  "right_semigroup_action (\<^bold>*) (\<lambda>X a. (\<lambda>x. action x a) ` X)"
proof unfold_locales

  show "\<And>x a b. (\<lambda>x. x \<cdot> a \<^bold>* b) ` x = (\<lambda>x. x \<cdot> b) ` (\<lambda>x. x \<cdot> a) ` x"
    by (simp add: image_comp action_compatibility)
qed

lemma (in right_semigroup_action) lifting_semigroup_action_to_list:
  "right_semigroup_action (\<^bold>*) (\<lambda>xs a. map (\<lambda>x. action x a) xs)"
proof unfold_locales

  show "\<And>x a b. map (\<lambda>x. x \<cdot> a \<^bold>* b) x = map (\<lambda>x. x \<cdot> b) (map (\<lambda>x. x \<cdot> a) x)"
    by (simp add: image_comp action_compatibility)
qed


section \<open>Monoid Action\<close>

locale left_monoid_action = monoid + left_semigroup_action +
  assumes action_neutral [simp]: "\<And>x. \<^bold>1 \<cdot> x = x"

text \<open>The laws of a right monoid action without the monoid: a composition that acts faithfully under
  these laws is a monoid, see \<open>faithful_right_action\<close>.\<close>

locale right_unital_action =
  right_compatible_action +
  fixes z :: 'a (\<open>\<^bold>1\<close>)
  assumes action_neutral [simp]: "\<And>x. x \<cdot> \<^bold>1 = x"

locale right_monoid_action = monoid + right_unital_action

text \<open>The functions form a monoid that acts on their arguments.\<close>

global_interpretation fun_action: right_monoid_action "(\<circ>>)" id fun_apply
  by unfold_locales auto

lemma (in right_monoid_action) lifting_monoid_action_to_set:
  "right_monoid_action (\<^bold>*) \<^bold>1 (\<lambda>X a. (\<lambda>x. action x a) ` X)"
  by unfold_locales (simp_all add: image_comp action_compatibility)

lemma (in right_monoid_action) lifting_monoid_action_to_list:
  "right_monoid_action (\<^bold>*) \<^bold>1 (\<lambda>xs a. map (\<lambda>x. action x a) xs)"
  by unfold_locales (simp_all add: action_compatibility)

lemma (in right_monoid_action) lifting_monoid_action_to_option:
  "right_monoid_action (\<^bold>*) \<^bold>1 (\<lambda>x a. map_option (\<lambda>x. action x a) x)"
  by
    unfold_locales
    (simp_all add: option.map_ident action_compatibility option.map_comp comp_def)

text \<open>A composition with a unit that acts faithfully is a monoid: its laws are reflected along the
  action.\<close>

locale faithful_right_action =
  right_unital_action +
  assumes action_faithful: "\<And>a b. (\<And>x. x \<cdot> a = x \<cdot> b) \<Longrightarrow> a = b"

sublocale faithful_right_action \<subseteq> right_monoid_action
  by unfold_locales (auto intro!: action_faithful simp: action_compatibility)

locale conditional_right_monoid_action_conversion =
  right_monoid_action comp id "apply" +
  monoid_action': right_monoid_action comp' id' apply'
  for
    comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    id :: 'f and
    "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    comp' :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    id' :: 'g and
    apply' :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" +
  fixes
    apply_to :: "'a \<Rightarrow> 'to \<Rightarrow> 'b" and
    apply_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    comp_to_from :: "'to \<Rightarrow> 'from \<Rightarrow> 'f" and
    comp_from_to :: "'from \<Rightarrow> 'to \<Rightarrow> 'g" and
    comp_a_to :: "'f \<Rightarrow> 'to \<Rightarrow> 'to" and
    comp_to_b :: "'to \<Rightarrow> 'g \<Rightarrow> 'to" and
    comp_b_from :: "'g \<Rightarrow> 'from \<Rightarrow> 'from" and
    comp_from_a :: "'from \<Rightarrow> 'f \<Rightarrow> 'from" and
    is_convertible :: "'a \<Rightarrow> bool"
  assumes
    apply_comp_to_from_if:
      "\<And>x t f. is_convertible x \<Longrightarrow> apply x (comp_to_from t f) = apply_from (apply_to x t) f" and
    apply_comp_from_to:
      "\<And>y f t. apply' y (comp_from_to f t) = apply_to (apply_from y f) t" and
    apply_comp_a_to_if:
      "\<And>x e t. is_convertible x \<Longrightarrow> apply_to x (comp_a_to e t) = apply_to (apply x e) t" and
    apply_comp_to_b_if:
      "\<And>x t e. is_convertible x \<Longrightarrow> apply_to x (comp_to_b t e) = apply' (apply_to x t) e" and
    apply_comp_b_from:
      "\<And>y e f. apply_from y (comp_b_from e f) = apply_from (apply' y e) f" and
    apply_comp_from_a:
      "\<And>y f e. apply_from y (comp_from_a f e) = apply (apply_from y f) e"

locale right_monoid_action_conversion =
  conditional_right_monoid_action_conversion where is_convertible = "\<lambda>_. True"
begin

lemmas apply_comp_to_from = apply_comp_to_from_if[OF TrueI]
lemmas apply_comp_a_to = apply_comp_a_to_if[OF TrueI]
lemmas apply_comp_to_b = apply_comp_to_b_if[OF TrueI]

text \<open>The conversion laws are not simplification rules: where the compositions of a conversion are
  the composition of the monoid, they overlap with the compatibility laws of the two actions.\<close>

lemmas conversion_laws =
  apply_comp_to_from apply_comp_from_to apply_comp_a_to apply_comp_to_b apply_comp_b_from
  apply_comp_from_a

end


section \<open>Group Action\<close>

locale left_group_action = group + left_monoid_action

locale right_group_action = group + right_monoid_action

end
