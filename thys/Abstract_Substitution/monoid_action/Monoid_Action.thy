theory Monoid_Action
  imports
    Monoid_Action_Notation
    Monoid_Homomorphism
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


section \<open>General Results on Monoids\<close>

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

text \<open>A morphism of right monoid actions maps the elements of one action to those of another one,
  along arrows \<open>t\<close> of its own: composing an arrow with an element of either monoid gives an arrow
  again, and the image of an element along it is the same as along the original arrow after acting
  on the element or on its image. It goes one way; a conversion is a morphism each way. The
  conditional form only speaks of the convertible elements.\<close>

locale conditional_right_monoid_action_morphism =
  right_monoid_action comp id "apply" +
  target: right_monoid_action comp' id' apply'
  for
    comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    id :: 'f and
    "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    comp' :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    id' :: 'g and
    apply' :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" +
  fixes
    apply_to :: "'a \<Rightarrow> 'to \<Rightarrow> 'b" and
    comp_a_to :: "'f \<Rightarrow> 'to \<Rightarrow> 'to" and
    comp_to_b :: "'to \<Rightarrow> 'g \<Rightarrow> 'to" and
    is_convertible :: "'a \<Rightarrow> bool"
  assumes
    apply_comp_a_to_if:
      "\<And>x e t. is_convertible x \<Longrightarrow> apply_to x (comp_a_to e t) = apply_to (apply x e) t" and
    apply_comp_to_b_if:
      "\<And>x t e. is_convertible x \<Longrightarrow> apply_to x (comp_to_b t e) = apply' (apply_to x t) e"

text \<open>A conversion is a morphism each way, with the two round trips.\<close>

locale conditional_right_monoid_action_conversion =
  conditional_right_monoid_action_morphism where
    comp = comp and id = id and "apply" = "apply" and comp' = comp' and id' = id' and
    apply' = apply' +
  "from": conditional_right_monoid_action_morphism where
    comp = comp' and id = id' and "apply" = apply' and comp' = comp and id' = id and
    apply' = "apply" and apply_to = apply_from and comp_a_to = comp_b_from and
    comp_to_b = comp_from_a and is_convertible = "\<lambda>_. True"
  for
    comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    id :: 'f and
    "apply" :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    comp' :: "'g \<Rightarrow> 'g \<Rightarrow> 'g" and
    id' :: 'g and
    apply' :: "'b \<Rightarrow> 'g \<Rightarrow> 'b" and
    apply_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    comp_b_from :: "'g \<Rightarrow> 'from \<Rightarrow> 'from" and
    comp_from_a :: "'from \<Rightarrow> 'f \<Rightarrow> 'from" +
  fixes
    comp_to_from :: "'to \<Rightarrow> 'from \<Rightarrow> 'f" and
    comp_from_to :: "'from \<Rightarrow> 'to \<Rightarrow> 'g"
  assumes
    apply_comp_to_from_if:
      "\<And>x t f. is_convertible x \<Longrightarrow> apply x (comp_to_from t f) = apply_from (apply_to x t) f" and
    apply_comp_from_to:
      "\<And>y f t. apply' y (comp_from_to f t) = apply_to (apply_from y f) t"
begin

lemmas apply_comp_b_from = from.apply_comp_a_to_if[OF TrueI]
lemmas apply_comp_from_a = from.apply_comp_to_b_if[OF TrueI]

end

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


subsection \<open>Monoid action homomorphisms\<close>

locale left_action_homomorphism =
  fixes
    action :: "'m \<Rightarrow> 'x \<Rightarrow> 'x" and
    action' :: "'n \<Rightarrow> 'y \<Rightarrow> 'y" and
    embed :: "'x \<Rightarrow> 'y" and
    monoid_embed :: "'m \<Rightarrow> 'n"
  assumes embed_action: "\<And>a x. embed (action a x) = action' (monoid_embed a) (embed x)"

locale left_monoid_action_homomorphism =
  monoid_homomorphism +
  left_action_homomorphism

text \<open>The laws of a monoid action are reflected along injective maps: if the target of such a
  homomorphism is a monoid action, then so is its source.\<close>

locale left_monoid_action_embedding =
  left_monoid_action_homomorphism +
  monoid_embedding +
  target: left_monoid_action comp' neutral' action' +
  embed: injection where f = embed
begin

sublocale source: left_monoid_action comp neutral action
  by
    unfold_locales
    (auto intro!: injD[OF inj] simp: monoid_embed_comp target.assoc monoid_embed_neutral
      embed_action injD[OF embed.inj] target.action_compatibility)

end

locale right_action_homomorphism =
  fixes
    action :: "'x \<Rightarrow> 'm \<Rightarrow> 'x" and
    action' :: "'y \<Rightarrow> 'n \<Rightarrow> 'y" and
    embed :: "'x \<Rightarrow> 'y" and
    monoid_embed :: "'m \<Rightarrow> 'n"
  assumes embed_action: "\<And>x a. embed (action x a) = action' (embed x) (monoid_embed a)"

text \<open>A homomorphism of right monoid actions also keeps the units and the compositions.\<close>

locale right_monoid_action_homomorphism =
  monoid_homomorphism +
  right_action_homomorphism

end
