theory Encoded_Monoid_Action
  imports
    Monoid_Action
    Const_Function
begin

text \<open>An action that factors through an action of arrows via an encoding of the acting elements
  as arrows. The encoding laws are kept apart from the monoid action, so that a layer whose action
  is the encoded map of a lower layer only has to state them.\<close>

locale action_encoding =
  fixes
    encoded_apply :: "'a \<Rightarrow> 'f \<Rightarrow> 'b" and
   "apply" :: "'a \<Rightarrow> 'g \<Rightarrow> 'b" and
    encode :: "'f \<Rightarrow> 'g"
  assumes
    apply_encode: "\<And>a f. apply a (encode f) = encoded_apply a f"

text \<open>Every action is encoded in the functions by its curried form, and the constant action by
  the identity.\<close>

global_interpretation curried_encoding: action_encoding where
  encoded_apply = encoded_apply and "apply" = fun_apply and encode = "\<lambda>f a. encoded_apply a f"
  for encoded_apply
  by unfold_locales (rule refl)

global_interpretation const_encoding: action_encoding where
  encoded_apply = const and "apply" = fun_apply and encode = "\<lambda>_ a. a"
  by unfold_locales simp

text \<open>The encoding laws of conversions.\<close>

locale conversion_encoding =
  to: action_encoding where
    "apply" = apply_to and encoded_apply = encoded_apply_to and encode = encode_to +
  "from": action_encoding where
    "apply" = apply_from and encoded_apply = encoded_apply_from and encode = encode_from
  for
    apply_to :: "'a \<Rightarrow> 'to' \<Rightarrow> 'b" and
    encoded_apply_to :: "'a \<Rightarrow> 'to \<Rightarrow> 'b" and
    encode_to :: "'to \<Rightarrow> 'to'" and
    apply_from :: "'b \<Rightarrow> 'from' \<Rightarrow> 'a" and
    encoded_apply_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    encode_from :: "'from \<Rightarrow> 'from'"

global_interpretation curried_encoding:
  conversion_encoding where
    encoded_apply_to = encoded_apply_to and encoded_apply_from = encoded_apply_from and
    apply_to = fun_apply and apply_from = fun_apply and
    encode_to = "\<lambda>t a. encoded_apply_to a t" and encode_from = "\<lambda>f b. encoded_apply_from b f"
  for encoded_apply_to encoded_apply_from
  by unfold_locales

text \<open>A monoid action that factors through an action of arrows via an encoding of the monoid
  elements as arrows. The arrows' own monoid is left to the users of the encoding: here it would
  add a parameter-free monoid instance to every monoid action.\<close>

locale right_monoid_action_encoding =
  right_monoid_action encoded_comp encoded_id encoded_apply +
  action_encoding where "apply" = "apply" and encoded_apply = encoded_apply and encode = encode
  for
    encoded_comp :: "'f \<Rightarrow> 'f \<Rightarrow> 'f" and
    encoded_id :: 'f and
    "apply" :: "'a \<Rightarrow> 'g \<Rightarrow> 'a" and
    encoded_apply :: "'a \<Rightarrow> 'f \<Rightarrow> 'a" and
    encode :: "'f \<Rightarrow> 'g"

end
