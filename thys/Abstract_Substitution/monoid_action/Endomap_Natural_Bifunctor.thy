theory Endomap_Natural_Bifunctor
  imports
    Natural_Bifunctor
    Endomap_Natural_Functor
begin


section \<open>Bifunctors over functions\<close>

locale_ext endomap_natural_bifunctor =
  natural_bifunctor where
    bimap = "\<lambda>c f g. bimap f g c" and first_to_set = first_to_set and second_to_set = second_to_set
  for
    bimap :: "('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'c \<Rightarrow> 'c" and
    first_to_set :: "'c \<Rightarrow> 'a set" and
    second_to_set :: "'c \<Rightarrow> 'b set"
  via registered endomap_pair: right_monoid_action_prod

end
