theory Endomap_Natural_Bifunctor
  imports
    Natural_Bifunctor
    Endomap_Natural_Functor
begin


section \<open>Bifunctors over functions\<close>

locale endomap_natural_bifunctor =
  natural_bifunctor where
    first_comp = "(\<circ>>)" and first_id = id and first_apply = fun_apply and
    second_comp = "(\<circ>>)" and second_id = id and second_apply = fun_apply and
    bimap = "\<lambda>c f g. bimap f g c" and first_to_set = first_to_set and
    second_to_set = second_to_set
  for
    bimap :: "('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'c \<Rightarrow> 'c" and
    first_to_set :: "'c \<Rightarrow> 'a set" and
    second_to_set :: "'c \<Rightarrow> 'b set"

end
