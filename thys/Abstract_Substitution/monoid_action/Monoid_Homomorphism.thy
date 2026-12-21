theory Monoid_Homomorphism
  imports Injection
begin


section \<open>Homomorphisms of monoids\<close>

text \<open>A homomorphism of monoids maps the units and the compositions to each other.\<close>

locale monoid_homomorphism =
  fixes
    comp :: "'m \<Rightarrow> 'm \<Rightarrow> 'm" and
    neutral :: 'm and
    comp' :: "'n \<Rightarrow> 'n \<Rightarrow> 'n" and
    neutral' :: 'n and
    monoid_embed :: "'m \<Rightarrow> 'n"
  assumes
    monoid_embed_neutral: "monoid_embed neutral = neutral'" and
    monoid_embed_comp: "\<And>a b. monoid_embed (comp a b) = comp' (monoid_embed a) (monoid_embed b)"

text \<open>An embedding of monoids is an injective homomorphism.\<close>

locale monoid_embedding = monoid_homomorphism + injection where f = monoid_embed

end
