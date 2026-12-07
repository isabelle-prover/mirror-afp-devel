theory Natural_Magma_Functor
  imports
    Natural_Magma
    Natural_Functor
begin

locale natural_magma_functor = natural_magma + natural_functor +
  assumes
    map_wrap: "\<And>f a. map (wrap a) f = wrap (apply a f)" and
    map_plus: "\<And>f b b'. map (plus b b') f = plus (map b f) (map b' f)"
begin

lemma map_add: "\<And>f a b. map (add a b) f = add (apply a f) (map b f)"
  unfolding add_def
  using map_plus map_wrap
  by simp

end

end
