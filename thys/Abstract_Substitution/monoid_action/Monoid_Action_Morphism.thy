theory Monoid_Action_Morphism
  imports
    Monoid_Action
    Injection
    Locale_Ext
begin


section \<open>Morphisms of monoid actions\<close>

text \<open>A morphism of monoids maps the units and the compositions to each other.\<close>

locale monoid_morphism =
  fixes
    comp :: "'m \<Rightarrow> 'm \<Rightarrow> 'm" and
    neutral :: 'm and
    comp' :: "'n \<Rightarrow> 'n \<Rightarrow> 'n" and
    neutral' :: 'n and
    monoid_map :: "'m \<Rightarrow> 'n"
  assumes
    monoid_map_neutral: "monoid_map neutral = neutral'" and
    monoid_map_comp: "\<And>a b. monoid_map (comp a b) = comp' (monoid_map a) (monoid_map b)"

text \<open>An embedding of monoids is an injective morphism.\<close>

locale monoid_embedding = monoid_morphism + injection where f = monoid_map

text \<open>A morphism of monoid actions is a morphism of the monoids that also maps the elements they act
  on such that the actions correspond.\<close>

locale left_monoid_action_morphism =
  monoid_morphism +
  fixes
    action :: "'m \<Rightarrow> 'x \<Rightarrow> 'x" and
    action' :: "'n \<Rightarrow> 'y \<Rightarrow> 'y" and
    map :: "'x \<Rightarrow> 'y"
  assumes map_action: "\<And>a x. map (action a x) = action' (monoid_map a) (map x)"

text \<open>The laws of a monoid action are reflected along injective maps: if the target of such a
  morphism is a monoid action, then so is its source.\<close>

locale left_monoid_action_embedding =
  left_monoid_action_morphism +
  monoid_embedding +
  target: left_monoid_action comp' neutral' action' +
  map: injection where f = map
begin

sublocale source: left_monoid_action comp neutral action
  by
    unfold_locales
    (auto intro!: injD[OF inj] simp: monoid_map_comp target.assoc monoid_map_neutral
      map_action injD[OF map.inj] target.action_compatibility)

end

text \<open>The same for right actions, such as the substitutions: a morphism of right monoid actions maps
  the monoid and the elements such that the units, the compositions and the actions correspond, and
  the laws of a right monoid action are reflected along injective maps.\<close>

locale right_monoid_action_morphism =
  monoid_morphism +
  fixes
    action :: "'x \<Rightarrow> 'm \<Rightarrow> 'x" and
    action' :: "'y \<Rightarrow> 'n \<Rightarrow> 'y" and
    map :: "'x \<Rightarrow> 'y"
  assumes map_action: "\<And>x a. map (action x a) = action' (map x) (monoid_map a)"

locale right_monoid_action_embedding =
  right_monoid_action_morphism +
  monoid_embedding +
  target: right_monoid_action comp' neutral' action' +
  map: injection where f = map
begin

sublocale source: right_monoid_action comp neutral action
  by
    unfold_locales
    (auto intro!: injD[OF inj] simp: monoid_map_comp target.assoc monoid_map_neutral
      map_action injD[OF map.inj] target.action_compatibility)

end

end
