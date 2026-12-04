theory Injection
  imports Main
begin

locale injection =
  fixes f :: "'a \<Rightarrow> 'b"
  assumes inj [intro]: "inj f"

global_interpretation identity: injection "\<lambda>x. x"
  by unfold_locales (simp add: inj_on_def)

end
