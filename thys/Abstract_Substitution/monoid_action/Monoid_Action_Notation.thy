theory Monoid_Action_Notation
  imports Named_Notation
begin


section \<open>The notations of monoid actions\<close>

text \<open>A right action is @{text "infixl 69"}, so that @{text "t \<cdot> \<sigma> \<cdot> \<tau>"} is
  @{text "(t \<cdot> \<sigma>) \<cdot> \<tau>"}; a left action is @{text "infixr 69"}, so that @{text "a \<cdot> b \<cdot> x"} is
  @{text "a \<cdot> (b \<cdot> x)"}.\<close>

notation_entry subst (infixl \<open>\<cdot>\<close> 69)
notation_entry left_action (infixr \<open>\<cdot>\<close> 69)

end
