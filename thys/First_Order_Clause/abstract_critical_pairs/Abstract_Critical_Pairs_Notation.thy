theory Abstract_Critical_Pairs_Notation
  imports Abstract_Substitution.Abstract_Substitution_Notation
begin


section \<open>The notations of the session\<close>

text \<open>The notations of the session, with the precedences of
  @{theory Monoid_Action.Named_Notation}: the application of a context to a term has
  priority 1000 and the composition of contexts is @{text "infixl 75"}.\<close>

notation_entry term_subst (infixl \<open>\<cdot>t\<close> 69)
notation_entry term_context_subst (infixl \<open>\<cdot>t\<^sub>c\<close> 69)
notation_entry less_t (infix \<open>\<prec>\<^sub>t\<close> 50)
notation_entry apply_context (\<open>_\<langle>_\<rangle>\<close> [1000, 0] 1000)
notation_entry apply_ground_context (\<open>_\<langle>_\<rangle>\<^sub>G\<close> [1000, 0] 1000)
notation_entry hole (\<open>\<box>\<close>)
notation_entry ground_hole (\<open>\<box>\<^sub>G\<close>)
notation_entry compose_context (infixl \<open>\<circ>\<^sub>c\<close> 75)
notation_entry compose_ground_context (infixl \<open>\<circ>\<^sub>c\<^sub>G\<close> 75)

end
