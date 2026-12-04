theory Sorted_Free_Term_Notation
  imports Abstract_Reduction_Order.Abstract_Reduction_Order_Notation
begin


section \<open>The notations of the session\<close>

text \<open>The notations of the session; the subterm at a position is @{text "infixl 64"}.\<close>

notation_entry sorted_term_subst (infixl \<open>\<cdot>ts\<close> 69)
notation_entry node_subst (infixl \<open>\<cdot>n\<close> 69)
notation_entry frame_subst (infixl \<open>\<cdot>f\<close> 69)
notation_entry context_subst (infixl \<open>\<cdot>c\<close> 69)
notation_entry equation_subst (infixl \<open>\<cdot>e\<close> 69)
notation_entry equations_subst (infixl \<open>\<cdot>es\<close> 69)
notation_entry less_kbo (infix \<open>\<prec>\<^sub>k\<^sub>b\<^sub>o\<close> 50)
notation_entry less_eq_kbo (infix \<open>\<preceq>\<^sub>k\<^sub>b\<^sub>o\<close> 50)
notation_entry less_prec (infix \<open>\<prec>\<^sub>p\<close> 50)
notation_entry less_eq_prec (infix \<open>\<preceq>\<^sub>p\<close> 50)
notation_entry sorted_apply_context (\<open>_\<langle>_\<rangle>\<^sub>s\<close> [1000, 0] 1000)
notation_entry sorted_apply_ground_context (\<open>_\<langle>_\<rangle>\<^sub>G\<^sub>s\<close> [1000, 0] 1000)
notation_entry subterm_at (infixl \<open>!\<^sub>t\<close> 64)

end
