theory First_Order_Clause_Notation
  imports Abstract_Reduction_Order.Abstract_Reduction_Order_Notation
begin


section \<open>The notations of the session\<close>

text \<open>The notations of the session; the equations of a literal are @{text "infix 66"}.\<close>

notation_entry atom_subst (infixl \<open>\<cdot>a\<close> 69)
notation_entry literal_subst (infixl \<open>\<cdot>l\<close> 69)
notation_entry inference_subst (infixl \<open>\<cdot>\<iota>\<close> 69)
notation_entry less_l (infix \<open>\<prec>\<^sub>l\<close> 50)
notation_entry less_eq_l (infix \<open>\<preceq>\<^sub>l\<close> 50)
notation_entry less_l_G (infix \<open>\<prec>\<^sub>l\<^sub>G\<close> 50)
notation_entry less_eq_l_G (infix \<open>\<preceq>\<^sub>l\<^sub>G\<close> 50)
notation_entry less_c (infix \<open>\<prec>\<^sub>c\<close> 50)
notation_entry less_eq_c (infix \<open>\<preceq>\<^sub>c\<close> 50)
notation_entry less_c_G (infix \<open>\<prec>\<^sub>c\<^sub>G\<close> 50)
notation_entry less_eq_c_G (infix \<open>\<preceq>\<^sub>c\<^sub>G\<close> 50)
notation_entry entails (infix \<open>\<Turnstile>\<close> 50)
notation_entry typed_entails (infix \<open>\<Turnstile>\<^sub>\<tau>\<close> 50)
notation_entry entails_F (infix \<open>\<TTurnstile>\<^sub>F\<close> 50)
notation_entry bottom_F (\<open>\<bottom>\<^sub>F\<close>)
notation_entry pos_upair (infix \<open>\<approx>\<close> 66)
notation_entry neg_upair (infix \<open>!\<approx>\<close> 66)

end
