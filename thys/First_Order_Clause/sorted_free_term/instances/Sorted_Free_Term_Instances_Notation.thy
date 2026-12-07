theory Sorted_Free_Term_Instances_Notation
  imports Sorted_Free_Term.Sorted_Free_Term_Notation
begin


section \<open>The notations of the session\<close>

text \<open>The notations of the instances.\<close>

notation_entry pterm_subst (infixl \<open>\<cdot>\<^sub>p\<close> 69)
notation_entry pterm_subst_compose (infixl \<open>\<odot>\<^sub>p\<close> 70)
notation_entry welltyped_ground (\<open>_ \<turnstile>\<^sub>G _ : _\<close> [50, 0, 50] 50)
notation_entry welltyped_on (\<open>_ \<turnstile>\<^bsub>_\<^esub> _ : _\<close> [50, 0, 0, 50] 50)
notation_entry welltyped_type (\<open>_ \<turnstile> _ : \<star>\<close> [50, 0] 50)

end
