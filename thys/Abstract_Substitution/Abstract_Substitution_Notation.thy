theory Abstract_Substitution_Notation
  imports Monoid_Action.Monoid_Action_Notation
begin


section \<open>The notations of the session\<close>

text \<open>The precedences follow the scheme of the monoid actions. The application of a substitution
  and its variants (@{text "\<cdot>"}, @{text "\<cdot>v"}, @{text "\<cdot>\<^sub>s"}, \<open>\<dots>\<close>) is
  @{text "infixl 69"}, like a right action. The composition @{text "\<odot>"} binds tighter
  (@{text "infixl 70"}), so that @{text "t \<cdot> \<sigma> \<odot> \<tau>"} is @{text "t \<cdot> (\<sigma> \<odot> \<tau>)"}, and an
  update binds tighter still (71). Typing judgements have priority 50, like orders and
  entailments, and take their arguments at 0 or 50. The instances on \<open>First_Order_Terms\<close> use
  the library's own notation for its substitution, which is @{text "infixl 67"}.\<close>

notation_entry sub_subst (infixl \<open>\<cdot>\<^sub>s\<close> 69)
notation_entry base_subst (infixl \<open>\<cdot>b\<close> 69)
notation_entry apply_subst (infixl \<open>\<cdot>v\<close> 69)
notation_entry sorted_apply_subst (infixl \<open>\<cdot>vs\<close> 69)
notation_entry comp_subst (infixl \<open>\<odot>\<close> 70)
notation_entry view_subst (infixl \<open>\<cdot>\<^sub>V\<close> 69)
notation_entry type_subst (infixl \<open>\<cdot>\<tau>\<close> 69)
notation_entry type_subst_option (infixl \<open>\<cdot>\<tau>?\<close> 69)
notation_entry type_subst_env (infixl \<open>\<cdot>\<V>\<close> 69)
notation_entry subst_update (\<open>_\<lbrakk>_ := _\<rbrakk>\<close> [1000, 0, 50] 71)
notation_entry sorted_subst_update (\<open>_\<lbrakk>_ := _\<rbrakk>\<^sub>S\<close> [1000, 0, 50] 71)
notation_entry subst_updates (\<open>_\<lbrakk>_ \<mapsto> _\<rbrakk>\<close> [1000, 0, 0] 71)
notation_entry welltyped (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50)
notation_entry type_preserving_on_dependencies (\<open>_ \<turnstile> _ : _ on _\<close> [50, 0, 50, 51] 50)
notation_entry the_type_env (\<open>\<V>!\<close>)

end
