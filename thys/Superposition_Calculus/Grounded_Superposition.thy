theory Grounded_Superposition
  imports
    Superposition
    First_Order_Clause.Grounded_Typed_Clause_Calculus
begin


section \<open>Grounded calculus\<close>

text \<open>For every grounding of the selection function, the ground instances of the calculus are
  inferences of the ground calculus.\<close>

locale_ext grounded_superposition_calculus =
  superposition_calculus where select = select +
  grounded_selection_function where select = select and sub_vars = atom.vars
  for select :: "'t atom select"
  via groundable_nonground_clause
begin

sublocale_ext ground: ground_superposition_calculus where select = select\<^sub>G
  via term.order.restriction: subterm_property
  by unfold_locales

sublocale_ext grounded_typed_clause_calculus where
  inferences = inferences and G_Inf = ground.G_Inf and G_entails = ground.G_entails and
  GRed_I = ground.GRed_I and GRed_F = ground.GRed_F
  via groundable_typed_clause
  by unfold_locales

end

text \<open>The redundancy of the ground clauses does not depend on the selection function, so the
  calculus has it once, under the qualifier of the ground calculi.\<close>

context superposition_calculus
begin

sublocale_ext ground: ground_superposition_redundancy
  via term.order.restriction: subterm_property
  by unfold_locales

sublocale_ext typed_clause_calculus_lifting where
  inferences = inferences and
  G_Inf = "ground_superposition_calculus.G_Inf apply_ground_context (\<prec>\<^sub>t\<^sub>G)" and
  G_entails = ground.G_entails and
  GRed_I = "ground_superposition_calculus.GRed_I apply_ground_context (\<prec>\<^sub>t\<^sub>G)" and
  GRed_F = ground.GRed_F
  via groundable_typed_clause
proof (unfold_locales, intro ballI)
  fix select\<^sub>G
  assume "select\<^sub>G \<in> select\<^sub>G\<^sub>s"

  then interpret grounded_superposition_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  show "calculus ground.G_Bot ground.G_Inf ground.G_entails ground.GRed_I ground.GRed_F"
    by unfold_locales
qed

end

end
