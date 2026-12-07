theory Grounded_Ordered_Resolution
  imports
    Ordered_Resolution
    First_Order_Clause.Grounded_Typed_Clause_Calculus
begin


section \<open>Grounded calculus\<close>

text \<open>For every grounding of the selection function, the ground instances of the calculus are
  inferences of the ground calculus.\<close>

locale_ext grounded_ordered_resolution_calculus =
  ordered_resolution_calculus where select = select +
  grounded_selection_function where select = select and sub_vars = vars
  for select :: "'t select"
  via groundable_nonground_clause
begin

sublocale ground: ground_ordered_resolution_calculus where
  less\<^sub>t = "(\<prec>\<^sub>t\<^sub>G)" and select = select\<^sub>G
  by unfold_locales

sublocale_ext grounded_typed_clause_calculus where
  inferences = inferences and G_Inf = ground.G_Inf and G_entails = ground.G_entails and
  GRed_I = ground.GRed_I and GRed_F = ground.GRed_F
  via groundable_typed_clause
  by unfold_locales

end

context ordered_resolution_calculus
begin

sublocale_ext typed_clause_calculus_lifting where
  inferences = inferences and
  G_Inf = "ground_ordered_resolution_calculus.G_Inf (\<prec>\<^sub>t\<^sub>G)" and
  G_entails = ground_ordered_resolution_calculus.G_entails and
  GRed_I = "ground_ordered_resolution_calculus.GRed_I (\<prec>\<^sub>t\<^sub>G)" and
  GRed_F = "ground_ordered_resolution_calculus.GRed_F (\<prec>\<^sub>t\<^sub>G)"
  via groundable_typed_clause
proof (unfold_locales, intro ballI)
  fix select\<^sub>G
  assume "select\<^sub>G \<in> select\<^sub>G\<^sub>s"

  then interpret grounded_ordered_resolution_calculus where select\<^sub>G = select\<^sub>G
    by unfold_locales (simp add: select\<^sub>G\<^sub>s_def)

  show "calculus ground.G_Bot ground.G_Inf ground.G_entails ground.GRed_I ground.GRed_F"
    by unfold_locales
qed

end

end
