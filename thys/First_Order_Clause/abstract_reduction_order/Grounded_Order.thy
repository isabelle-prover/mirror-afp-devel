theory Grounded_Order
  imports Substitution_Stability
begin


section \<open>Orders with ground restrictions\<close>

text \<open>The order on the ground expressions is the pullback of the order along the embedding of the
  ground expressions.\<close>

locale grounded_order =
  strict_order where less = less +
  generic_grounding where to_ground = to_ground +
  restriction: relation_pullback where R = less and R\<^sub>r = less\<^sub>G and lift = from_ground
  for
    less :: "'expr \<Rightarrow> 'expr \<Rightarrow> bool" (infix \<open>\<prec>\<close> 50) and
    to_ground :: "'expr \<Rightarrow> 'expr\<^sub>G" and
    less\<^sub>G :: "'expr\<^sub>G \<Rightarrow> 'expr\<^sub>G \<Rightarrow> bool" (infix \<open>\<prec>\<^sub>G\<close> 50)
begin

lemmas less\<^sub>G_iff = restriction.R\<^sub>r_iff

sublocale strict_order_restriction where lift = "from_ground" and less\<^sub>r = less\<^sub>G
  using inj_from
  by unfold_locales

abbreviation "less_eq\<^sub>G \<equiv> less_eq\<^sub>r"
named_notation less_eq_G: less_eq\<^sub>G

lemmas less_eq\<^sub>G_iff = less_eq\<^sub>r_iff

lemma to_ground_less\<^sub>G [simp]:
  assumes "is_ground e" "is_ground e'"
  shows "to_ground e \<prec>\<^sub>G to_ground e' \<longleftrightarrow> e \<prec> e'"
  by (simp add: assms less\<^sub>G_iff)

lemma to_ground_less_eq\<^sub>G [simp]:
  assumes "is_ground e" "is_ground e'"
  shows "to_ground e \<preceq>\<^sub>G to_ground e' \<longleftrightarrow> e \<preceq> e'"
  using assms
  unfolding less_eq\<^sub>G_iff
  by simp

end


subsection \<open>Total on ground expressions\<close>

locale ground_total_order =
  restricted_total_strict_order where restriction = "range from_ground" +
  grounded_order
begin

sublocale total_strict_order_restriction where lift = from_ground and less\<^sub>r = less\<^sub>G
  by unfold_locales

lemma not_less_eq [simp]:
  assumes "is_ground e" "is_ground e'"
  shows "\<not> e' \<preceq> e \<longleftrightarrow> e \<prec> e'"
  using assms totalp less_le_not_le
  unfolding totalp_on_def
  by (metis is_viewable_iff_in_range_from order_refl)

end


subsection \<open>Well-founded on ground expressions\<close>

locale ground_wellfounded_order =
  restricted_wellfounded_strict_order where restriction = "range from_ground" +
  grounded_order
begin

sublocale wellfounded_strict_order_restriction where lift = from_ground and less\<^sub>r = less\<^sub>G
  by unfold_locales

end


subsection \<open>Stable under grounding substitutions\<close>

locale ground_stable_order =
  grounded_order +
  ground_subst_stability where R = "(\<prec>)"
begin

sublocale less_eq: ground_subst_stability where R = "(\<preceq>)"
  using ground_subst_stability
  by unfold_locales blast

lemma ground_less_not_less_eq:
  assumes
    grounding: "is_ground (e\<^sub>1 \<cdot> \<gamma>)" "is_ground (e\<^sub>2  \<cdot> \<gamma>)" and
    less: "e\<^sub>1 \<cdot> \<gamma> \<prec> e\<^sub>2 \<cdot> \<gamma>"
  shows
    "\<not> e\<^sub>2 \<preceq> e\<^sub>1"
  using less ground_subst_stability[OF grounding(2, 1)] dual_order.asym
  by blast

end

text \<open>An order that is stable under grounding substitutions and total and well-founded on ground
  expressions.\<close>

locale ground_stable_total_wellfounded_order =
  ground_stable_order +
  ground_total_order +
  ground_wellfounded_order

end
