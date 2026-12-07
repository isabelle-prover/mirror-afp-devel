theory Substitution_Stability
  imports
    Abstract_Substitution.Substitution
    Restricted_Order
begin


section \<open>Stability under substitutions\<close>

text \<open>A relation is stable under substitutions if applying the same substitution to related
  expressions relates the instances.\<close>

locale subst_stability =
  fixes
    subst :: "'expr \<Rightarrow> 'subst \<Rightarrow> 'expr" (infixl \<open>\<cdot>\<close> 69) and
    R :: "'expr \<Rightarrow> 'expr \<Rightarrow> bool"
  assumes subst_stability: "\<And>e\<^sub>1 e\<^sub>2 \<sigma>. R e\<^sub>1 e\<^sub>2 \<Longrightarrow> R (e\<^sub>1 \<cdot> \<sigma>) (e\<^sub>2 \<cdot> \<sigma>)"


subsection \<open>Stable under grounding substitutions\<close>

locale ground_subst_stability =
  generic_grounding +
  fixes R
  assumes
    ground_subst_stability:
      "\<And>e\<^sub>1 e\<^sub>2 \<gamma>.
        is_ground (e\<^sub>1 \<cdot> \<gamma>) \<Longrightarrow>
        is_ground (e\<^sub>2 \<cdot> \<gamma>) \<Longrightarrow>
        R e\<^sub>1 e\<^sub>2 \<Longrightarrow>
        R (e\<^sub>1 \<cdot> \<gamma>) (e\<^sub>2 \<cdot> \<gamma>)"


subsection \<open>Substitution update stability\<close>

text \<open>Updating a grounding substitution at a variable of an expression with a ground base
  expression related to the variable's value relates the instances. Only valid updates are
  considered, e.g.\ updates with base expressions of the variable's sort.\<close>

locale subst_update_stability =
  based_substitution where apply_subst = apply_subst +
  generic_subst_update where guard = exists_nonground +
  fixes base_R R
  assumes
    subst_update_stability:
      "\<And>u x \<gamma> e.
        is_valid_update x u \<Longrightarrow>
        base_is_ground u \<Longrightarrow>
        base_R u (x \<cdot>v \<gamma>) \<Longrightarrow>
        is_ground (e \<cdot> \<gamma>) \<Longrightarrow>
        x \<in> vars e \<Longrightarrow>
        R (e \<cdot> \<gamma>\<lbrakk>x := u\<rbrakk>) (e \<cdot> \<gamma>)"

locale_ext base_subst_update_stability =
  base_substitution where apply_subst = apply_subst +
  subst_update_stability where base_R = R and is_valid_update = "\<lambda>_ _. True"
  via base_substitution


subsection \<open>Orders stable under substitution updates\<close>

text \<open>If an order is stable under substitution updates, so is its reflexive closure.\<close>

locale subst_update_stable_order =
  strict_order +
  subst_update_stability where R = less and base_R = base_less
  for base_less
begin

sublocale less_eq: subst_update_stability where
  base_R = "base_less\<^sup>=\<^sup>=" and R = "less\<^sup>=\<^sup>="
  using subst_update_stability
  by
    unfold_locales
    (metis (full_types, lifting) le_less sup2E all_subst_ident_if_ground
      subst_update_var(3))

end

locale_ext base_subst_update_stable_order =
  base_subst_update_stability where R = less +
  subst_update_stable_order
  via subst_update_stability

end
