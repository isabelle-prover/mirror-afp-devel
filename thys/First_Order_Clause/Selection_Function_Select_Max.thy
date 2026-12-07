theory Selection_Function_Select_Max
  imports
    Maximal_Literal
    Selection_Function
begin

text \<open>An example selection function: it selects a maximal negative literal, if there is one. It is
  a selection function for every relation.\<close>

definition select_max :: "('a literal \<Rightarrow> 'a literal \<Rightarrow> bool) \<Rightarrow> 'a select" where
  "select_max R C \<equiv>
    if \<exists>l \<in># C. is_maximal_in_mset_wrt R C l \<and> is_neg l
    then {#SOME l. l \<in># C \<and> is_maximal_in_mset_wrt R C l \<and> is_neg l#}
    else {#}"

interpretation select_max: selection_function "select_max R" for R
proof unfold_locales
  fix C

  have "(SOME l. l \<in># C \<and> is_maximal_in_mset_wrt R C l \<and> is_neg l) \<in># C"
    if "\<exists>l \<in># C. is_maximal_in_mset_wrt R C l \<and> is_neg l"
    using that
    by (rule someI2_bex) simp

  then show "select_max R C \<subseteq># C"
    unfolding select_max_def
    by simp
next
  fix C l

  have "is_neg (SOME l. l \<in># C \<and> is_maximal_in_mset_wrt R C l \<and> is_neg l)"
    if "\<exists>l \<in># C. is_maximal_in_mset_wrt R C l \<and> is_neg l"
    using that
    by (rule someI2_bex) simp

  then show "l \<in># select_max R C \<Longrightarrow> is_neg l"
    unfolding select_max_def
    by (auto split: if_splits)
qed

end
