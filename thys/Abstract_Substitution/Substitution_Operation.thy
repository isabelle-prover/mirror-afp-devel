theory Substitution_Operation
  imports Substitution_Action
begin


section \<open>Operations compatible with substitutions\<close>

text \<open>An operation combines an expression of one kind with an expression of another kind into one
  of the second kind, e.g.\ putting a term into a context, or adding two expressions of a
  container. It commutes with substitution, its variables are those of its arguments, and it
  commutes with grounding. The laws are simplification rules that move the substitution, the
  variables and the grounding into the arguments.\<close>

locale substitution_operation =
  left: abstract_substitution where subst = left_subst and is_ground = left_is_ground +
  abstract_substitution where subst = subst
  for
    left_subst :: "'a \<Rightarrow> 'subst \<Rightarrow> 'a" and
    left_is_ground :: "'a \<Rightarrow> bool" and
    subst :: "'b \<Rightarrow> 'subst \<Rightarrow> 'b" +
  fixes operation :: "'a \<Rightarrow> 'b \<Rightarrow> 'b"
  assumes
    subst_operation [simp]:
      "\<And>a b \<sigma>. subst (operation a b) \<sigma> = operation (left_subst a \<sigma>) (subst b \<sigma>)"

locale vars_operation =
  left: substitution_action where
    subst = left_subst and is_ground = left_is_ground and vars = left_vars +
  substitution_action where subst = subst and vars = vars
  for
    left_subst :: "'a \<Rightarrow> 'subst \<Rightarrow> 'a" and
    left_is_ground :: "'a \<Rightarrow> bool" and
    left_vars :: "'a \<Rightarrow> 'v set" and
    subst :: "'b \<Rightarrow> 'subst \<Rightarrow> 'b" and
    vars :: "'b \<Rightarrow> 'v set" +
  fixes operation :: "'a \<Rightarrow> 'b \<Rightarrow> 'b"
  assumes vars_operation [simp]: "\<And>a b. vars (operation a b) = left_vars a \<union> vars b"

locale grounding_operation =
  grounding where to_ground = to_ground +
  left: view where
    to = left_to_ground and "from" = left_from_ground and is_viewable = left_is_ground
  for
    to_ground :: "'b \<Rightarrow> 'b\<^sub>G" and
    left_to_ground :: "'a \<Rightarrow> 'a\<^sub>G" and
    left_from_ground :: "'a\<^sub>G \<Rightarrow> 'a" and
    left_is_ground :: "'a \<Rightarrow> bool" +
  fixes
    operation :: "'a \<Rightarrow> 'b \<Rightarrow> 'b" and
    ground_operation :: "'a\<^sub>G \<Rightarrow> 'b\<^sub>G \<Rightarrow> 'b\<^sub>G"
  assumes
    to_ground_operation [simp]:
      "\<And>a b. to_ground (operation a b) = ground_operation (left_to_ground a) (to_ground b)" and
    is_ground_operation [simp]:
      "\<And>a b. is_ground (operation a b) \<longleftrightarrow> left_is_ground a \<and> is_ground b"
begin

lemma from_ground_operation [simp]:
  "from_ground (ground_operation a b) = operation (left_from_ground a) (from_ground b)"
  by (metis from_is_viewable from_to is_ground_operation left.from_is_viewable left.to_from
      to_from to_ground_operation)

end

text \<open>If all expressions of the second kind are ground, so are those of the first kind.\<close>

locale vars_operation_all_ground =
  vars_operation where subst = subst +
  grounding_operation where subst = subst +
  all_ground where subst = subst
  for subst :: "'b \<Rightarrow> 'subst \<Rightarrow> 'b"
begin

sublocale left: all_ground where subst = left_subst and is_ground = left_is_ground
proof unfold_locales
  fix a

  show "left_is_ground a"
    using all_ground is_ground_operation
    by blast
qed

end

end
