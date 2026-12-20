theory Hadamard_Certificate
  imports Main
begin

section \<open>Integer sign matrices and exact certificates\<close>

fun row_dot :: "int list \<Rightarrow> int list \<Rightarrow> int" where
  "row_dot [] ys = 0"
| "row_dot (x # xs) [] = 0"
| "row_dot (x # xs) (y # ys) = x * y + row_dot xs ys"

lemma row_dot_append:
  "length xs = length ys \<Longrightarrow>
   row_dot (xs @ us) (ys @ vs) = row_dot xs ys + row_dot us vs"
  by (induction xs arbitrary: ys; case_tac ys) auto

lemma row_dot_commute: "row_dot xs ys = row_dot ys xs"
  by (induction xs arbitrary: ys; case_tac ys) (auto simp: mult.commute)

lemma row_dot_rotate1:
  "length xs = length ys \<Longrightarrow>
   row_dot (rotate1 xs) (rotate1 ys) = row_dot xs ys"
  by (cases xs; cases ys) (simp_all add: row_dot_append add.commute)

lemma row_dot_rotate:
  "length xs = length ys \<Longrightarrow>
   row_dot (rotate k xs) (rotate k ys) = row_dot xs ys"
  by (induction k) (simp_all add: row_dot_rotate1)

definition sign_row :: "int list \<Rightarrow> bool" where
  "sign_row xs \<longleftrightarrow> (\<forall>x\<in>set xs. x = -1 \<or> x = 1)"

definition is_hadamard :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> bool" where
  "is_hadamard n H \<longleftrightarrow>
    (\<forall>i<n. \<forall>j<n. H i j = -1 \<or> H i j = 1) \<and>
    (\<forall>i<n. \<forall>k<n.
      (\<Sum>j<n. H i j * H k j) = (if i = k then int n else 0))"

end
