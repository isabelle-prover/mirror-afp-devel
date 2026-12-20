theory Hadamard_Rotations
  imports Hadamard_Certificate
begin

section \<open>Rotation identities for exact row products\<close>

definition relative_shift :: "bool \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "relative_shift d e n i j =
    (if d then i else n - i) + (if e then n - j else j)"

lemma row_dot_shift:
  assumes xs: "length xs = n" and ys: "length ys = n" and i: "i \<le> n"
  shows "row_dot (rotate (if d then n-i else i) xs)
      (rotate (if e then n-j else j) ys) =
    row_dot xs (rotate (relative_shift d e n i j) ys)"
proof -
  let ?k = "if d then i else n-i"
  have cancel: "rotate ?k (rotate (if d then n-i else i) xs) = xs"
    using xs i
    by (cases d) (simp_all add: rotate_rotate add.commute)
  have eq: "length (rotate (if d then n-i else i) xs) =
      length (rotate (if e then n-j else j) ys)"
    using xs ys by simp
  note common = row_dot_rotate[OF eq, of ?k]
  show ?thesis
    using common cancel by (simp add: rotate_rotate relative_shift_def)
qed

lemma row_dot_inverse_rotation:
  assumes "(u + v) mod length xs = 0"
  shows "row_dot xs (rotate u xs) = row_dot xs (rotate v xs)"
proof -
  have eq: "length xs = length (rotate u xs)" by simp
  note common = row_dot_rotate[OF eq, of v]
  show ?thesis
    using common assms
    by (simp add: rotate_rotate add.commute row_dot_commute)
qed

end

