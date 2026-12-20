theory Hadamard_668_Soundness
  imports Hadamard_668_Structure
begin

section \<open>The constant border blocks\<close>

definition top_prefix :: "nat \<Rightarrow> int list" where
  "top_prefix t = take 4 (top668 ! t)"

definition top_block :: "nat \<Rightarrow> nat \<Rightarrow> int list" where
  "top_block t q = take 166 (drop (4 + 166*q) (top668 ! t))"

definition top_sign :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "top_sign t q = top668 ! t ! (4 + 166*q)"

lemma top_layout:
  assumes "t < 4"
  shows "top668 ! t = top_prefix t @ top_block t 0 @ top_block t 1 @
      top_block t 2 @ top_block t 3"
    and "length (top_prefix t) = 4"
    and "q < 4 \<Longrightarrow> top_block t q = replicate 166 (top_sign t q)"
proof -
  show "top668 ! t = top_prefix t @ top_block t 0 @ top_block t 1 @
      top_block t 2 @ top_block t 3"
    using four_cases[OF assms]
    by (elim disjE; simp add: top_prefix_def top_block_def top668_compact)
  show "length (top_prefix t) = 4"
    using four_cases[OF assms]
    by (elim disjE; simp add: top_prefix_def top668_compact)
  show "q < 4 \<Longrightarrow> top_block t q = replicate 166 (top_sign t q)"
  proof -
    assume q: "q < 4"
    show "top_block t q = replicate 166 (top_sign t q)"
      using four_cases[OF assms] four_cases[OF q]
      by (elim disjE;
          simp add: top_block_def top_sign_def top668_compact nth_append)
  qed
qed

lemma top_block_shape:
  "t < 4 \<Longrightarrow> q < 4 \<Longrightarrow> length (top_block t q) = 166"
  by (simp add: top_layout(3))

lemma constant_row_rotate:
  "rotate k (replicate n x) = replicate n x"
  by (induction k) simp_all

lemma top_block_dot_shift:
  assumes "t < 4" "a < 4" "q < 4"
  shows "row_dot (top_block t q)
    (shift_row (dirs668 ! a ! q) k (bases668 ! a ! q)) =
    row_dot (top_block t q) (bases668 ! a ! q)"
proof -
  have len: "length (top_block t q) = length (bases668 ! a ! q)"
    using assms by (simp add: top_block_shape base_row_shape)
  have fixed: "\<And>k. rotate k (top_block t q) = top_block t q"
    using top_layout(3)[OF assms(1,3)]
    by (simp add: constant_row_rotate)
  show ?thesis
    unfolding shift_row_def
    using row_dot_rotate[OF len, of
      "if dirs668 ! a ! q then length (bases668 ! a ! q) - k else k"]
    by (simp add: fixed)
qed

lemma top_core_invariant:
  assumes "t < 4" "a < 4"
  shows "row_dot (top668 ! t) (core_row a k) =
    row_dot (top668 ! t) (core_row a 0)"
proof -
  note top = top_layout[OF assms(1)]
  have base: "\<And>q. q < 4 \<Longrightarrow> length (bases668 ! a ! q) = 166"
    using assms by (simp add: base_row_shape)
  have chunks: "\<And>q. q < 4 \<Longrightarrow> length (top_block t q) = 166"
    using assms by (simp add: top_block_shape)
  show ?thesis
    using top(1,2) left_row_shape[OF assms(2)] base chunks assms
    by (simp add: core_row_def row_dot_append top_block_dot_shift add.assoc)
qed

section \<open>Soundness of the finite certificate conditions\<close>

locale hadamard_668_certificate =
  assumes diagonal: "\<And>a k. a < 4 \<Longrightarrow> k < 166 \<Longrightarrow>
    base_dot a a 0 k + base_dot a a 1 k +
    base_dot a a 2 k + base_dot a a 3 k =
    (if k = 0 then 664 else -4)"
  and mixed: "\<And>a b k. a < 4 \<Longrightarrow> b < 4 \<Longrightarrow> a < b \<Longrightarrow> k < 166 \<Longrightarrow>
    base_dot a b a k + base_dot a b b (166-k) = 0"
  and same: "\<And>a b k. a < 4 \<Longrightarrow> b < 4 \<Longrightarrow> a < b \<Longrightarrow> k < 166 \<Longrightarrow>
    remaining_dot a b k = 0"
  and top_top: "\<And>t u. t < 4 \<Longrightarrow> u < 4 \<Longrightarrow> t \<noteq> u \<Longrightarrow>
    row_dot (top668 ! t) (top668 ! u) = 0"
  and top_core: "\<And>t a. t < 4 \<Longrightarrow> a < 4 \<Longrightarrow>
    row_dot (top668 ! t) (core_row a 0) = 0"
begin

lemma core_rows_orthogonal:
  assumes "a < 4" "b < 4" "i < 166" "j < 166" "a \<noteq> b \<or> i \<noteq> j"
  shows "row_dot (core_row a i) (core_row b j) = 0"
proof (cases "a = b")
  case True
  then have ij: "i \<noteq> j" using assms(5) by blast
  show ?thesis
    using core_diagonal_from_correlations[OF assms(1,3,4)]
      diagonal[OF assms(1)] True ij
    by simp
next
  case False
  show ?thesis
  proof (cases "a < b")
    case True
    show ?thesis
      by (rule core_cross_from_correlations[OF assms(1,2) True assms(3,4)])
        (use mixed same assms True in auto)
  next
    case False
    have ba: "b < a" using \<open>a \<noteq> b\<close> False by arith
    have "row_dot (core_row b j) (core_row a i) = 0"
      by (rule core_cross_from_correlations[OF assms(2,1) ba assms(4,3)])
        (use mixed same assms ba in auto)
    then show ?thesis by (simp add: row_dot_commute)
  qed
qed

lemma row668_orthogonal:
  assumes r: "r < 668" and s: "s < 668" and ne: "r \<noteq> s"
  shows "row_dot (row668 r) (row668 s) = 0"
proof (cases "r < 4")
  case True
  note rt = True
  show ?thesis
  proof (cases "s < 4")
    case True
    note st = True
    show ?thesis
      using top_top[OF rt st ne] by (simp add: row668_def rt st)
  next
    case False
    note st = False
    have a: "(s-4) div 166 < 4" using s by arith
    show ?thesis
      using top_core[OF rt a]
        top_core_invariant[OF rt a, of "(s-4) mod 166"]
      by (simp add: row668_def rt st)
  qed
next
  case False
  note rt = False
  have a: "(r-4) div 166 < 4" using r by arith
  show ?thesis
  proof (cases "s < 4")
    case True
    note st = True
    show ?thesis
      using top_core[OF st a]
        top_core_invariant[OF st a, of "(r-4) mod 166"]
      by (simp add: row668_def rt st row_dot_commute)
  next
    case False
    note st = False
    have b: "(s-4) div 166 < 4" using s by arith
    have ne': "(r-4) div 166 \<noteq> (s-4) div 166 \<or>
      (r-4) mod 166 \<noteq> (s-4) mod 166"
    proof (rule ccontr)
      assume "\<not> ((r-4) div 166 \<noteq> (s-4) div 166 \<or>
        (r-4) mod 166 \<noteq> (s-4) mod 166)"
      then have "r-4 = s-4" by (metis div_mult_mod_eq)
      then show False using rt st ne by arith
    qed
    show ?thesis
      using core_rows_orthogonal[OF a b, of "(r-4) mod 166" "(s-4) mod 166"]
        ne'
      by (simp add: row668_def rt st)
  qed
qed

theorem matrix668_is_hadamard:
  "is_hadamard 668 matrix668"
proof (unfold is_hadamard_def, intro conjI)
  show "\<forall>i<668. \<forall>j<668. matrix668 i j = -1 \<or> matrix668 i j = 1"
    using matrix668_entry_sign by blast
  show "\<forall>i<668. \<forall>k<668.
    (\<Sum>j<668. matrix668 i j * matrix668 k j) = (if i=k then int 668 else 0)"
    using matrix668_row_dot matrix668_row_norm row668_orthogonal
    by auto
qed

end

end

