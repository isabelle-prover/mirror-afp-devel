theory Hadamard_668_Checks
  imports Hadamard_668_Soundness
begin

section \<open>Kernel-checked finite cyclic correlations\<close>

text \<open>These finite calculations use only the simplifier and proved
equations. They do not use a code-evaluation oracle. The length-166 cyclic
correlations suffice for every pair among the 664 core rows by the
soundness argument in the preceding theory. THEY ARE SLOW.\<close>

definition diagonal_check :: "nat \<Rightarrow> bool" where
  "diagonal_check a = list_all (\<lambda>k.
    base_dot a a 0 k + base_dot a a 1 k +
    base_dot a a 2 k + base_dot a a 3 k =
    (if k = 0 then 664 else -4)) [0..<166]"

definition cross_check :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cross_check a b = list_all (\<lambda>k.
    base_dot a b a k + base_dot a b b (166-k) = 0 \<and>
    remaining_dot a b k = 0) [0..<166]"

lemma diagonal_0: "diagonal_check 0"
  by (simp add: diagonal_check_def base_dot_def bases668_def
      rotate_drop_take upt_rec)

lemma diagonal_1: "diagonal_check 1"
  by (simp add: diagonal_check_def base_dot_def bases668_def
      rotate_drop_take upt_rec)

lemma diagonal_2: "diagonal_check 2"
  by (simp add: diagonal_check_def base_dot_def bases668_def
      rotate_drop_take upt_rec)

lemma diagonal_3: "diagonal_check 3"
  by (simp add: diagonal_check_def base_dot_def bases668_def
      rotate_drop_take upt_rec)

lemma cross_0_1: "cross_check 0 1"
  by (simp add: cross_check_def remaining_dot_def base_dot_def
      bases668_def rotate_drop_take upt_rec)

lemma cross_0_2: "cross_check 0 2"
  by (simp add: cross_check_def remaining_dot_def base_dot_def
      bases668_def rotate_drop_take upt_rec)

lemma cross_0_3: "cross_check 0 3"
  by (simp add: cross_check_def remaining_dot_def base_dot_def
      bases668_def rotate_drop_take upt_rec)

lemma cross_1_2: "cross_check 1 2"
  by (simp add: cross_check_def remaining_dot_def base_dot_def
      bases668_def rotate_drop_take upt_rec)

lemma cross_1_3: "cross_check 1 3"
  by (simp add: cross_check_def remaining_dot_def base_dot_def
      bases668_def rotate_drop_take upt_rec)

lemma cross_2_3: "cross_check 2 3"
  by (simp add: cross_check_def remaining_dot_def base_dot_def
      bases668_def rotate_drop_take upt_rec)

lemma top_top_check:
  "list_all (\<lambda>t. list_all (\<lambda>u.
    t \<noteq> u \<longrightarrow> row_dot (top668 ! t) (top668 ! u) = 0) [0..<4]) [0..<4]"
  by code_simp

lemma top_core_check:
  "list_all (\<lambda>t. list_all (\<lambda>a.
    row_dot (top668 ! t) (core_row a 0) = 0) [0..<4]) [0..<4]"
  by code_simp

lemma diagonal_verified:
  assumes "a < 4" "k < 166"
  shows "base_dot a a 0 k + base_dot a a 1 k +
    base_dot a a 2 k + base_dot a a 3 k = (if k=0 then 664 else -4)"
  using four_cases[OF assms(1)] assms(2)
    diagonal_0 diagonal_1 diagonal_2 diagonal_3
  by (auto simp: diagonal_check_def list_all_iff)

lemma mixed_verified:
  assumes "a < 4" "b < 4" "a < b" "k < 166"
  shows "base_dot a b a k + base_dot a b b (166-k) = 0"
  using four_cases[OF assms(1)] four_cases[OF assms(2)] assms(3,4)
    cross_0_1 cross_0_2 cross_0_3 cross_1_2 cross_1_3 cross_2_3
  by (auto simp: cross_check_def list_all_iff)

lemma same_verified:
  assumes "a < 4" "b < 4" "a < b" "k < 166"
  shows "remaining_dot a b k = 0"
  using four_cases[OF assms(1)] four_cases[OF assms(2)] assms(3,4)
    cross_0_1 cross_0_2 cross_0_3 cross_1_2 cross_1_3 cross_2_3
  by (auto simp: cross_check_def list_all_iff)

interpretation verified: hadamard_668_certificate
proof
  show "\<And>a k. a < 4 \<Longrightarrow> k < 166 \<Longrightarrow>
    base_dot a a 0 k + base_dot a a 1 k +
    base_dot a a 2 k + base_dot a a 3 k =
    (if k=0 then 664 else -4)"
    by (rule diagonal_verified)
  show "\<And>a b k. a < 4 \<Longrightarrow> b < 4 \<Longrightarrow> a < b \<Longrightarrow> k < 166 \<Longrightarrow>
    base_dot a b a k + base_dot a b b (166-k) = 0"
    by (rule mixed_verified)
  show "\<And>a b k. a < 4 \<Longrightarrow> b < 4 \<Longrightarrow> a < b \<Longrightarrow> k < 166 \<Longrightarrow>
    remaining_dot a b k = 0"
    by (rule same_verified)
  show "\<And>t u. t < 4 \<Longrightarrow> u < 4 \<Longrightarrow> t \<noteq> u \<Longrightarrow>
    row_dot (top668 ! t) (top668 ! u) = 0"
    using top_top_check by (auto simp: list_all_iff)
  show "\<And>t a. t < 4 \<Longrightarrow> a < 4 \<Longrightarrow>
    row_dot (top668 ! t) (core_row a 0) = 0"
    using top_core_check by (auto simp: list_all_iff)
qed

section \<open>A Hadamard matrix of order 668\<close>

theorem matrix668_is_hadamard:
  "is_hadamard 668 matrix668"
  by (rule verified.matrix668_is_hadamard)

theorem hadamard_668_exists:
  "\<exists>H :: nat \<Rightarrow> nat \<Rightarrow> int. is_hadamard 668 H"
  using matrix668_is_hadamard by blast

theorem hadamard_668_exists_explicit:
  "\<exists>H :: nat \<Rightarrow> nat \<Rightarrow> int.
    (\<forall>i<668. \<forall>j<668. H i j = -1 \<or> H i j = 1) \<and>
    (\<forall>i<668. \<forall>k<668. (\<Sum>j<668. H i j * H k j) =
      (if i=k then int 668 else 0))"
  by (rule hadamard_668_exists[unfolded is_hadamard_def])

end

