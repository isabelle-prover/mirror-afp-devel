theory Hadamard_668_Structure
  imports Hadamard_668_Data Hadamard_Rotations
begin

section \<open>From the compact data to matrix entries\<close>

lemma data_outer_lengths:
  "length top668 = 4"
  "length left668 = 4"
  "length bases668 = 4"
  by code_simp+

lemma top_row_shape:
  assumes "a < 4"
  shows "length (top668 ! a) = 668"
proof -
  have "map length top668 = replicate 4 668"
    by code_simp
  then have "(map length top668) ! a = 668"
    using assms by simp
  then show ?thesis
    using assms data_outer_lengths(1) by simp
qed

lemma left_row_shape:
  assumes "a < 4"
  shows "length (left668 ! a) = 4"
proof -
  have "map length left668 = replicate 4 4"
    by code_simp
  then have "(map length left668) ! a = 4"
    using assms by simp
  then show ?thesis
    using assms data_outer_lengths(2) by simp
qed

lemma base_row_shape:
  assumes "a < 4" "q < 4"
  shows "length (bases668 ! a) = 4"
    and "length (bases668 ! a ! q) = 166"
proof -
  have h: "map (map length) bases668 = replicate 4 (replicate 4 166)"
    by (rule data_shapes(3))
  have h': "map length (bases668 ! a) = replicate 4 166"
    using h assms data_outer_lengths(3)
    by (metis nth_map nth_replicate)
  then show "length (bases668 ! a) = 4"
    by (metis length_map length_replicate)
  then show "length (bases668 ! a ! q) = 166"
    using h' assms by (metis nth_map nth_replicate)
qed

lemma core_row_shape:
  assumes "a < 4"
  shows "length (core_row a k) = 668"
  using left_row_shape[OF assms]
    base_row_shape(2)[OF assms, of 0]
    base_row_shape(2)[OF assms, of 1]
    base_row_shape(2)[OF assms, of 2]
    base_row_shape(2)[OF assms, of 3]
  by (simp add: core_row_def shift_row_def)

lemma row668_shape:
  assumes "r < 668"
  shows "length (row668 r) = 668"
proof (cases "r < 4")
  case True
  then show ?thesis by (simp add: row668_def top_row_shape)
next
  case False
  have "(r - 4) div 166 < 4"
    using assms by arith
  then show ?thesis
    using False by (simp add: row668_def core_row_shape)
qed

lemma sign_row_append [simp]:
  "sign_row (xs @ ys) \<longleftrightarrow> sign_row xs \<and> sign_row ys"
  by (auto simp: sign_row_def)

lemma sign_row_rotate [simp]:
  "sign_row (rotate n xs) \<longleftrightarrow> sign_row xs"
  by (simp add: sign_row_def)

lemma top_row_sign:
  "a < 4 \<Longrightarrow> sign_row (top668 ! a)"
  using data_signs(1) data_outer_lengths(1)
  by (auto simp: list_all_iff intro: nth_mem)

lemma left_row_sign:
  "a < 4 \<Longrightarrow> sign_row (left668 ! a)"
  using data_signs(2) data_outer_lengths(2)
  by (auto simp: list_all_iff intro: nth_mem)

lemma base_row_sign:
  assumes "a < 4" "q < 4"
  shows "sign_row (bases668 ! a ! q)"
proof -
  have outer: "bases668 ! a \<in> set bases668"
    using assms data_outer_lengths(3) by simp
  have inner: "bases668 ! a ! q \<in> set (bases668 ! a)"
    using assms base_row_shape(1)[OF assms] by simp
  show ?thesis
    using data_signs(3) outer inner by (auto simp: list_all_iff)
qed

lemma core_row_sign:
  "a < 4 \<Longrightarrow> sign_row (core_row a k)"
  by (simp add: core_row_def shift_row_def left_row_sign base_row_sign)

lemma row668_sign:
  assumes "r < 668"
  shows "sign_row (row668 r)"
proof (cases "r < 4")
  case True
  then show ?thesis by (simp add: row668_def top_row_sign)
next
  case False
  have "(r - 4) div 166 < 4"
    using assms by arith
  then show ?thesis
    using False by (simp add: row668_def core_row_sign)
qed

lemma matrix668_entry_sign:
  assumes "r < 668" "c < 668"
  shows "matrix668 r c = -1 \<or> matrix668 r c = 1"
  using row668_sign[OF assms(1)] row668_shape[OF assms(1)] assms(2)
  by (auto simp: matrix668_def sign_row_def intro: nth_mem)

lemma row_dot_norm:
  "sign_row xs \<Longrightarrow> row_dot xs xs = int (length xs)"
  by (induction xs) (auto simp: sign_row_def)

lemma row_dot_eq_sum:
  assumes "length xs = length ys"
  shows "row_dot xs ys = (\<Sum>j<length xs. xs ! j * ys ! j)"
proof -
  have "row_dot xs ys = sum_list (map2 (*) xs ys)"
    by (induction xs arbitrary: ys; case_tac ys) auto
  also have "\<dots> = (\<Sum>j<length xs. xs ! j * ys ! j)"
    using assms by (simp add: sum_list_sum_nth atLeast0LessThan)
  finally show ?thesis .
qed

lemma matrix668_row_dot:
  assumes "r < 668" "s < 668"
  shows "(\<Sum>c<668. matrix668 r c * matrix668 s c) =
    row_dot (row668 r) (row668 s)"
  using row_dot_eq_sum[of "row668 r" "row668 s"] row668_shape assms
  by (simp add: matrix668_def)

lemma matrix668_row_norm:
  "r < 668 \<Longrightarrow> (\<Sum>c<668. matrix668 r c * matrix668 r c) = 668"
  by (simp add: matrix668_row_dot row_dot_norm row668_sign row668_shape)


section \<open>Reducing core-row products to cyclic correlations\<close>

definition base_dot :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "base_dot a b q k =
    row_dot (bases668 ! a ! q) (rotate k (bases668 ! b ! q))"

lemma four_cases:
  "(a::nat) < 4 \<Longrightarrow> a = 0 \<or> a = 1 \<or> a = 2 \<or> a = 3"
  by arith

lemma direction_entry:
  assumes "a < 4" "q < 4"
  shows "dirs668 ! a ! q = (a = q)"
  using four_cases[OF assms(1)] four_cases[OF assms(2)]
  by (elim disjE; simp add: dirs668_def)

lemma left_row_dot:
  assumes "a < 4" "b < 4"
  shows "row_dot (left668 ! a) (left668 ! b) = (if a = b then 4 else 0)"
  using four_cases[OF assms(1)] four_cases[OF assms(2)]
  by (elim disjE; simp add: left668_def)

lemma base_dot_period:
  assumes "b < 4" "q < 4"
  shows "base_dot a b q k = base_dot a b q (k mod 166)"
  using rotate_conv_mod[of k "bases668 ! b ! q"]
    base_row_shape(2)[OF assms]
  by (simp add: base_dot_def)

lemma base_dot_congruent:
  assumes "b < 4" "q < 4" "k mod 166 = l mod 166"
  shows "base_dot a b q k = base_dot a b q l"
  by (metis base_dot_period assms)

lemma shift_row_length [simp]:
  "length (shift_row d k xs) = length xs"
  by (simp add: shift_row_def)

lemma shift_row_dot:
  assumes "length xs = 166" "length ys = 166" "i < 166"
  shows "row_dot (shift_row d i xs) (shift_row e j ys) =
    row_dot xs (rotate (relative_shift d e 166 i j) ys)"
proof -
  have le: "i \<le> 166" using assms(3) by arith
  show ?thesis
    unfolding shift_row_def assms(1,2)
    by (rule row_dot_shift[OF assms(1,2) le])
qed

lemma core_dot_reduced:
  assumes "a < 4" "b < 4" "i < 166"
  shows "row_dot (core_row a i) (core_row b j) =
    row_dot (left668 ! a) (left668 ! b) +
    base_dot a b 0 (relative_shift (a = 0) (b = 0) 166 i j) +
    base_dot a b 1 (relative_shift (a = 1) (b = 1) 166 i j) +
    base_dot a b 2 (relative_shift (a = 2) (b = 2) 166 i j) +
    base_dot a b 3 (relative_shift (a = 3) (b = 3) 166 i j)"
  using assms left_row_shape[OF assms(1)] left_row_shape[OF assms(2)]
    base_row_shape(2)[OF assms(1), of 0]
    base_row_shape(2)[OF assms(1), of 1]
    base_row_shape(2)[OF assms(1), of 2]
    base_row_shape(2)[OF assms(1), of 3]
    base_row_shape(2)[OF assms(2), of 0]
    base_row_shape(2)[OF assms(2), of 1]
    base_row_shape(2)[OF assms(2), of 2]
    base_row_shape(2)[OF assms(2), of 3]
  by (simp add: core_row_def row_dot_append shift_row_dot
      direction_entry base_dot_def add.assoc)

lemma base_self_relative:
  assumes "a < 4" "q < 4" "i < 166" "j < 166"
  shows "base_dot a a q (relative_shift (a=q) (a=q) 166 i j) =
    base_dot a a q (166-i+j)"
proof (cases "a = q")
  case False
  then show ?thesis by (simp add: relative_shift_def)
next
  case True
  have sum: "(i + (166-j)) + (166-i+j) = 332"
    using assms(3,4) by arith
  have mod: "((i + (166-j)) + (166-i+j)) mod 166 = 0"
    by (simp only: sum) simp
  have len: "length (bases668 ! a ! q) = 166"
    using assms by (simp add: base_row_shape)
  show ?thesis
    using row_dot_inverse_rotation[of "i + (166-j)" "166-i+j"
      "bases668 ! a ! q"] mod True len
    by (simp add: base_dot_def relative_shift_def)
qed

definition remaining_dot :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "remaining_dot a b k =
    (if a \<noteq> 0 \<and> b \<noteq> 0 then base_dot a b 0 k else 0) +
    (if a \<noteq> 1 \<and> b \<noteq> 1 then base_dot a b 1 k else 0) +
    (if a \<noteq> 2 \<and> b \<noteq> 2 then base_dot a b 2 k else 0) +
    (if a \<noteq> 3 \<and> b \<noteq> 3 then base_dot a b 3 k else 0)"

lemma remaining_dot_period:
  assumes "b < 4"
  shows "remaining_dot a b k = remaining_dot a b (k mod 166)"
proof -
  have e0: "base_dot a b 0 k = base_dot a b 0 (k mod 166)"
    by (rule base_dot_period[OF assms]) simp
  have e1: "base_dot a b 1 k = base_dot a b 1 (k mod 166)"
    by (rule base_dot_period[OF assms]) simp
  have e2: "base_dot a b 2 k = base_dot a b 2 (k mod 166)"
    by (rule base_dot_period[OF assms]) simp
  have e3: "base_dot a b 3 k = base_dot a b 3 (k mod 166)"
    by (rule base_dot_period[OF assms]) simp
  show ?thesis
    unfolding remaining_dot_def by (simp only: e0 e1 e2 e3)
qed

lemma core_diagonal_from_correlations:
  assumes a: "a < 4" and i: "i < 166" and j: "j < 166"
    and cert: "\<And>k. k < 166 \<Longrightarrow>
      base_dot a a 0 k + base_dot a a 1 k +
      base_dot a a 2 k + base_dot a a 3 k =
      (if k = 0 then 664 else -4)"
  shows "row_dot (core_row a i) (core_row a j) =
    (if i = j then 668 else 0)"
proof -
  let ?k = "(166-i+j) mod 166"
  have k: "?k < 166" by simp
  have zero: "?k = 0 \<longleftrightarrow> i = j"
  proof (cases "i \<le> j")
    case True
    have eq: "166-i+j = 166+(j-i)" using i True by arith
    have lt: "j-i < 166" using j by arith
    have mod: "?k = j-i"
      by (simp only: eq mod_add_self1 mod_less[OF lt])
    show ?thesis using True by (simp only: mod; arith)
  next
    case False
    have lt: "166-i+j < 166" using i False by arith
    have pos: "0 < 166-i+j" using i by arith
    show ?thesis using False pos by (simp only: mod_less[OF lt]; arith)
  qed
  have total: "base_dot a a 0 (166-i+j) + base_dot a a 1 (166-i+j) +
    base_dot a a 2 (166-i+j) + base_dot a a 3 (166-i+j) =
    (if i = j then 664 else -4)"
    using cert[OF k] base_dot_period[OF a, of 0 a "166-i+j"]
      base_dot_period[OF a, of 1 a "166-i+j"]
      base_dot_period[OF a, of 2 a "166-i+j"]
      base_dot_period[OF a, of 3 a "166-i+j"] zero by simp
  show ?thesis
    using core_dot_reduced[OF a a i, of j] total
      base_self_relative[OF a, of 0 i j]
      base_self_relative[OF a, of 1 i j]
      base_self_relative[OF a, of 2 i j]
      base_self_relative[OF a, of 3 i j] a i j
    by (cases "i=j"; simp_all add: left_row_dot; linarith)
qed

lemma core_cross_from_correlations:
  assumes a: "a < 4" and b: "b < 4" and ab: "a < b"
    and i: "i < 166" and j: "j < 166"
    and mixed: "\<And>k. k < 166 \<Longrightarrow>
      base_dot a b a k + base_dot a b b (166-k) = 0"
    and same: "\<And>k. k < 166 \<Longrightarrow> remaining_dot a b k = 0"
  shows "row_dot (core_row a i) (core_row b j) = 0"
proof -
  let ?x = "(i+j) mod 166"
  let ?z = "166-i+(166-j)"
  let ?y = "166-i+j"
  have x: "?x < 166" by simp
  have congr: "?z mod 166 = (166-?x) mod 166"
  proof (cases "i+j < 166")
    case True
    have eq: "?z = 166+(166-(i+j))" using i j True by arith
    show ?thesis by (simp only: mod_less[OF True] eq mod_add_self1)
  next
    case False
    note ge = False
    show ?thesis
    proof (cases "i+j = 166")
      case True
      have eq: "?z = 166" using i j True by arith
      show ?thesis by (simp only: True eq mod_self diff_zero)
    next
      case False
      have eq: "i+j = 166+(i+j-166)" using ge by arith
      have lt: "i+j-166 < 166" using i j by arith
      have eqz: "?z = 166-(i+j-166)" using i j ge False by arith
      have h: "(i+j) mod 166 = (166+(i+j-166)) mod 166"
        by (rule arg_cong[OF eq])
      have mod: "(i+j) mod 166 = i+j-166"
        using h by (simp only: mod_add_self1 mod_less[OF lt])
      show ?thesis by (simp only: mod eqz)
    qed
  qed
  have z: "base_dot a b b ?z = base_dot a b b (166-?x)"
    by (rule base_dot_congruent[OF b b congr])
  have mix: "base_dot a b a (i+j) + base_dot a b b ?z = 0"
    using mixed[OF x] base_dot_period[OF b a, of a "i+j"] z by simp
  have rest: "remaining_dot a b ?y = 0"
    using same[of "?y mod 166"] remaining_dot_period[OF b, of a ?y] by simp
  note reduced = core_dot_reduced[OF a b i, of j]
  show ?thesis
    using reduced mix rest four_cases[OF a] four_cases[OF b] ab
    by (elim disjE; simp_all add: relative_shift_def remaining_dot_def
      left_row_dot; linarith)
qed

end

