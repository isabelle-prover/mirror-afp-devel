(*  Title:      Even_Frieze_Rows.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Integer friezes of even order with two sign changes

    For every even n = 16 + 2t, two integer Conway-Coxeter frieze patterns of width w = n - 3 whose rows
    k = 6 + t = floor (w/2) differ, along the period, with no zero and exactly two sign changes. Row floor (w/2)
    lies in the range 1 <= k <= floor (w/2) of Problem 1 of S. Tabachnikov, which asks whether four sign changes
    must occur. The case n = 16 is also given with its quiddities and with the continuant description of the row,
    and a one-ear example with n = 17 and k = 6 < floor (w/2).

    Model as in Integer_Frieze_Rows: lattice polygons V_0, ..., V_(n-1). The row k has the entries
    det (V_i, V_(i+k+1)) for i + k + 1 < n and, by the glide symmetry V_(i+n) = - V_i, det (V_(i+k+1-n), V_i)
    otherwise.

    Main results:
    * n16_instance, even_two_sign_changes, n17_instance.

    References:
    * S. Tabachnikov, A four-vertex theorem for frieze patterns?, Math. Intelligencer 40 (2018) 14--18, Problem 1.
*)

theory Even_Frieze_Rows
  imports Frieze_Rows
begin

section \<open>Even order: two sign changes\<close>

subsection \<open>Linear combinations and the two seeds\<close>

text \<open>The vector \<open>lc p u v = p u + v\<close>. The new vertices of the family are \<open>X_j = j V_2 + V_3\<close> and
  \<open>Y_j = j V_10 + V_11\<close>.\<close>

definition lc :: "int \<Rightarrow> vec \<Rightarrow> vec \<Rightarrow> vec" where
  "lc p u v = (p * fst u + fst v, p * snd u + snd v)"

lemma lc_0 [simp]: "lc 0 u v = v"
  by (simp add: lc_def)

lemma det_lc_left: "det (lc p u v) w = p * det u w + det v w"
  by (simp add: lc_def det_def algebra_simps)

lemma det_lc_right: "det w (lc p u v) = p * det w u + det w v"
  by (simp add: lc_def det_def algebra_simps)

lemma det_lc_lc: "det (lc p u v) (lc q x y) = p * q * det u x + p * det u y + q * det v x + det v y"
  by (simp add: lc_def det_def algebra_simps)

text \<open>The two seeds, polygons with \<open>n = 16\<close> and \<open>V_0 = (1,0)\<close>, \<open>V_1 = (0,1)\<close>, \<open>V_(i+1) = a_i V_i - V_(i-1)\<close>,
  for the quiddities (1,2,2,3,2,1,4,3,1,3,2,2,2,2,1,11) and (2,4,2,4,1,2,2,4,5,2,1,3,2,5,1,2).\<close>

definition SeedA :: "vec list" where
  "SeedA = [(1, 0), (0, 1), (-1, 2), (-2, 3), (-5, 7), (-8, 11), (-3, 4), (-4, 5), (-9, 11), (-5, 6), (-6, 7),
            (-7, 8), (-8, 9), (-9, 10), (-10, 11), (-1, 1)]"

definition SeedB :: "vec list" where
  "SeedB = [(1, 0), (0, 1), (-1, 4), (-2, 7), (-7, 24), (-5, 17), (-3, 10), (-1, 3), (-1, 2), (-4, 7), (-7, 12),
            (-3, 5), (-2, 3), (-1, 1), (-3, 2), (-2, 1)]"

lemma length_SeedA [simp]: "length SeedA = 16"
  by (simp add: SeedA_def)

lemma length_SeedB [simp]: "length SeedB = 16"
  by (simp add: SeedB_def)

lemma frieze_SeedA: "frieze SeedA"
  unfolding frieze_def SeedA_def det_def by code_simp

lemma frieze_SeedB: "frieze SeedB"
  unfolding frieze_def SeedB_def det_def by code_simp

text \<open>Difference of the determinants of the two seeds.\<close>

definition Dd :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "Dd a b = det (SeedB ! a) (SeedB ! b) - det (SeedA ! a) (SeedA ! b)"

lemma Dd_2_10: "Dd 2 10 = 11" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_2_11: "Dd 2 11 = 1" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_3_10: "Dd 3 10 = 21" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_3_11: "Dd 3 11 = 6" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_0_7: "Dd 0 7 = -2" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_1_8: "Dd 1 8 = -8" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_2_9: "Dd 2 9 = 5" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_4_11: "Dd 4 11 = 28" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_5_12: "Dd 5 12 = 3" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_6_13: "Dd 6 13 = 1" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_7_14: "Dd 7 14 = 1" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_8_15: "Dd 8 15 = 1" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_0_9: "Dd 0 9 = 1" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_1_10: "Dd 1 10 = 1" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_3_12: "Dd 3 12 = 2" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_4_13: "Dd 4 13 = 4" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_5_14: "Dd 5 14 = 19" by (simp add: Dd_def SeedA_def SeedB_def det_def)
lemma Dd_6_15: "Dd 6 15 = 16" by (simp add: Dd_def SeedA_def SeedB_def det_def)

subsection \<open>The family\<close>

text \<open>The polygon with \<open>t\<close> ears \<open>X_t, ..., X_1\<close> between \<open>V_2\<close> and \<open>V_3\<close> and \<open>Y_t, ..., Y_1\<close> between
  \<open>V_10\<close> and \<open>V_11\<close>, as a function of the position. Blocks: the head \<open>V_0, V_1, V_2\<close>; the \<open>X\<close> block;
  \<open>V_3, ..., V_10\<close>; the \<open>Y\<close> block; the tail \<open>V_11, ..., V_15\<close>.\<close>

definition efam :: "vec list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vec" where
  "efam W t m = (if m < 3 then W ! m
     else if m < 3 + t then lc (int t + 3 - int m) (W ! 2) (W ! 3)
     else if m < 11 + t then W ! (m - t)
     else if m < 11 + 2 * t then lc (2 * int t + 11 - int m) (W ! 10) (W ! 11)
     else W ! (m - 2 * t))"

definition G :: "vec list \<Rightarrow> nat \<Rightarrow> vec list" where
  "G W t = map (efam W t) [0..<16 + 2 * t]"

lemma length_G [simp]: "length (G W t) = 16 + 2 * t"
  by (simp add: G_def)

lemma nth_G: "m < 16 + 2 * t \<Longrightarrow> G W t ! m = efam W t m"
  by (simp add: G_def)

lemma G_0_A: "G SeedA 0 = SeedA"
  by code_simp

lemma G_0_B: "G SeedB 0 = SeedB"
  by code_simp

text \<open>The values of \<open>efam\<close> block by block.\<close>

lemma efam_0: "m < 3 \<Longrightarrow> efam W t m = W ! m"
  by (simp add: efam_def)

lemma efam_X:
  assumes "3 \<le> m" "m \<le> t + 3"
  shows "efam W t m = lc (int t + 3 - int m) (W ! 2) (W ! 3)"
proof (cases "m < 3 + t")
  case True
  have "\<not> m < 3" using assms(1) by simp
  then show ?thesis using True by (simp add: efam_def)
next
  case False
  then have m: "m = t + 3" using assms(2) by simp
  have c1: "\<not> m < 3" and c2: "\<not> m < 3 + t" and c3: "m < 11 + t" using m by simp_all
  have "efam W t m = W ! (m - t)" using c1 c2 c3 by (simp add: efam_def)
  also have "m - t = 3" using m by simp
  finally have "efam W t m = W ! 3" .
  moreover have "int t + 3 - int m = 0" using m by simp
  ultimately show ?thesis by simp
qed

lemma efam_M:
  assumes "t + 3 \<le> m" "m < 11 + t"
  shows "efam W t m = W ! (m - t)"
proof -
  have c1: "\<not> m < 3" and c2: "\<not> m < 3 + t" using assms(1) by simp_all
  show ?thesis using c1 c2 assms(2) by (simp add: efam_def)
qed

lemma efam_Y:
  assumes "11 + t \<le> m" "m \<le> 11 + 2 * t"
  shows "efam W t m = lc (2 * int t + 11 - int m) (W ! 10) (W ! 11)"
proof (cases "m < 11 + 2 * t")
  case True
  have c1: "\<not> m < 3" and c2: "\<not> m < 3 + t" and c3: "\<not> m < 11 + t" using assms(1) by simp_all
  show ?thesis using c1 c2 c3 True by (simp add: efam_def)
next
  case False
  then have m: "m = 11 + 2 * t" using assms(2) by simp
  have c1: "\<not> m < 3" and c2: "\<not> m < 3 + t" and c3: "\<not> m < 11 + t" and c4: "\<not> m < 11 + 2 * t"
    using m by simp_all
  have "efam W t m = W ! (m - 2 * t)" using c1 c2 c3 c4 by (simp add: efam_def)
  also have "m - 2 * t = 11" using m by simp
  finally have "efam W t m = W ! 11" .
  moreover have "2 * int t + 11 - int m = 0" using m by simp
  ultimately show ?thesis by simp
qed

lemma efam_T:
  assumes "11 + 2 * t \<le> m"
  shows "efam W t m = W ! (m - 2 * t)"
proof -
  have c1: "\<not> m < 3" and c2: "\<not> m < 3 + t" and c3: "\<not> m < 11 + t" and c4: "\<not> m < 11 + 2 * t"
    using assms by simp_all
  show ?thesis using c1 c2 c3 c4 by (simp add: efam_def)
qed

text \<open>The same, with the seed index given.\<close>

lemma efam_Mr:
  assumes "3 \<le> r" "r < 11" "m = t + r"
  shows "efam W t m = W ! r"
proof -
  have "efam W t m = W ! (m - t)" by (rule efam_M; use assms in presburger)
  moreover have "m - t = r" using assms by simp
  ultimately show ?thesis by simp
qed

lemma efam_Tr:
  assumes "11 \<le> r" "m = 2 * t + r"
  shows "efam W t m = W ! r"
proof -
  have "efam W t m = W ! (m - 2 * t)" by (rule efam_T; use assms in presburger)
  moreover have "m - 2 * t = r" using assms by simp
  ultimately show ?thesis by simp
qed

text \<open>The same, with the coefficient given.\<close>

lemma efam_Xr:
  assumes "3 \<le> m" "m \<le> t + 3" "p = int t + 3 - int m"
  shows "efam W t m = lc p (W ! 2) (W ! 3)"
  using efam_X[OF assms(1,2)] assms(3) by simp

lemma efam_Yr:
  assumes "11 + t \<le> m" "m \<le> 11 + 2 * t" "p = 2 * int t + 11 - int m"
  shows "efam W t m = lc p (W ! 10) (W ! 11)"
  using efam_Y[OF assms(1,2)] assms(3) by simp

subsection \<open>The ear insertions\<close>

text \<open>Inserting an ear after position \<open>t + 10\<close> (new \<open>Y\<close>), then after position \<open>2\<close> (new \<open>X\<close>), passes from
  \<open>t\<close> to \<open>t + 1\<close>.\<close>

lemma ins_nth_le:
  assumes c: "Suc j < length V" and k: "k \<le> j"
  shows "ins V j ! k = V ! k"
proof -
  have kk: "k < Suc (length V)" using c k by simp
  show ?thesis by (subst nth_ins[OF c kk]) (rule if_P[OF k])
qed

lemma ins_nth_new:
  assumes c: "Suc j < length V"
  shows "ins V j ! Suc j = vadd (V ! j) (V ! Suc j)"
proof -
  have kk: "Suc j < Suc (length V)" using c by simp
  show ?thesis by (simp add: nth_ins[OF c kk])
qed

lemma ins_nth_gt:
  assumes c: "Suc j < length V" and k1: "Suc j < k" and k2: "k < Suc (length V)"
  shows "ins V j ! k = V ! (k - 1)"
proof -
  have n1: "\<not> k \<le> j" and n2: "k \<noteq> Suc j" using k1 by simp_all
  show ?thesis by (simp add: nth_ins[OF c k2] n1 n2)
qed

lemma len_step: "length (ins (G W t) (t + 10)) = 17 + 2 * t"
proof -
  have c: "Suc (t + 10) < length (G W t)" using length_G[of W t] by presburger
  have "length (ins (G W t) (t + 10)) = Suc (length (G W t))" by (rule length_ins[OF c])
  then show ?thesis using length_G[of W t] by presburger
qed

lemma G_step: "ins (ins (G W t) (t + 10)) 2 = G W (Suc t)"
proof (rule nth_equalityI)
  let ?L = "ins (G W t) (t + 10)"
  have c1: "Suc (t + 10) < length (G W t)" using length_G[of W t] by presburger
  have l1: "length ?L = 17 + 2 * t" by (rule len_step)
  have c2: "Suc 2 < length ?L" using l1 by presburger
  have l2: "length (ins ?L 2) = Suc (length ?L)" by (rule length_ins[OF c2])
  show "length (ins ?L 2) = length (G W (Suc t))" using l2 l1 length_G[of W "Suc t"] by presburger
  fix k
  assume "k < length (ins ?L 2)"
  then have k: "k < 18 + 2 * t" using l2 l1 by presburger
  have V: "G W t ! m = efam W t m" if "m < 16 + 2 * t" for m using that by (rule nth_G)
  have Lle: "?L ! m = efam W t m" if m: "m \<le> t + 10" for m
  proof -
    have "?L ! m = G W t ! m" by (rule ins_nth_le[OF c1 m])
    also have "\<dots> = efam W t m" by (rule V) (use m in presburger)
    finally show ?thesis .
  qed
  have Lnew: "?L ! Suc (t + 10) = vadd (efam W t (t + 10)) (efam W t (Suc (t + 10)))"
  proof -
    have g1: "G W t ! (t + 10) = efam W t (t + 10)" by (rule V) presburger
    have g2: "G W t ! Suc (t + 10) = efam W t (Suc (t + 10))" by (rule V) presburger
    show ?thesis by (simp only: ins_nth_new[OF c1] g1 g2)
  qed
  have Lgt: "?L ! m = efam W t (m - 1)" if m: "t + 11 < m" "m < 17 + 2 * t" for m
  proof -
    have a1: "Suc (t + 10) < m" using m by simp
    have a2: "m < Suc (length (G W t))" using m length_G[of W t] by presburger
    have "?L ! m = G W t ! (m - 1)" by (rule ins_nth_gt[OF c1 a1 a2])
    also have "\<dots> = efam W t (m - 1)" by (rule V) (use m in presburger)
    finally show ?thesis .
  qed
  have Ole: "ins ?L 2 ! m = ?L ! m" if m: "m \<le> 2" for m
  proof -
    show ?thesis by (rule ins_nth_le[OF c2 m])
  qed
  have Onew: "ins ?L 2 ! Suc 2 = vadd (?L ! 2) (?L ! Suc 2)" by (rule ins_nth_new[OF c2])
  have Ogt: "ins ?L 2 ! m = ?L ! (m - 1)" if m: "3 < m" "m < 18 + 2 * t" for m
  proof -
    have a1: "Suc 2 < m" using m by simp
    have a2: "m < Suc (length ?L)" using m l1 by presburger
    show ?thesis by (rule ins_nth_gt[OF c2 a1 a2])
  qed
  have R: "G W (Suc t) ! k = efam W (Suc t) k" by (rule nth_G) (use k in presburger)
  have main: "ins ?L 2 ! k = efam W (Suc t) k"
  proof (cases "k \<le> 2")
    case True
    have "ins ?L 2 ! k = ?L ! k" by (rule Ole[OF True])
    also have "\<dots> = efam W t k" by (rule Lle) (use True in presburger)
    also have "\<dots> = W ! k" by (rule efam_0) (use True in presburger)
    also have "\<dots> = efam W (Suc t) k" by (rule efam_0[symmetric]) (use True in presburger)
    finally show ?thesis .
  next
    case k3: False
    show ?thesis
    proof (cases "k = 3")
      case True
      have L2: "?L ! 2 = efam W t 2" by (rule Lle) presburger
      have L3: "?L ! 3 = efam W t 3" by (rule Lle) presburger
      have f2: "efam W t 2 = W ! 2" by (rule efam_0) presburger
      have f3: "efam W t 3 = lc (int t) (W ! 2) (W ! 3)" by (rule efam_Xr; presburger)
      have "ins ?L 2 ! 3 = vadd (?L ! 2) (?L ! 3)" using Onew by simp
      also have "\<dots> = vadd (W ! 2) (lc (int t) (W ! 2) (W ! 3))" by (simp only: L2 L3 f2 f3)
      also have "\<dots> = lc (int (Suc t)) (W ! 2) (W ! 3)" by (simp add: vadd_def lc_def algebra_simps)
      also have "\<dots> = efam W (Suc t) 3" by (rule efam_Xr[symmetric]; presburger)
      finally show ?thesis using True by simp
    next
      case k4: False
      have k4': "3 < k" using k3 k4 by simp
      show ?thesis
      proof (cases "k \<le> t + 4")
        case True
        have e1: "k - 1 \<le> t + 10" using True by simp
        have "ins ?L 2 ! k = ?L ! (k - 1)" by (rule Ogt[OF k4' k])
        also have "\<dots> = efam W t (k - 1)" by (rule Lle[OF e1])
        also have "\<dots> = lc (int (Suc t) + 3 - int k) (W ! 2) (W ! 3)"
          by (rule efam_Xr; use True k4' in presburger)
        also have "\<dots> = efam W (Suc t) k" by (rule efam_Xr[symmetric]; use True k4' in presburger)
        finally show ?thesis .
      next
        case k5: False
        show ?thesis
        proof (cases "k \<le> t + 11")
          case True
          have pk: "k - 1 - t = k - Suc t" by presburger
          have e1: "k - 1 \<le> t + 10" using True by simp
          have "ins ?L 2 ! k = ?L ! (k - 1)" by (rule Ogt[OF k4' k])
          also have "\<dots> = efam W t (k - 1)" by (rule Lle[OF e1])
          also have "\<dots> = W ! (k - 1 - t)" by (rule efam_M; use True k5 in presburger)
          also have "W ! (k - 1 - t) = W ! (k - Suc t)" by (simp only: pk)
          also have "\<dots> = efam W (Suc t) k" by (rule efam_M[symmetric]; use True k5 in presburger)
          finally show ?thesis .
        next
          case k6: False
          show ?thesis
          proof (cases "k = t + 12")
            case True
            have e0: "k - 1 = Suc (t + 10)" using True by simp
            have f1: "efam W t (t + 10) = W ! 10" by (rule efam_Mr) simp_all
            have f2: "efam W t (Suc (t + 10)) = lc (int t) (W ! 10) (W ! 11)"
              by (rule efam_Yr; presburger)
            have "ins ?L 2 ! k = ?L ! (k - 1)" by (rule Ogt[OF k4' k])
            also have "\<dots> = ?L ! Suc (t + 10)" by (simp only: e0)
            also have "\<dots> = vadd (efam W t (t + 10)) (efam W t (Suc (t + 10)))" by (rule Lnew)
            also have "\<dots> = vadd (W ! 10) (lc (int t) (W ! 10) (W ! 11))" by (simp only: f1 f2)
            also have "\<dots> = lc (int (Suc t)) (W ! 10) (W ! 11)" by (simp add: vadd_def lc_def algebra_simps)
            also have "\<dots> = efam W (Suc t) k" by (rule efam_Yr[symmetric]; use True in presburger)
            finally show ?thesis .
          next
            case k7: False
            have k7': "t + 12 < k" using k6 k7 by simp
            have e2: "t + 11 < k - 1" using k7' by simp
            have e3: "k - 1 < 17 + 2 * t" using k by simp
            have "ins ?L 2 ! k = ?L ! (k - 1)" by (rule Ogt[OF k4' k])
            also have "\<dots> = efam W t (k - 1 - 1)" by (rule Lgt[OF e2 e3])
            finally have base: "ins ?L 2 ! k = efam W t (k - 1 - 1)" .
            show ?thesis
            proof (cases "k \<le> 2 * t + 13")
              case True
              have "efam W t (k - 1 - 1) = lc (2 * int (Suc t) + 11 - int k) (W ! 10) (W ! 11)"
                by (rule efam_Yr; use True k7' in presburger)
              also have "\<dots> = efam W (Suc t) k" by (rule efam_Yr[symmetric]; use True k7' in presburger)
              finally show ?thesis using base by simp
            next
              case False
              have pk2: "k - 1 - 1 - 2 * t = k - 2 * Suc t" by presburger
              have "efam W t (k - 1 - 1) = W ! (k - 1 - 1 - 2 * t)" by (rule efam_T; use False in presburger)
              also have "W ! (k - 1 - 1 - 2 * t) = W ! (k - 2 * Suc t)" by (simp only: pk2)
              also have "W ! (k - 2 * Suc t) = efam W (Suc t) k" by (rule efam_T[symmetric]; use False in presburger)
              finally show ?thesis using base by simp
            qed
          qed
        qed
      qed
    qed
  qed
  show "ins ?L 2 ! k = G W (Suc t) ! k" using main R by simp
qed

lemma frieze_G:
  assumes "frieze (G W 0)"
  shows "frieze (G W t)"
proof (induction t)
  case 0
  show ?case by (rule assms)
next
  case (Suc t)
  have c1: "Suc (t + 10) < length (G W t)" using length_G[of W t] by presburger
  have a: "frieze (ins (G W t) (t + 10))" by (rule ins_frieze[OF Suc.IH c1])
  have c2: "Suc 2 < length (ins (G W t) (t + 10))" using len_step[of W t] by presburger
  have "frieze (ins (ins (G W t) (t + 10)) 2)" by (rule ins_frieze[OF a c2])
  then show ?case by (simp add: G_step)
qed

lemma frieze_GA: "frieze (G SeedA t)"
  by (rule frieze_G) (simp add: G_0_A frieze_SeedA)

lemma frieze_GB: "frieze (G SeedB t)"
  by (rule frieze_G) (simp add: G_0_B frieze_SeedB)

subsection \<open>The row and its differences\<close>

text \<open>The difference of the rows $\lfloor w/2 \rfloor = 6 + t$.\<close>

definition ed :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "ed t i = rowk (G SeedB t) (6 + t) i - rowk (G SeedA t) (6 + t) i"

lemma row_G_lo:
  assumes "i \<le> t + 8" "j = i + t + 7"
  shows "rowk (G W t) (6 + t) i = det (efam W t i) (efam W t j)"
proof -
  have cc: "i + (6 + t) + 1 < length (G W t)" using assms length_G[of W t] by presburger
  have e: "i + (6 + t) + 1 = j" using assms by presburger
  have n1: "G W t ! i = efam W t i" by (rule nth_G) (use assms in presburger)
  have n2: "G W t ! j = efam W t j" by (rule nth_G) (use assms in presburger)
  have "rowk (G W t) (6 + t) i = det (G W t ! i) (G W t ! (i + (6 + t) + 1))" by (rule rowk_lo[OF cc])
  also have "\<dots> = det (G W t ! i) (G W t ! j)" by (simp only: e)
  finally show ?thesis using n1 n2 by simp
qed

lemma row_G_hi:
  assumes "t + 9 \<le> i" "i < 16 + 2 * t" "j = i - t - 9"
  shows "rowk (G W t) (6 + t) i = det (efam W t j) (efam W t i)"
proof -
  have cc: "\<not> i + (6 + t) + 1 < length (G W t)" using assms length_G[of W t] by presburger
  have e: "i + (6 + t) + 1 - length (G W t) = j" using assms length_G[of W t] by presburger
  have n1: "G W t ! i = efam W t i" by (rule nth_G) (use assms in presburger)
  have n2: "G W t ! j = efam W t j" by (rule nth_G) (use assms in presburger)
  have "rowk (G W t) (6 + t) i = det (G W t ! (i + (6 + t) + 1 - length (G W t))) (G W t ! i)"
    by (rule rowk_hi[OF cc])
  also have "\<dots> = det (G W t ! j) (G W t ! i)" by (simp only: e)
  finally show ?thesis using n1 n2 by simp
qed

text \<open>Seeds and linear combinations at the two ends of a determinant.\<close>

lemma ed_lo_ss:
  assumes "i \<le> t + 8" "j = i + t + 7" "\<And>W. efam W t i = W ! a" "\<And>W. efam W t j = W ! b"
  shows "ed t i = Dd a b"
  unfolding ed_def Dd_def by (simp only: row_G_lo[OF assms(1,2)] assms(3,4))

lemma ed_lo_ls:
  assumes "i \<le> t + 8" "j = i + t + 7" "\<And>W. efam W t i = lc p (W ! a) (W ! b)" "\<And>W. efam W t j = W ! c"
  shows "ed t i = p * Dd a c + Dd b c"
  unfolding ed_def Dd_def
  by (simp only: row_G_lo[OF assms(1,2)] assms(3,4)) (simp add: det_lc_left algebra_simps)

lemma ed_lo_ll:
  assumes "i \<le> t + 8" "j = i + t + 7" "\<And>W. efam W t i = lc p (W ! a) (W ! b)"
    "\<And>W. efam W t j = lc q (W ! c) (W ! d)"
  shows "ed t i = p * q * Dd a c + p * Dd a d + q * Dd b c + Dd b d"
  unfolding ed_def Dd_def
  by (simp only: row_G_lo[OF assms(1,2)] assms(3,4)) (simp add: det_lc_lc algebra_simps)

lemma ed_hi_ss:
  assumes "t + 9 \<le> i" "i < 16 + 2 * t" "j = i - t - 9" "\<And>W. efam W t j = W ! a" "\<And>W. efam W t i = W ! b"
  shows "ed t i = Dd a b"
  unfolding ed_def Dd_def by (simp only: row_G_hi[OF assms(1,2,3)] assms(4,5))

lemma ed_hi_sl:
  assumes "t + 9 \<le> i" "i < 16 + 2 * t" "j = i - t - 9" "\<And>W. efam W t j = W ! a"
    "\<And>W. efam W t i = lc q (W ! c) (W ! d)"
  shows "ed t i = q * Dd a c + Dd a d"
  unfolding ed_def Dd_def
  by (simp only: row_G_hi[OF assms(1,2,3)] assms(4,5)) (simp add: det_lc_right algebra_simps)

lemma ed_hi_ll:
  assumes "t + 9 \<le> i" "i < 16 + 2 * t" "j = i - t - 9" "\<And>W. efam W t j = lc p (W ! a) (W ! b)"
    "\<And>W. efam W t i = lc q (W ! c) (W ! d)"
  shows "ed t i = p * q * Dd a c + p * Dd a d + q * Dd b c + Dd b d"
  unfolding ed_def Dd_def
  by (simp only: row_G_hi[OF assms(1,2,3)] assms(4,5)) (simp add: det_lc_lc algebra_simps)

subsection \<open>The values of the difference\<close>

lemma ed_0: "ed t 0 = -2"
proof -
  have a: "\<And>W. efam W t 0 = W ! 0" by (simp add: efam_0)
  have b: "\<And>W. efam W t (t + 7) = W ! 7" by (rule efam_Mr; presburger)
  have "ed t 0 = Dd 0 7" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_0_7)
qed

lemma ed_1: "ed t 1 = -8"
proof -
  have a: "\<And>W. efam W t 1 = W ! 1" by (simp add: efam_0)
  have b: "\<And>W. efam W t (t + 8) = W ! 8" by (rule efam_Mr; presburger)
  have "ed t 1 = Dd 1 8" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis using Dd_1_8 by linarith
qed

lemma ed_2: "ed t 2 = 5"
proof -
  have a: "\<And>W. efam W t 2 = W ! 2" by (simp add: efam_0)
  have b: "\<And>W. efam W t (t + 9) = W ! 9" by (rule efam_Mr; presburger)
  have "ed t 2 = Dd 2 9" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_2_9)
qed

lemma ed_3: "ed t 3 = 11 * int t + 21"
proof -
  have a: "\<And>W. efam W t 3 = lc (int t) (W ! 2) (W ! 3)" by (rule efam_Xr; presburger)
  have b: "\<And>W. efam W t (t + 10) = W ! 10" by (rule efam_Mr; presburger)
  have "ed t 3 = int t * Dd 2 10 + Dd 3 10" by (rule ed_lo_ls[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_2_10 Dd_3_10)
qed

lemma ed_C:
  assumes "4 \<le> i" "i \<le> t + 3"
  shows "ed t i = 11 * (int t + 4 - int i) * (int t + 4 - int i) + 11 * (int t + 4 - int i) + 5"
proof -
  have a: "\<And>W. efam W t i = lc (int t + 3 - int i) (W ! 2) (W ! 3)" by (rule efam_Xr; use assms in presburger)
  have b: "\<And>W. efam W t (i + t + 7) = lc (int t + 4 - int i) (W ! 10) (W ! 11)"
    by (rule efam_Yr; use assms in presburger)
  have "ed t i = (int t + 3 - int i) * (int t + 4 - int i) * Dd 2 10
      + (int t + 3 - int i) * Dd 2 11 + (int t + 4 - int i) * Dd 3 10 + Dd 3 11"
    by (rule ed_lo_ll[OF _ _ a b]; use assms in presburger)
  also have "\<dots> = 11 * (int t + 4 - int i) * (int t + 4 - int i) + 11 * (int t + 4 - int i) + 5"
    by (simp add: Dd_2_10 Dd_2_11 Dd_3_10 Dd_3_11 algebra_simps)
  finally show ?thesis .
qed

lemma ed_D4: "ed t (t + 4) = 28"
proof -
  have a: "\<And>W. efam W t (t + 4) = W ! 4" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 11) = W ! 11" by (rule efam_Tr; presburger)
  have "ed t (t + 4) = Dd 4 11" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_4_11)
qed

lemma ed_D5: "ed t (t + 5) = 3"
proof -
  have a: "\<And>W. efam W t (t + 5) = W ! 5" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 12) = W ! 12" by (rule efam_Tr; presburger)
  have "ed t (t + 5) = Dd 5 12" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_5_12)
qed

lemma ed_D6: "ed t (t + 6) = 1"
proof -
  have a: "\<And>W. efam W t (t + 6) = W ! 6" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 13) = W ! 13" by (rule efam_Tr; presburger)
  have "ed t (t + 6) = Dd 6 13" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_6_13)
qed

lemma ed_D7: "ed t (t + 7) = 1"
proof -
  have a: "\<And>W. efam W t (t + 7) = W ! 7" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 14) = W ! 14" by (rule efam_Tr; presburger)
  have "ed t (t + 7) = Dd 7 14" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_7_14)
qed

lemma ed_D8: "ed t (t + 8) = 1"
proof -
  have a: "\<And>W. efam W t (t + 8) = W ! 8" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 15) = W ! 15" by (rule efam_Tr; presburger)
  have "ed t (t + 8) = Dd 8 15" by (rule ed_lo_ss[OF _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_8_15)
qed

lemma ed_E9: "ed t (t + 9) = 1"
proof -
  have a: "\<And>W. efam W t 0 = W ! 0" by (simp add: efam_0)
  have b: "\<And>W. efam W t (t + 9) = W ! 9" by (rule efam_Mr; presburger)
  have "ed t (t + 9) = Dd 0 9" by (rule ed_hi_ss[OF _ _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_0_9)
qed

lemma ed_E10: "ed t (t + 10) = 1"
proof -
  have a: "\<And>W. efam W t 1 = W ! 1" by (simp add: efam_0)
  have b: "\<And>W. efam W t (t + 10) = W ! 10" by (rule efam_Mr; presburger)
  have "ed t (t + 10) = Dd 1 10" by (rule ed_hi_ss[OF _ _ _ a b]; presburger)
  then show ?thesis using Dd_1_10 by linarith
qed

lemma ed_F: "ed t (t + 11) = 11 * int t + 1"
proof -
  have a: "\<And>W. efam W t 2 = W ! 2" by (simp add: efam_0)
  have b: "\<And>W. efam W t (t + 11) = lc (int t) (W ! 10) (W ! 11)" by (rule efam_Yr; presburger)
  have "ed t (t + 11) = int t * Dd 2 10 + Dd 2 11" by (rule ed_hi_sl[OF _ _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_2_10 Dd_2_11)
qed

lemma ed_G:
  assumes "t + 12 \<le> i" "i \<le> 2 * t + 11"
  shows "ed t i = 11 * (2 * int t + 12 - int i) * (2 * int t + 12 - int i) + 11 * (2 * int t + 12 - int i) - 15"
proof -
  have a: "\<And>W. efam W t (i - t - 9) = lc (2 * int t + 12 - int i) (W ! 2) (W ! 3)"
    by (rule efam_Xr; use assms in presburger)
  have b: "\<And>W. efam W t i = lc (2 * int t + 11 - int i) (W ! 10) (W ! 11)"
    by (rule efam_Yr; use assms in presburger)
  have "ed t i = (2 * int t + 12 - int i) * (2 * int t + 11 - int i) * Dd 2 10
      + (2 * int t + 12 - int i) * Dd 2 11 + (2 * int t + 11 - int i) * Dd 3 10 + Dd 3 11"
    by (rule ed_hi_ll[OF _ _ _ a b]; use assms in presburger)
  also have "\<dots> = 11 * (2 * int t + 12 - int i) * (2 * int t + 12 - int i) + 11 * (2 * int t + 12 - int i) - 15"
    by (simp add: Dd_2_10 Dd_2_11 Dd_3_10 Dd_3_11 algebra_simps)
  finally show ?thesis .
qed

lemma ed_H12: "ed t (2 * t + 12) = 2"
proof -
  have a: "\<And>W. efam W t (t + 3) = W ! 3" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 12) = W ! 12" by (rule efam_Tr; presburger)
  have "ed t (2 * t + 12) = Dd 3 12" by (rule ed_hi_ss[OF _ _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_3_12)
qed

lemma ed_H13: "ed t (2 * t + 13) = 4"
proof -
  have a: "\<And>W. efam W t (t + 4) = W ! 4" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 13) = W ! 13" by (rule efam_Tr; presburger)
  have "ed t (2 * t + 13) = Dd 4 13" by (rule ed_hi_ss[OF _ _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_4_13)
qed

lemma ed_H14: "ed t (2 * t + 14) = 19"
proof -
  have a: "\<And>W. efam W t (t + 5) = W ! 5" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 14) = W ! 14" by (rule efam_Tr; presburger)
  have "ed t (2 * t + 14) = Dd 5 14" by (rule ed_hi_ss[OF _ _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_5_14)
qed

lemma ed_H15: "ed t (2 * t + 15) = 16"
proof -
  have a: "\<And>W. efam W t (t + 6) = W ! 6" by (rule efam_Mr; presburger)
  have b: "\<And>W. efam W t (2 * t + 15) = W ! 15" by (rule efam_Tr; presburger)
  have "ed t (2 * t + 15) = Dd 6 15" by (rule ed_hi_ss[OF _ _ _ a b]; presburger)
  then show ?thesis by (simp add: Dd_6_15)
qed

subsection \<open>Signs\<close>

lemma pos_q:
  assumes "(q::int) \<ge> 0"
  shows "0 < 11 * q * q + 11 * q + 5"
proof -
  have h: "0 \<le> q * q" by (rule mult_nonneg_nonneg) (use assms in linarith)+
  have e: "11 * q * q = 11 * (q * q)" by simp
  show ?thesis using h e assms by linarith
qed

lemma pos_p:
  assumes "(p::int) \<ge> 1"
  shows "0 < 11 * p * p + 11 * p - 15"
proof -
  have h: "0 \<le> (p - 1) * p" by (rule mult_nonneg_nonneg) (use assms in linarith)+
  have e: "(p - 1) * p = p * p - p" by (simp add: algebra_simps)
  have e2: "11 * p * p = 11 * (p * p)" by simp
  show ?thesis using h e e2 assms by linarith
qed

lemma ed_cover:
  fixes i t :: nat
  assumes "2 \<le> i" "i < 16 + 2 * t"
  shows "i = 2 \<or> i = 3 \<or> (4 \<le> i \<and> i \<le> t + 3) \<or> i = t + 4 \<or> i = t + 5 \<or> i = t + 6 \<or> i = t + 7
    \<or> i = t + 8 \<or> i = t + 9 \<or> i = t + 10 \<or> i = t + 11 \<or> (t + 12 \<le> i \<and> i \<le> 2 * t + 11)
    \<or> i = 2 * t + 12 \<or> i = 2 * t + 13 \<or> i = 2 * t + 14 \<or> i = 2 * t + 15"
  using assms by presburger

lemma ed_pos:
  assumes "2 \<le> i" "i < 16 + 2 * t"
  shows "0 < ed t i"
proof -
  consider "i = 2" | "i = 3" | "4 \<le> i \<and> i \<le> t + 3" | "i = t + 4" | "i = t + 5" | "i = t + 6" | "i = t + 7"
    | "i = t + 8" | "i = t + 9" | "i = t + 10" | "i = t + 11" | "t + 12 \<le> i \<and> i \<le> 2 * t + 11"
    | "i = 2 * t + 12" | "i = 2 * t + 13" | "i = 2 * t + 14" | "i = 2 * t + 15"
    using ed_cover[OF assms] by blast
  then show ?thesis
  proof cases
    case 1 then show ?thesis by (simp add: ed_2)
  next
    case 2 then show ?thesis by (simp add: ed_3)
  next
    case 3
    then have p1: "4 \<le> i" and p2: "i \<le> t + 3" by simp_all
    have h: "ed t i = 11 * (int t + 4 - int i) * (int t + 4 - int i) + 11 * (int t + 4 - int i) + 5"
      by (rule ed_C[OF p1 p2])
    have q0: "0 \<le> int t + 4 - int i" using p2 by presburger
    show ?thesis by (subst h) (rule pos_q[OF q0])
  next
    case 4 then show ?thesis by (simp add: ed_D4)
  next
    case 5 then show ?thesis by (simp add: ed_D5)
  next
    case 6 then show ?thesis by (simp add: ed_D6)
  next
    case 7 then show ?thesis by (simp add: ed_D7)
  next
    case 8 then show ?thesis by (simp add: ed_D8)
  next
    case 9 then show ?thesis by (simp add: ed_E9)
  next
    case 10 then show ?thesis by (simp add: ed_E10)
  next
    case 11 then show ?thesis by (simp add: ed_F)
  next
    case 12
    then have p1: "t + 12 \<le> i" and p2: "i \<le> 2 * t + 11" by simp_all
    have h: "ed t i = 11 * (2 * int t + 12 - int i) * (2 * int t + 12 - int i) + 11 * (2 * int t + 12 - int i) - 15"
      by (rule ed_G[OF p1 p2])
    have q1: "1 \<le> 2 * int t + 12 - int i" using p2 by presburger
    show ?thesis by (subst h) (rule pos_p[OF q1])
  next
    case 13 then show ?thesis by (simp add: ed_H12)
  next
    case 14 then show ?thesis by (simp add: ed_H13)
  next
    case 15 then show ?thesis by (simp add: ed_H14)
  next
    case 16 then show ?thesis by (simp add: ed_H15)
  qed
qed

subsection \<open>Two sign changes for every even order from 16 on\<close>

theorem even_two_sign_changes:
  "frieze (G SeedA t) \<and> frieze (G SeedB t) \<and> length (G SeedA t) = 16 + 2 * t \<and> length (G SeedB t) = 16 + 2 * t \<and>
   (\<forall>i < 16 + 2 * t. ed t i \<noteq> 0) \<and> sign_changes (ed t) (16 + 2 * t) = 2"
proof -
  have nz: "\<forall>i < 16 + 2 * t. ed t i \<noteq> 0"
  proof (intro allI impI)
    fix i assume i: "i < 16 + 2 * t"
    show "ed t i \<noteq> 0"
    proof (cases "i < 2")
      case True
      then have "i = 0 \<or> i = 1" by presburger
      then show ?thesis
      proof
        assume h: "i = 0"
        show ?thesis by (subst h, subst ed_0) simp
      next
        assume h: "i = 1"
        show ?thesis by (subst h, subst ed_1) simp
      qed
    next
      case False
      then have b: "2 \<le> i" by simp
      show ?thesis using ed_pos[OF b i] by simp
    qed
  qed
  have sc: "sign_changes (ed t) (16 + 2 * t) = 2"
  proof (rule sign_changes_two_neg)
    show "3 \<le> 16 + 2 * t" by presburger
    show "ed t 0 < 0" by (subst ed_0) simp
    show "ed t 1 < 0" by (subst ed_1) simp
  next
    fix i assume a: "i < 16 + 2 * t" and b: "2 \<le> i"
    show "0 < ed t i" by (rule ed_pos[OF b a])
  qed
  show ?thesis using nz sc frieze_GA frieze_GB by simp
qed

text \<open>The row is row \<open>floor (w/2)\<close>, \<open>w = n - 3\<close>, and the central row of the even frieze is row \<open>n/2 - 1\<close>, one more.\<close>

lemma row_index_even: "6 + t = (length (G SeedA t) - 3) div 2"
  by simp

subsection \<open>The instance n = 16 with quiddities and continuants\<close>

text \<open>The cyclic quiddity of a polygon: \<open>q_k = det (V_(k-1), V_(k+1))\<close> with \<open>V_(-1) = - V_(n-1)\<close> and
  \<open>V_n = - V_0\<close>; inside, this is \<open>quid\<close>.\<close>

definition cquid :: "vec list \<Rightarrow> nat \<Rightarrow> int" where
  "cquid V k = (if k = 0 then det (V ! 1) (V ! (length V - 1))
                else if Suc k = length V then det (V ! 0) (V ! (length V - 2))
                else quid V k)"

lemma cquid_inner: "0 < k \<Longrightarrow> Suc k < length V \<Longrightarrow> cquid V k = quid V k"
  by (simp add: cquid_def)

text \<open>The continuant row of a cyclic quiddity: \<open>RK q k i = K (q_i, ..., q_(i+k-1))\<close>.\<close>

definition RK :: "int list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "RK q k i = K (map (\<lambda>j. q ! ((i + j) mod length q)) [0..<k])"

definition QA :: "int list" where "QA = [1, 2, 2, 3, 2, 1, 4, 3, 1, 3, 2, 2, 2, 2, 1, 11]"
definition QB :: "int list" where "QB = [2, 4, 2, 4, 1, 2, 2, 4, 5, 2, 1, 3, 2, 5, 1, 2]"

lemma n16_quiddities: "map (cquid SeedA) [0..<16] = QA \<and> map (cquid SeedB) [0..<16] = QB"
  unfolding QA_def QB_def by code_simp

lemma n16_continuants:
  "(\<forall>i < 16. rowk SeedA 6 i = RK QA 6 (Suc i mod 16) \<and> rowk SeedB 6 i = RK QB 6 (Suc i mod 16))"
  unfolding ball_list by code_simp

text \<open>The difference of the rows, computed with continuants and with determinants. The continuant row is indexed
  one place further.\<close>

lemma n16_continuant_row: "map (\<lambda>i. RK QB 6 i - RK QA 6 i) [0..<16] = [16, -2, -8, 5, 21, 28, 3, 1, 1, 1, 1, 1, 1, 2, 4, 19]"
  by code_simp

lemma n16_row: "map (\<lambda>i. rowk SeedB 6 i - rowk SeedA 6 i) [0..<16] = [-2, -8, 5, 21, 28, 3, 1, 1, 1, 1, 1, 1, 2, 4, 19, 16]"
  by code_simp

lemma n16_nonzero: "\<forall>i < 16. rowk SeedB 6 i - rowk SeedA 6 i \<noteq> 0"
  unfolding ball_list by code_simp

lemma n16_sign_changes: "sign_changes (\<lambda>i. rowk SeedB 6 i - rowk SeedA 6 i) 16 = 2"
  unfolding sign_changes_list by code_simp

theorem n16_instance:
  "frieze SeedA \<and> frieze SeedB \<and> length SeedA = 16 \<and> length SeedB = 16 \<and>
   map (cquid SeedA) [0..<16] = QA \<and> map (cquid SeedB) [0..<16] = QB \<and>
   (\<forall>i < 16. rowk SeedB 6 i - rowk SeedA 6 i \<noteq> 0) \<and>
   sign_changes (\<lambda>i. rowk SeedB 6 i - rowk SeedA 6 i) 16 = 2 \<and>
   (1::nat) \<le> 6 \<and> (6::nat) = (16 - 3) div 2"
  using frieze_SeedA frieze_SeedB n16_quiddities n16_nonzero n16_sign_changes by simp

text \<open>This pair is the case \<open>t = 0\<close> of the family.\<close>

lemma ed_0_is_n16: "ed 0 i = rowk SeedB 6 i - rowk SeedA 6 i"
  by (simp add: ed_def G_0_A G_0_B)

subsection \<open>The instance n = 17, k = 6\<close>

text \<open>One ear after vertex 3 in both seeds. Row 6 of a frieze with \<open>n = 17\<close>, \<open>w = 14\<close>, \<open>floor (w/2) = 7\<close>.\<close>

lemma n17_quiddities:
  "map (cquid (ins SeedA 3)) [0..<17] = [1, 2, 2, 4, 1, 3, 1, 4, 3, 1, 3, 2, 2, 2, 2, 1, 11] \<and>
   map (cquid (ins SeedB 3)) [0..<17] = [2, 4, 2, 5, 1, 2, 2, 2, 4, 5, 2, 1, 3, 2, 5, 1, 2]"
  by code_simp

lemma n17_row:
  "map (\<lambda>i. rowk (ins SeedB 3) 6 i - rowk (ins SeedA 3) 6 i) [0..<17] =
   [6, -3, -5, 11, 98, 28, 3, 1, 1, 1, 1, 1, 1, 2, 2, 43, 26]"
  by code_simp

lemma n17_nonzero: "\<forall>i < 17. rowk (ins SeedB 3) 6 i - rowk (ins SeedA 3) 6 i \<noteq> 0"
  unfolding ball_list by code_simp

lemma n17_sign_changes: "sign_changes (\<lambda>i. rowk (ins SeedB 3) 6 i - rowk (ins SeedA 3) 6 i) 17 = 2"
  unfolding sign_changes_list by code_simp

lemma frieze_ins_A: "frieze (ins SeedA 3)"
  by (rule ins_frieze[OF frieze_SeedA]) simp

lemma frieze_ins_B: "frieze (ins SeedB 3)"
  by (rule ins_frieze[OF frieze_SeedB]) simp

theorem n17_instance:
  "frieze (ins SeedA 3) \<and> frieze (ins SeedB 3) \<and> length (ins SeedA 3) = 17 \<and> length (ins SeedB 3) = 17 \<and>
   (\<forall>i < 17. rowk (ins SeedB 3) 6 i - rowk (ins SeedA 3) 6 i \<noteq> 0) \<and>
   sign_changes (\<lambda>i. rowk (ins SeedB 3) 6 i - rowk (ins SeedA 3) 6 i) 17 = 2 \<and>
   (1::nat) \<le> 6 \<and> (6::nat) < (17 - 3) div 2"
  using frieze_ins_A frieze_ins_B n17_nonzero n17_sign_changes by simp

end
