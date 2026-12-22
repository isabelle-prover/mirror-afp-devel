(*  Title:      Frieze_Rows.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    The rows of a frieze as cyclic sequences, and the number of sign changes of a cyclic sequence

    Row k of the frieze of a lattice polygon V_0, ..., V_(n-1) has the n entries det (V_i, V_(i+k+1)), where
    V_(i+n) = - V_i (the glide symmetry).
*)

theory Frieze_Rows
  imports Integer_Frieze_Rows
begin

section \<open>The rows of a frieze\<close>

text \<open>Row \<open>k\<close> of a frieze given by a polygon, as a cyclic sequence of \<open>n\<close> entries: \<open>v_(i,i+k+1)\<close>.\<close>

definition rowk :: "vec list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "rowk V k i = (if i + k + 1 < length V then det (V ! i) (V ! (i + k + 1))
                 else det (V ! (i + k + 1 - length V)) (V ! i))"

lemma rowk_lo:
  assumes "i + k + 1 < length V"
  shows "rowk V k i = det (V ! i) (V ! (i + k + 1))"
  unfolding rowk_def using assms by (rule if_P)

lemma rowk_hi:
  assumes "\<not> i + k + 1 < length V"
  shows "rowk V k i = det (V ! (i + k + 1 - length V)) (V ! i)"
  unfolding rowk_def using assms by (rule if_not_P)

text \<open>For $n = 2h$ the middle row is row $h - 1$. It consists of the diameters, taken twice.\<close>

lemma rowk_middle:
  assumes "length V = 2 * h" "i < h"
  shows "rowk V (h - 1) i = dia V i" "rowk V (h - 1) (i + h) = dia V i"
proof -
  have e: "i + h + (h - 1) + 1 - 2 * h = i" "i + (h - 1) + 1 = i + h" using assms(2) by simp_all
  show "rowk V (h - 1) i = dia V i" using assms e by (simp add: rowk_def dia_def)
  show "rowk V (h - 1) (i + h) = dia V i" using assms e by (simp add: rowk_def dia_def)
qed

section \<open>Cyclic sign changes\<close>

text \<open>The number of sign changes of a cyclic sequence of length \<open>n\<close>. All the sequences below are free of zeros.
  The entry \<open>Descartes_Sign_Rule\<close> counts the sign changes of a list, which is not cyclic, after removing the
  zeros.\<close>

definition sign_changes :: "(nat \<Rightarrow> int) \<Rightarrow> nat \<Rightarrow> nat" where
  "sign_changes d n = card {i. i < n \<and> d i * d (Suc i mod n) < 0}"

text \<open>An executable form, used for single friezes.\<close>

lemma sign_changes_list:
  "sign_changes d n = length (filter (\<lambda>i. d i * d (Suc i mod n) < 0) [0..<n])"
proof -
  have "{i. i < n \<and> d i * d (Suc i mod n) < 0} = set (filter (\<lambda>i. d i * d (Suc i mod n) < 0) [0..<n])"
    by auto
  moreover have "card (set (filter (\<lambda>i. d i * d (Suc i mod n) < 0) [0..<n])) =
      length (filter (\<lambda>i. d i * d (Suc i mod n) < 0) [0..<n])"
    by (rule distinct_card) simp
  ultimately show ?thesis unfolding sign_changes_def by simp
qed

lemma ball_list: "(\<forall>i < n. P i) \<longleftrightarrow> list_all P [0..<n]"
  by (simp add: list_all_iff Ball_def)

text \<open>For example, the alternating sequence of length $4$ has four sign changes.\<close>

lemma sign_changes_alternating: "sign_changes (\<lambda>i. if even i then 1 else -1) 4 = 4"
  unfolding sign_changes_list by code_simp

lemma sign_changes_positive:
  assumes "\<And>i. i < n \<Longrightarrow> 0 < d i"
  shows "sign_changes d n = 0"
proof -
  have "\<not> d i * d (Suc i mod n) < 0" if "i < n" for i
    using assms[of i] assms[of "Suc i mod n"] that by (simp add: not_less)
  then show ?thesis by (simp add: sign_changes_def)
qed

text \<open>One negative entry, or two adjacent ones, among positive entries: two sign changes.\<close>

lemma sign_changes_one_negative:
  assumes "0 < p" "Suc p < n" "d p < 0" "\<And>i. i < n \<Longrightarrow> i \<noteq> p \<Longrightarrow> 0 < d i"
  shows "sign_changes d n = 2"
proof -
  have S: "{i. i < n \<and> d i * d (Suc i mod n) < 0} = {p - 1, p}"
  proof (rule set_eqI)
    fix i
    show "i \<in> {i. i < n \<and> d i * d (Suc i mod n) < 0} \<longleftrightarrow> i \<in> {p - 1, p}"
    proof
      assume H: "i \<in> {i. i < n \<and> d i * d (Suc i mod n) < 0}"
      then have in_: "i < n" and neg: "d i * d (Suc i mod n) < 0" by simp_all
      show "i \<in> {p - 1, p}"
      proof (rule ccontr)
        assume "i \<notin> {p - 1, p}"
        then have ip: "i \<noteq> p" and ip1: "i \<noteq> p - 1" by simp_all
        have di: "0 < d i" using assms(4) in_ ip by blast
        have "0 < d (Suc i mod n)"
        proof (cases "Suc i < n")
          case True
          then have "Suc i mod n = Suc i" by simp
          moreover have "Suc i \<noteq> p" using ip1 assms(1) by linarith
          ultimately show ?thesis using assms(4) True by simp
        next
          case False
          then have "Suc i = n" using in_ by simp
          then have "Suc i mod n = 0" using assms(1,2) by simp
          then show ?thesis using assms(4)[of 0] assms(1,2) by simp
        qed
        then have "0 < d i * d (Suc i mod n)" using di by (simp add: zero_less_mult_iff)
        then show False using neg by linarith
      qed
    next
      assume H: "i \<in> {p - 1, p}"
      then consider "i = p - 1" | "i = p" by auto
      then show "i \<in> {i. i < n \<and> d i * d (Suc i mod n) < 0}"
      proof cases
        case 1
        then have i1: "Suc i = p" using assms(1) by simp
        have "0 < d i" using assms(4)[of i] 1 assms(1,2) by simp
        moreover have "d (Suc i mod n) < 0" using i1 assms(2,3) by simp
        ultimately show ?thesis using 1 assms(1,2) by (simp add: mult_pos_neg)
      next
        case 2
        have "Suc p mod n = Suc p" using assms(2) by simp
        moreover have "0 < d (Suc p)" using assms(4)[of "Suc p"] assms(2) by simp
        ultimately show ?thesis using 2 assms(2,3) by (simp add: mult_neg_pos)
      qed
    qed
  qed
  have "p - 1 \<noteq> p" using assms(1) by simp
  then show ?thesis unfolding sign_changes_def S by simp
qed

lemma sign_changes_two_neg:
  assumes n3: "3 \<le> n" and d0: "d 0 < 0" and d1: "d 1 < 0" and pos: "\<And>i. i < n \<Longrightarrow> 2 \<le> i \<Longrightarrow> 0 < d i"
  shows "sign_changes d n = 2"
proof -
  have W: "{i. i < n \<and> d i * d (Suc i mod n) < 0} = {1, n - 1}"
  proof (rule set_eqI)
    fix i
    show "i \<in> {i. i < n \<and> d i * d (Suc i mod n) < 0} \<longleftrightarrow> i \<in> {1, n - 1}"
    proof
      assume H: "i \<in> {i. i < n \<and> d i * d (Suc i mod n) < 0}"
      then have in_: "i < n" and neg: "d i * d (Suc i mod n) < 0" by simp_all
      show "i \<in> {1, n - 1}"
      proof (rule ccontr)
        assume "i \<notin> {1, n - 1}"
        then have i1: "i \<noteq> 1" and i2: "i \<noteq> n - 1" by simp_all
        show False
        proof (cases "i = 0")
          case True
          have e: "Suc i mod n = 1"
          proof -
            have h1: "Suc i = 1" using True by simp
            have h2: "1 mod n = 1" by (rule mod_less) (use n3 in presburger)
            show ?thesis by (subst h1) (rule h2)
          qed
          have "0 < d i * d (Suc i mod n)" using True e d0 d1 by (simp add: mult_neg_neg)
          then show False using neg by linarith
        next
          case False
          then have i2': "2 \<le> i" using i1 by presburger
          have lt: "Suc i < n" using in_ i2 by presburger
          then have e: "Suc i mod n = Suc i" by (rule mod_less)
          have "0 < d (Suc i)" by (rule pos[OF lt]) (use i2' in presburger)
          moreover have "0 < d i" using pos[OF in_ i2'] .
          ultimately have "0 < d i * d (Suc i mod n)" using e by (simp add: zero_less_mult_iff)
          then show False using neg by linarith
        qed
      qed
    next
      assume H: "i \<in> {1, n - 1}"
      then consider "i = 1" | "i = n - 1" by auto
      then show "i \<in> {i. i < n \<and> d i * d (Suc i mod n) < 0}"
      proof cases
        case 1
        have lt: "2 < n" using n3 by presburger
        have in_: "i < n" using 1 lt by presburger
        have e: "Suc i mod n = 2"
        proof -
          have h1: "Suc i = 2" using 1 by simp
          have h2: "2 mod n = 2" by (rule mod_less[OF lt])
          show ?thesis by (subst h1) (rule h2)
        qed
        have "0 < d 2" by (rule pos[OF lt]) simp
        then have "d i * d (Suc i mod n) < 0" using 1 e d1 by (simp add: mult_neg_pos)
        then show ?thesis using in_ by simp
      next
        case 2
        have e: "Suc i mod n = 0"
        proof -
          have "Suc i = n" using 2 n3 by presburger
          then show ?thesis by simp
        qed
        have in_: "i < n" using 2 n3 by presburger
        have i2': "2 \<le> i" using 2 n3 by presburger
        have "0 < d i" by (rule pos[OF in_ i2'])
        then have "d i * d (Suc i mod n) < 0" using e d0 by (simp add: mult_pos_neg)
        then show ?thesis using in_ by simp
      qed
    qed
  qed
  have ne: "(1::nat) \<noteq> n - 1" using n3 by presburger
  then show ?thesis unfolding sign_changes_def W by simp
qed

end
