(*  Title:      Frieze_Sign_Changes.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Four sign changes fail for integer friezes

    The three families together, for every order n and without reference to the constructions.

    Main results:
    * strictly_ordered_even: for every even n >= 14, two friezes with strictly ordered middle rows;
    * middle_row_at_most_two: for every n >= 14, two friezes whose middle rows, row (n - 2) div 2, differ with no
      zero and at most two sign changes;
    * row_below_two: for every n >= 15, two friezes whose rows (n - 3) div 2 = floor (w/2) differ with no zero and
      exactly two sign changes.

    References:
    * S. Tabachnikov, A four-vertex theorem for frieze patterns?, Math. Intelligencer 40 (2018) 14--18, Problem 1.
*)

theory Frieze_Sign_Changes
  imports Odd_Frieze_Rows Even_Frieze_Rows
begin

section \<open>Four sign changes fail for integer friezes\<close>

text \<open>Let $w = n - 3$ be the width. The middle row is row $\lceil w/2 \rceil = \lfloor (n-2)/2 \rfloor$, and
  $\lfloor w/2 \rfloor = \lfloor (n-3)/2 \rfloor$ is the last row of the range printed in \cite{Tabachnikov2018}. The
  two rows coincide for odd $n$.\<close>

theorem strictly_ordered_even:
  assumes "14 \<le> n" "even n"
  shows "\<exists>A B. frieze A \<and> frieze B \<and> length A = n \<and> length B = n \<and>
           (\<forall>i < n. rowk A ((n - 2) div 2) i < rowk B ((n - 2) div 2) i)"
proof -
  obtain h where h: "n = 2 * h" using assms(2) by (rule evenE)
  define t where "t = h - 7"
  have ht: "h = 7 + t" and n: "n = 14 + 2 * t" using h assms(1) by (simp_all add: t_def)
  have k: "(n - 2) div 2 = h - 1" using h by simp
  have F: "frieze (FA t)" "frieze (FB t)" and L: "length (FA t) = 2 * h" "length (FB t) = 2 * h"
    using strictly_ordered_middle_rows[of t] ht by simp_all
  have D: "dia (FA t) i < dia (FB t) i" if "i < h" for i
    using strictly_ordered_middle_rows[of t] ht that by simp
  have "rowk (FA t) (h - 1) i < rowk (FB t) (h - 1) i" if i: "i < n" for i
  proof (cases "i < h")
    case True
    then show ?thesis using D rowk_middle(1)[OF L(1)] rowk_middle(1)[OF L(2)] by simp
  next
    case False
    then obtain j where j: "i = j + h" "j < h" using i h by (intro that[of "i - h"]) simp_all
    then show ?thesis using D rowk_middle(2)[OF L(1)] rowk_middle(2)[OF L(2)] by simp
  qed
  then show ?thesis using F L h k by auto
qed

text \<open>In the printed range: row $\lfloor w/2 \rfloor$, for every $n \geq 15$.\<close>

theorem row_below_two:
  assumes "15 \<le> n"
  shows "\<exists>A B. frieze A \<and> frieze B \<and> length A = n \<and> length B = n \<and>
           (\<forall>i < n. rowk B ((n - 3) div 2) i \<noteq> rowk A ((n - 3) div 2) i) \<and>
           sign_changes (\<lambda>i. rowk B ((n - 3) div 2) i - rowk A ((n - 3) div 2) i) n = 2"
proof (cases "even n")
  case True
  define t where "t = n div 2 - 8"
  have n: "n = 16 + 2 * t" using True assms by (auto simp: t_def elim!: evenE)
  have k: "(n - 3) div 2 = 6 + t" using n by simp
  have "\<forall>i < n. rowk (G SeedB t) (6 + t) i \<noteq> rowk (G SeedA t) (6 + t) i"
    using even_two_sign_changes[of t] n by (simp add: ed_def)
  moreover have "sign_changes (\<lambda>i. rowk (G SeedB t) (6 + t) i - rowk (G SeedA t) (6 + t) i) n = 2"
    using even_two_sign_changes[of t] n by (simp add: ed_def[abs_def])
  ultimately show ?thesis unfolding k using even_two_sign_changes[of t] n by blast
next
  case False
  define t where "t = n div 2 - 7"
  have n: "n = 15 + 2 * t" using False assms by (auto simp: t_def elim!: oddE)
  have k: "(n - 3) div 2 = 6 + t" using n by simp
  have "\<forall>i < n. rowk (VB t) (6 + t) i \<noteq> rowk (VA t) (6 + t) i"
    using two_sign_changes[of t] n by (simp add: dd_def)
  moreover have "sign_changes (\<lambda>i. rowk (VB t) (6 + t) i - rowk (VA t) (6 + t) i) n = 2"
    using two_sign_changes[of t] n by (simp add: dd_def[abs_def])
  ultimately show ?thesis unfolding k using two_sign_changes[of t] n by blast
qed

text \<open>In the middle row, for every $n \geq 14$.\<close>

theorem middle_row_at_most_two:
  assumes "14 \<le> n"
  shows "\<exists>A B. frieze A \<and> frieze B \<and> length A = n \<and> length B = n \<and>
           (\<forall>i < n. rowk B ((n - 2) div 2) i \<noteq> rowk A ((n - 2) div 2) i) \<and>
           sign_changes (\<lambda>i. rowk B ((n - 2) div 2) i - rowk A ((n - 2) div 2) i) n \<le> 2"
proof (cases "even n")
  case True
  obtain A B where AB: "frieze A" "frieze B" "length A = n" "length B = n"
    and lt: "\<And>i. i < n \<Longrightarrow> rowk A ((n - 2) div 2) i < rowk B ((n - 2) div 2) i"
    using strictly_ordered_even[OF assms True] by blast
  have "sign_changes (\<lambda>i. rowk B ((n - 2) div 2) i - rowk A ((n - 2) div 2) i) n = 0"
    by (rule sign_changes_positive) (simp add: lt)
  moreover have "\<forall>i < n. rowk B ((n - 2) div 2) i \<noteq> rowk A ((n - 2) div 2) i" using lt by fastforce
  ultimately show ?thesis using AB by (intro exI[of _ A] exI[of _ B]) simp
next
  case False
  then have n: "15 \<le> n" using assms by (cases "n = 14") auto
  have "(n - 2) div 2 = (n - 3) div 2" using False n by presburger
  then show ?thesis using row_below_two[OF n] by force
qed

end
