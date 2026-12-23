(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

chapter \<open>Refinement Rules\<close>

theory Refinement_Library
  imports Refinement_Infrastructure
begin

text \<open>This theory provides a number of commonly useful refinement rules.
Note that many refinement rules for common datatypes can just be reused
from the existing \<open>transfer\<close> infrastructure,
e.g. @{thm [source] list.map_transfer},
@{thm [source] Pair_transfer}, @{thm [source] fst_transfer}, and @{thm [source] snd_transfer}.
\<close>

unbundle lifting_syntax

section \<open>Elementary\<close>

lemma eq_onp_rule:
  "(eq_onp A) a b" if "Transfer.Rel (=) a b" "A a"
  using that unfolding eq_onp_def Rel_def by simp

lemma refine_trans:
  "Transfer.Rel A a b \<Longrightarrow> Transfer.Rel B b c \<Longrightarrow> Transfer.Rel C a c"
  if "\<And>x y z. A x y \<Longrightarrow> B y z \<Longrightarrow> C x z"
  using that by refine_strip blast

section \<open>If\<close>

lemma If_refine:
  "A (If b x y) (If b' x' y')"
  if "Rel (=) b b'" "b \<Longrightarrow> b' \<Longrightarrow> Rel A x x'" "\<not> b \<Longrightarrow> \<not> b' \<Longrightarrow> Rel A y y'"
  using that unfolding Transfer.Rel_def by auto

section \<open>Case\<close>

lemma case_prod_refine:
  "(\<And>x y. (x, y) = a \<Longrightarrow> Rel R (f x y) (g x y)) \<Longrightarrow> 
    Rel R (case_prod f a) (case_prod g a)"
  by (cases a; simp add: Transfer.Rel_def)

section \<open>Lists\<close>

subsection \<open>Fold\<close>

text \<open>The following rules are all invariant rules for \<open>fold\<close>.
They enable refinement proofs that establish strong invariants during the refinement.
\<close>

lemma fold_transfer_inv_cong
  [tags refine inv_left inv_right refine_lists refine_start start_left start_right]:
  "B (fold f xs a) (fold g ys b)"
  if
    "\<And>x y a b. (x, y) \<in> set (zip xs ys) \<Longrightarrow> Il a \<Longrightarrow> Ir b \<Longrightarrow> A x y \<Longrightarrow> B a b \<Longrightarrow> B (f x a) (g y b)"
    "\<And>x a. x \<in> set xs \<Longrightarrow> Il a \<Longrightarrow> Il (f x a)" "\<And>y b. y \<in> set ys \<Longrightarrow> Ir b \<Longrightarrow> Ir (g y b)"
    "list_all2 A xs ys" "B a b" "Il a" "Ir b"
  using that(4,1-3,5-) by (induction arbitrary: a b; simp)

lemma fold_transfer_iter_cong':
  "B (fold f xs a) (fold g ys b)
  \<and> Il (length xs + n) (fold f xs a) \<and> Ir (length xs + n) (fold g ys b)"
  if
    "\<And>i x y a b. i < length xs + n \<Longrightarrow> (x, y) \<in> set (zip xs ys)
      \<Longrightarrow> Il i a \<Longrightarrow> Ir i b \<Longrightarrow> A x y \<Longrightarrow> B a b
      \<Longrightarrow> B (f x a) (g y b)"
    "\<And>i x a. i < length xs + n \<Longrightarrow> x \<in> set xs \<Longrightarrow> Il i a \<Longrightarrow> Il (Suc i) (f x a)"
    "\<And>i y b. i < length ys + n \<Longrightarrow> y \<in> set ys \<Longrightarrow> Ir i b \<Longrightarrow> Ir (Suc i) (g y b)"
    "list_all2 A xs ys" "B a b" "Il n a" "Ir n b"
  using that(4,1-3,5-)
  apply (induction arbitrary: a b n; simp)
  subgoal premises prems for x xsa y ysa aa ba n
    apply (rule prems(3)[of "Suc n", simplified])
         apply (rule prems, simp, simp, simp, simp, simp, simp)
        apply (rule prems, simp, simp, simp)
       apply (rule prems, simp, simp, simp)
      apply (rule prems(4)[of n])
    using prems by auto
  done

lemma fold_transfer_iter_cong
  [tags strengthen refine inv_left inv_right refine_lists refine_start start_left start_right]:
  "C (fold f xs a) (fold g ys b)"
  if strengthen: "\<And>a b. Il (length xs) a \<Longrightarrow> Ir (length xs) b \<Longrightarrow> B a b \<Longrightarrow> C a b"
  and refine: "\<And>i x y a b. i < length xs \<Longrightarrow> (x, y) \<in> set (zip xs ys)
      \<Longrightarrow> Il i a \<Longrightarrow> Ir i b \<Longrightarrow> A x y \<Longrightarrow> B a b
      \<Longrightarrow> B (f x a) (g y b)"
  and inv_left:  "\<And>i x a. i < length xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> Il i a \<Longrightarrow> Il (Suc i) (f x a)"
  and inv_right: "\<And>i y b. i < length ys \<Longrightarrow> y \<in> set ys \<Longrightarrow> Ir i b \<Longrightarrow> Ir (Suc i) (g y b)"
  and refine_lists: "list_all2 A xs ys"
  and refine_start: "B a b"
  and start_left: "Il 0 a" and start_right: "Ir 0 b"
  using fold_transfer_iter_cong'[where n = 0, simplified, OF that(2-)]
  apply -
  apply (rule strengthen)
  apply auto
  done

lemma fold_transfer_iter_nth_cong
  [tags strengthen refine inv_left inv_right refine_lists refine_start start_left start_right]:
  "C (fold f xs a) (fold g ys b)"
  if strengthen: "\<And>a b. Il (length xs) a \<Longrightarrow> Ir (length xs) b \<Longrightarrow> B (length xs) a b \<Longrightarrow> C a b"
  and refine: "\<And>i x y a b. i < length xs \<Longrightarrow> x = xs ! i \<Longrightarrow> y = ys ! i
      \<Longrightarrow> Il i a \<Longrightarrow> Ir i b \<Longrightarrow> A x y \<Longrightarrow> B i a b
      \<Longrightarrow> B (Suc i) (f x a) (g y b)"
  and inv_left:  "\<And>i x a. i < length xs \<Longrightarrow> x = xs ! i \<Longrightarrow> Il i a \<Longrightarrow> Il (Suc i) (f x a)"
  and inv_right: "\<And>i y b. i < length ys \<Longrightarrow> y = ys ! i \<Longrightarrow> Ir i b \<Longrightarrow> Ir (Suc i) (g y b)"
  and refine_lists: "list_all2 A xs ys"
  and refine_start: "B 0 a b"
  and start_left: "Il 0 a" and start_right: "Ir 0 b"
proof -
  have [simp]: "length ys = length xs"
    using refine_lists unfolding list_all2_iff by simp
  have "B n (fold f (take n xs) a) (fold g (take n ys) b)
    \<and> Il n (fold f (take n xs) a) \<and> Ir n (fold g (take n ys) b)"
    if "n \<le> length xs" for n
    using that
  proof (induction n)
    case 0
    then show ?case
      using start_left start_right refine_start by simp
  next
    case (Suc n)
    have [simp]: "A (xs ! n) (ys ! n)"
      by (meson Suc.prems less_eq_Suc_le list_all2_nthD refine_lists)
    have [simp]: "take (Suc n) xs = take n xs @ [xs ! n]" "take (Suc n) ys = take n ys @ [ys ! n]"
      by (simp add: Suc.prems less_eq_Suc_le take_Suc_conv_app_nth)+
    from Suc show ?case
      by (auto intro!: inv_left inv_right refine[where i = n])
  qed
  from this[of "length xs"] show ?thesis
    by (intro strengthen; simp)
qed

lemma fold_transfer_iter_nth_cong_strong
  [tags strengthen refine inv_left inv_right refine_lists refine_start start_left start_right]:
  "C (fold f xs a) (fold g ys b)"
  if strengthen: "\<And>a b. Il (length xs) a \<Longrightarrow> Ir (length xs) b \<Longrightarrow> B (length xs) a b \<Longrightarrow> C a b"
  and refine: "\<And>i x y a b. i < length xs \<Longrightarrow> x = xs ! i \<Longrightarrow> y = ys ! i
      \<Longrightarrow> Il i a \<Longrightarrow> Ir i b \<Longrightarrow> A x y \<Longrightarrow> B i a b
      \<Longrightarrow> Il (Suc i) (f x a) \<Longrightarrow> Ir (Suc i) (g y b)
      \<Longrightarrow> B (Suc i) (f x a) (g y b)"
  and inv_left:  "\<And>i x a. i < length xs \<Longrightarrow> x = xs ! i \<Longrightarrow> Il i a \<Longrightarrow> Il (Suc i) (f x a)"
  and inv_right: "\<And>i y b. i < length ys \<Longrightarrow> y = ys ! i \<Longrightarrow> Ir i b \<Longrightarrow> Ir (Suc i) (g y b)"
  and refine_lists: "list_all2 A xs ys"
  and refine_start: "Il 0 a \<Longrightarrow> Ir 0 b \<Longrightarrow> B 0 a b"
  and start_left: "Il 0 a" and start_right: "Ir 0 b"
proof -
  have [simp]: "length ys = length xs"
    using refine_lists unfolding list_all2_iff by simp
  have "B n (fold f (take n xs) a) (fold g (take n ys) b)
    \<and> Il n (fold f (take n xs) a) \<and> Ir n (fold g (take n ys) b)"
    if "n \<le> length xs" for n
    using that
  proof (induction n)
    case 0
    then show ?case
      using start_left start_right refine_start by simp
  next
    case (Suc n)
    have [simp]: "A (xs ! n) (ys ! n)"
      by (meson Suc.prems less_eq_Suc_le list_all2_nthD refine_lists)
    have [simp]: "take (Suc n) xs = take n xs @ [xs ! n]" "take (Suc n) ys = take n ys @ [ys ! n]"
      by (simp add: Suc.prems less_eq_Suc_le take_Suc_conv_app_nth)+
    from Suc show ?case
      by (auto intro!: inv_left inv_right refine[where i = n])
  qed
  from this[of "length xs"] show ?thesis
    by (intro strengthen; simp)
qed


unbundle no lifting_syntax

end