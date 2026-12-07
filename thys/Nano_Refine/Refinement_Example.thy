(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

chapter \<open>Refinement Example: Bounded Vector Arithmetic\<close>

theory Refinement_Example
  imports Refinement_Library "Word_Lib.Word_Lib_Sumo"
begin

text \<open>
This theory gives a more practical example:
proving that machine-word vector arithmetic correctly implements natural-number
vector arithmetic.

Key patterns demonstrated:
\<^item> Word--nat refinement relations with overflow bounds
\<^item> Fixed-length vector (list) relations
\<^item> Nested list relations (matrices)
\<^item> Fold invariants for dot products
\<^item> Composition of refinement rules
\<^item> Relation strengthening and weakening
\<close>

unbundle lifting_syntax

section \<open>Relations\<close>

text \<open>Basic word--nat relation: a 32-bit machine word refines a natural number via @{const unat}.\<close>
definition word_nat_rel :: "32 word \<Rightarrow> nat \<Rightarrow> bool" where
  "word_nat_rel w n \<equiv> unat w = n"

text \<open>Bounded variant: additionally requires the value to be less than a bound \<open>b\<close>.
This is essential for ensuring arithmetic operations don't overflow.\<close>
definition word_nat_brel :: "nat \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> bool" where
  "word_nat_brel b w n \<equiv> unat w = n \<and> n < b"

text \<open>Fixed-length vector relation: relates two lists element-wise with a fixed length.\<close>
definition vec_rel :: "nat \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'b list \<Rightarrow> bool" where
  "vec_rel n R xs ys \<equiv> list_all2 R xs ys \<and> length xs = n"

text \<open>Matrix relation: a matrix is a vector of vectors.\<close>
definition mat_rel :: "nat \<Rightarrow> nat \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a list list \<Rightarrow> 'b list list \<Rightarrow> bool" where
  "mat_rel m n R \<equiv> vec_rel m (vec_rel n R)"

paragraph \<open>Monotonicity\<close>

lemma word_nat_brel_mono [mono_rules]: "word_nat_brel b \<le> word_nat_rel"
  unfolding word_nat_brel_def word_nat_rel_def le_fun_def le_bool_def by auto

lemma word_nat_brel_bound_mono [mono_rules]: "word_nat_brel a \<le> word_nat_brel b" if "a \<le> b"
  using that unfolding word_nat_brel_def le_fun_def le_bool_def by auto

lemma vec_rel_list_all2_mono [mono_rules]: "vec_rel n R \<le> list_all2 R"
  unfolding vec_rel_def le_fun_def le_bool_def by auto

lemma vec_rel_mono [mono_rules]: "vec_rel n R \<le> vec_rel n S" if "R \<le> S"
  using that unfolding vec_rel_def le_fun_def le_bool_def by (metis list_all2_mono)

lemma mat_rel_mono [mono_rules]: "mat_rel m n R \<le> mat_rel m n S" if "R \<le> S"
  unfolding mat_rel_def by (intro vec_rel_mono that)

paragraph \<open>Basic Facts\<close>

lemma vec_rel_lengths[simp]:
  assumes "vec_rel n R xs ys"
  shows "length xs = n" "length ys = n"
  using assms unfolding vec_rel_def by (auto simp add: list_all2_lengthD)


section \<open>Elementary Refinement Rules\<close>

text \<open>Addition of words refines addition of nats — but only with bounds!\<close>

lemma word_plus_brel[refine_rules]:
  "(word_nat_brel b ===> word_nat_brel b ===> word_nat_brel (2*b))
    ((+) :: 32 word \<Rightarrow> _) (+)"
  if [refine_fact]: "2 * b \<le> 2 ^ LENGTH(32)"
  unfolding word_nat_brel_def rel_fun_def
  apply auto
  subgoal for x xa
    using that by (simp add: unat_word_ariths)
  done

lemma word_plus_brel_asym[refine_rules_fallback]: \<comment> \<open>has lower priority than \<open>word_plus_brel\<close>\<close>
  "(word_nat_brel b1 ===> word_nat_brel b2 ===> word_nat_brel (b1+b2))
    ((+) :: 32 word \<Rightarrow> _) (+)"
  if [refine_fact]: "b1 + b2 \<le> 2 ^ LENGTH(32)"
  unfolding word_nat_brel_def rel_fun_def using that by (auto simp: unat_word_ariths)

text \<open>Without bounds, addition does not refine in general.
The following motivates the need for bounded relations.\<close>
lemma
  "(word_nat_rel ===> word_nat_rel ===> word_nat_rel)
    ((+) :: 32 word \<Rightarrow> _) ((+) :: nat \<Rightarrow> _)"
  unfolding word_nat_rel_def rel_fun_def
  \<comment> \<open>Cannot be proved: \<open>unat (a + b) = unat a + unat b\<close> requires no overflow\<close>
  oops

text \<open>Multiplication with bounds.\<close>
lemma word_times_brel [refine_rules]:
  "(word_nat_brel b1 ===> word_nat_brel b2 ===> word_nat_brel (b1*b2))
    ((*) :: 32 word \<Rightarrow> _) (*)"
  if [refine_fact]: "b1 * b2 \<le> 2 ^ LENGTH(32)"
  unfolding word_nat_brel_def rel_fun_def
  using that
  using mult_strict_mono by (fastforce simp add: unat_word_ariths)+

text \<open>Zero refines zero.\<close>
lemma word_zero_refine [refine_rules]: "word_nat_rel 0 0"
  unfolding word_nat_rel_def by simp

lemma word_zero_brel [refine_rules]: "word_nat_brel b 0 0" if [refine_fact]: "0 < b"
  using that unfolding word_nat_brel_def by simp


paragraph \<open>Lifting to Vectors\<close>

text \<open>@{const map2} lifts through @{const vec_rel}.\<close>
lemma map2_vec_rel [refine_rules]:
  "((A ===> B ===> C) ===> vec_rel n A ===> vec_rel n B ===> vec_rel n C) map2 map2"
  unfolding vec_rel_def rel_fun_def
  by (auto simp: list_all2_conv_all_nth)

text \<open>@{const map} lifts through @{const vec_rel}.\<close>
lemma map_vec_rel [refine_rules]:
  "((A ===> B) ===> vec_rel n A ===> vec_rel n B) map map"
  unfolding vec_rel_def rel_fun_def
  by (auto simp: list_all2_conv_all_nth)


section \<open>Vector Operations\<close>

text \<open>Abstract operations on natural numbers.\<close>
definition vec_add :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "vec_add xs ys = map2 (+) xs ys"

definition scalar_mul :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "scalar_mul k xs = map ((*) k) xs"

definition dot_prod :: "nat list \<Rightarrow> nat list \<Rightarrow> nat" where
  "dot_prod xs ys = fold (+) (map2 (*) xs ys) 0"

text \<open>Concrete operations on 32-bit machine words — structurally identical but typed differently.\<close>
definition vec_add_w :: "32 word list \<Rightarrow> 32 word list \<Rightarrow> 32 word list" where
  "vec_add_w xs ys = map2 (+) xs ys"

definition scalar_mul_w :: "32 word \<Rightarrow> 32 word list \<Rightarrow> 32 word list" where
  "scalar_mul_w k xs = map ((*) k) xs"

definition dot_prod_w :: "32 word list \<Rightarrow> 32 word list \<Rightarrow> 32 word" where
  "dot_prod_w xs ys = fold (+) (map2 (*) xs ys) 0"

text \<open>Matrix-vector multiplication.\<close>
definition mat_vec_mul :: "nat list list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "mat_vec_mul M v = map (\<lambda>row. dot_prod row v) M"

definition mat_vec_mul_w :: "32 word list list \<Rightarrow> 32 word list \<Rightarrow> 32 word list" where
  "mat_vec_mul_w M v = map (\<lambda>row. dot_prod_w row v) M"


section \<open>Vector Refinement Proofs\<close>

subsection \<open>Vector Addition\<close>

lemma vec_add_refine [refine_rules]:
  "(vec_rel n (word_nat_brel b) ===> vec_rel n (word_nat_brel b)
      ===> vec_rel n (word_nat_brel (2*b)))
    vec_add_w vec_add"
  if [refine_fact]: "2 * b \<le> 2 ^ LENGTH(32)"
  unfolding vec_add_w_def vec_add_def
  apply refine_start
  apply (refine_step add: map2_vec_rel)
  \<comment> \<open>We instantiate the schematic relations. Compare what happens when you just type this:\<close>
  \<^cancel>\<open>apply refine\<close> \<comment> \<open>\<open>PROTECTED\<close> warns of free relations that might get instantiated incorrectly.\<close>
  apply (rule rrel_funI[where A = "word_nat_brel b"])
  apply (rule rrel_funI[where A = "word_nat_brel b"])
  apply refine_step
  apply refine_solve+
  done

text \<open>Simpler proof: \<open>refine_all\<close> will automatically defer the first goal
after the first \<open>refine_step\<close> above, so we don't have to specify a relation.\<close>
lemma
  "(vec_rel n (word_nat_brel b) ===> vec_rel n (word_nat_brel b)
      ===> vec_rel n (word_nat_brel (2*b)))
    vec_add_w vec_add"
  if [refine_fact]: "2 * b \<le> 2 ^ LENGTH(32)"
  unfolding vec_add_w_def vec_add_def by (refine_all add: map2_vec_rel)


subsection \<open>Scalar Multiplication\<close>

lemma scalar_mul_refine [refine_rules]:
  "(word_nat_brel b1 ===> vec_rel n (word_nat_brel b2)
      ===> vec_rel n (word_nat_brel (b1*b2)))
    scalar_mul_w scalar_mul"
  if [refine_fact]: "b1 * b2 \<le> 2 ^ LENGTH(32)"
  unfolding scalar_mul_w_def scalar_mul_def
  apply refine_start
  apply (refine_step add: map_vec_rel)
  apply (rule rrel_funI[where A = "word_nat_brel b2"])
  apply (refine_step add: word_times_brel)
  apply refine_solve
  apply refine_solve+
  done

text \<open>Again, this can be fully automated:\<close>
lemma
  "(word_nat_brel b1 ===> vec_rel n (word_nat_brel b2)
      ===> vec_rel n (word_nat_brel (b1*b2)))
    scalar_mul_w scalar_mul"
  if [refine_fact]: "b1 * b2 \<le> 2 ^ LENGTH(32)"
  unfolding scalar_mul_w_def scalar_mul_def by (refine_all add: map_vec_rel)

text \<open>Here we go a bit slower to illustrate what \<open>refine_all\<close> does:\<close>
lemma
  "(word_nat_brel b1 ===> vec_rel n (word_nat_brel b2)
      ===> vec_rel n (word_nat_brel (b1*b2)))
    scalar_mul_w scalar_mul"
  if [refine_fact]: "b1 * b2 \<le> 2 ^ LENGTH(32)"
  unfolding scalar_mul_w_def scalar_mul_def
  apply (refine add: map_vec_rel)
  prefer 2
  apply (refine add: map_vec_rel)
  apply (refine add: map_vec_rel)
  done

subsection \<open>Dot Product\<close>

text \<open>The dot product is more interesting: it uses @{const fold} and requires
tracking an invariant to ensure no overflow during summation.

For vectors of length \<open>n\<close> with elements bounded by \<open>b\<close>, each product is bounded by \<open>b*b\<close>,
and after summing \<open>n\<close> such products the accumulator is bounded by \<open>n*b*b\<close>.
\<close>

lemma dot_prod_refine [refine_rules]:
  "(vec_rel n (word_nat_brel b) ===> vec_rel n (word_nat_brel b)
      ===> word_nat_brel ((Suc n)*b*b))
    dot_prod_w dot_prod"
  if assms[refine_fact]: "(Suc n) * b * b \<le> 2 ^ LENGTH(32)" "0 < b"
proof -
  have bnd: "b * b + Suc i * (b * b) \<le> 2 ^ LENGTH(32)"
    if "i < n" for i
    using that assms
    by (metis Suc_mono le_trans less_le_mult_nat mult.assoc nat_0_less_mult_iff)
  show ?thesis
  unfolding dot_prod_w_def dot_prod_def
  apply refine_start
  \<comment> \<open>We now apply an \<open>invariant\<close> rule for \<open>fold\<close>, yielding a number of verification conditions
  that we can partly tackle with refinement again.\<close>
  apply (rule fold_transfer_iter_nth_cong[where
    A = "word_nat_brel (b*b)" and
    B = "\<lambda>i. word_nat_brel ((Suc i) * (b*b))" and
    Il = "\<lambda>_ _. True" and Ir = "\<lambda>_ _. True"])
  subgoalT \<comment> \<open>strengthen\<close>
    apply refine_strip
    by (simp add: algebra_simps)
  subgoalT refine \<comment> \<open>we can use tag names to match on subgoals\<close>
    apply refine_start
    apply (refine_weaken add: word_plus_brel_asym)
    apply refine_solve+
    subgoal
      by (rule bnd) simp
    apply refine_mono
    by simp
  subgoalT refine_lists
    apply refine_start
    apply (refine_weaken add: map2_vec_rel)
    defer
    apply refine+
    using that bnd by fastforce
  subgoalT refine_start
    unfolding word_nat_brel_def using that by simp
  by simp_all
qed


section \<open>Matrix--Vector Multiplication\<close>

lemma mat_vec_mul_refine [refine_rules]:
  "(mat_rel m n (word_nat_brel b)
      ===> vec_rel n (word_nat_brel b)
      ===> vec_rel m (word_nat_brel (Suc n*b*b)))
    mat_vec_mul_w mat_vec_mul"
  if [refine_fact]: "Suc n * b * b \<le> 2 ^ LENGTH(32)" "0 < b"
  unfolding mat_vec_mul_w_def mat_vec_mul_def mat_rel_def by refine_all


section \<open>A Composed Example\<close>

text \<open>Compute \<open>M * v + w\<close> where \<open>M\<close> is a \<open>2\<times>3\<close> matrix, \<open>v\<close> has length 3, \<open>w\<close> has length 2.
All elements bounded by 4, on 32-bit words.
\<close>

lemma composed_example:
  "(mat_rel 2 3 (word_nat_brel 4)
      ===> vec_rel 3 (word_nat_brel 4)
      ===> vec_rel 2 (word_nat_brel 48)
      ===> vec_rel 2 (word_nat_brel 128))
    (\<lambda>M v w. vec_add_w (mat_vec_mul_w M v) w)
    (\<lambda>M v w. vec_add (mat_vec_mul M v) w)"
  apply refine_start
  apply (refine_weaken add: vec_add_refine)
   apply (refine_weaken add: mat_vec_mul_refine)
  apply refine_solve+
  subgoal \<comment> \<open>weakening an assumption\<close>
    apply refine_weaken_solve
    apply refine_mono
    apply simp
    done
  apply refine_solve+
  done


section \<open>Let Bindings and Weakening\<close>

text \<open>The same example using \<open>Let\<close> bindings, demonstrating \<open>refine_let\<close> and \<open>refine_weaken\<close>.\<close>

lemma composed_let_example:
  "(mat_rel 2 3 (word_nat_brel 4)
      ===> vec_rel 3 (word_nat_brel 4)
      ===> vec_rel 2 (word_nat_brel 48)
      ===> vec_rel 2 (word_nat_brel 128))
    (\<lambda>M v w. let p = mat_vec_mul_w M v in vec_add_w p w)
    (\<lambda>M v w. let p = mat_vec_mul M v in vec_add p w)"
  apply refine_start
  apply (refine_let mat_vec_mul_w add: mat_vec_mul_refine)
      apply refine_solve+
  apply refine_start
  apply (refine_weaken add: vec_add_refine)
     apply refine_solve+
  subgoal \<comment> \<open>weakening an assumption\<close>
    apply refine_weaken_solve
    apply refine_mono
    apply simp
    done
  apply refine
  done

text \<open>Demonstrating weakening: if we want \<open>word_nat_rel\<close> in the result
but our rules give \<open>word_nat_brel\<close>, we use \<open>refine_weaken\<close> with @{thm word_nat_brel_mono}.\<close>

lemma weakening_example:
  "(mat_rel 2 3 (word_nat_brel 4)
      ===> vec_rel 3 (word_nat_brel 4)
      ===> vec_rel 2 (word_nat_brel 64)
      ===> vec_rel 2 word_nat_rel)
    (\<lambda>M v w. vec_add_w (mat_vec_mul_w M v) w)
    (\<lambda>M v w. vec_add (mat_vec_mul M v) w)"
  apply refine_start
  \<comment> \<open>Direct \<open>refine_step\<close> would fail: result relation is \<open>word_nat_rel\<close> but rule gives \<open>word_nat_brel\<close>.
     We use weakening to bridge the gap.\<close>
  apply (refine_weaken add: vec_add_refine)
   apply (refine_weaken add: mat_vec_mul_refine)
  apply refine_solve+
  apply refine_mono \<comment> \<open>Proves \<open>vec_rel 2 (word_nat_brel (2*(3*4*4))) \<le> vec_rel 2 word_nat_rel\<close>
                        using @{thm vec_rel_mono} and @{thm word_nat_brel_mono}\<close>
  done

unbundle no lifting_syntax

end
