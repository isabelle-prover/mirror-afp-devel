theory Multiset_Extra
  imports "HOL-Library.Multiset_Order"
begin

lemma one_le_countE:
  assumes "1 \<le> count M x"
  obtains M' where "M = add_mset x M'"
  using assms
  by (meson count_greater_eq_one_iff multi_member_split)

lemma two_le_countE:
  assumes "2 \<le> count M x"
  obtains M' where "M = add_mset x (add_mset x M')"
  using assms
  by (metis Suc_1 Suc_eq_plus1_left Suc_leD add.right_neutral count_add_mset multi_member_split
      not_in_iff not_less_eq_eq)

lemma three_le_countE:
  assumes "3 \<le> count M x"
  obtains M' where "M = add_mset x (add_mset x (add_mset x M'))"
  using assms
  by (metis One_nat_def Suc_1 Suc_leD add_le_cancel_left count_add_mset numeral_3_eq_3 plus_1_eq_Suc
      two_le_countE)

lemma one_step_implies_multp\<^sub>H\<^sub>O_strong:
  fixes A B J K :: "_ multiset"
  defines "J \<equiv> B - A" and "K \<equiv> A - B"
  assumes "J \<noteq> {#}" "\<forall>k \<in># K. \<exists>x \<in># J. R k x"
  shows "multp\<^sub>H\<^sub>O R A B"
  unfolding multp\<^sub>H\<^sub>O_def
proof (intro conjI allI impI)

  show "A \<noteq> B"
    using assms
    by force
next
  fix y
  assume "count B y < count A y"

  then show "\<exists>x. R y x \<and> count A x < count B x"
    using assms
    by (metis in_diff_count)
qed

lemma multp_singleton_right [simp]:
  assumes "transp R"
  shows "multp R M {#x#} \<longleftrightarrow> (\<forall>y \<in># M. R y x)"
proof (rule iffI)

  show "\<forall>y \<in># M. R y x \<Longrightarrow> multp R M {#x#}"
    using one_step_implies_multp[of "{#x#}" _ R "{#}", simplified] .
next

  show "multp R M {#x#} \<Longrightarrow> \<forall>y \<in># M. R y x"
    using multp_implies_one_step[OF \<open>transp R\<close>]
    by (smt (verit, del_insts) add_0 set_mset_add_mset_insert set_mset_empty single_is_union
        singletonD)
qed

lemma multp_singleton_left [simp]:
  assumes "transp R"
  shows "multp R {#x#} M \<longleftrightarrow> ({#x#} \<subset># M \<or> (\<exists>y \<in># M. R x y))"
proof (rule iffI)

  show "{#x#} \<subset># M \<or> (\<exists>y \<in># M. R x y) \<Longrightarrow> multp R {#x#} M"
  proof (elim disjE bexE)

    show "{#x#} \<subset># M \<Longrightarrow> multp R {#x#} M"
      by (simp add: subset_implies_multp)
  next

    show "\<And>y. y \<in># M \<Longrightarrow> R x y \<Longrightarrow> multp R {#x#} M"
      using one_step_implies_multp[of M "{#x#}" R "{#}", simplified]
      by force
  qed
next

  show "multp R {#x#} M \<Longrightarrow> {#x#} \<subset># M \<or> (\<exists>y \<in># M. R x y)"
    using multp_implies_one_step[OF \<open>transp R\<close>, of "{#x#}" M]
    by (metis (no_types, opaque_lifting) add_cancel_right_left subset_mset.gr_zeroI
        subset_mset.less_add_same_cancel2 union_commute union_is_single union_single_eq_member)
qed

lemma multp_singleton_singleton [simp]: "transp R \<Longrightarrow> multp R {#x#} {#y#} \<longleftrightarrow> R x y"
  using multp_singleton_right[of R "{#x#}" y]
  by simp

lemma multp_subset_supersetI: "transp R \<Longrightarrow> multp R A B \<Longrightarrow> C \<subseteq># A \<Longrightarrow> B \<subseteq># D \<Longrightarrow> multp R C D"
  by (metis subset_implies_multp subset_mset.antisym_conv2 transpE transp_multp)

lemma multp_double_doubleI:
  assumes "transp R" "multp R A B"
  shows "multp R (A + A) (B + B)"
  using multp_repeat_mset_repeat_msetI[OF \<open>transp R\<close> \<open>multp R A B\<close>, of 2]
  by (simp add: numeral_Bit0)

lemma multp_implies_one_step_strong:
  fixes A B I J K :: "_ multiset"
  assumes "transp R" "asymp R" "multp R A B"
  defines "J \<equiv> B - A" and "K \<equiv> A - B"
  shows "J \<noteq> {#}" and "\<forall>k \<in># K. \<exists>x \<in># J. R k x"
proof -

  from assms have "multp\<^sub>H\<^sub>O R A B"
    by (simp add: multp_eq_multp\<^sub>H\<^sub>O)

  then show "J \<noteq> {#}" and "\<forall>k \<in># K. \<exists>x \<in># J. R k x"
    using multp\<^sub>H\<^sub>O_implies_one_step_strong[OF \<open>multp\<^sub>H\<^sub>O R A B\<close>]
    by (simp_all add: J_def K_def)
qed

lemma multp_double_doubleD:
  assumes "transp R" "asymp R" "multp R (A + A) (B + B)"
  shows "multp R A B"
proof -

  from assms have
    "B + B - (A + A) \<noteq> {#}"
    "\<forall>k \<in># A + A - (B + B). \<exists>x \<in># B + B - (A + A). R k x"
    using multp_implies_one_step_strong[OF assms]
    by simp_all

  have "multp R (A \<inter># B + (A - B)) (A \<inter># B + (B - A))"
  proof (rule one_step_implies_multp[of "B - A" "A - B" R "A \<inter># B"])

    show "B - A \<noteq> {#}"
      using \<open>B + B - (A + A) \<noteq> {#}\<close>
      by (meson Diff_eq_empty_iff_mset mset_subset_eq_mono_add)
  next

    show "\<forall>k \<in># A - B. \<exists>j \<in># B - A. R k j"
    proof (intro ballI)
      fix x assume "x \<in># A - B"

      then have "x \<in># A + A - (B + B)"
        by (simp add: in_diff_count)

      then obtain y where "y \<in># B + B - (A + A)" "R x y"
        using \<open>\<forall>k \<in># A + A - (B + B). \<exists>x \<in># B + B - (A + A). R k x\<close>
        by auto

      then show "\<exists>j \<in># B - A. R x j"
        by (auto simp: in_diff_count)
    qed
  qed

  moreover have "A = A \<inter># B + (A - B)"
    by (simp add: inter_mset_def)

  moreover have "B = A \<inter># B + (B - A)"
    by (metis diff_intersect_right_idem subset_mset.add_diff_inverse subset_mset.inf.cobounded2)

  ultimately show ?thesis
    by argo
qed

lemma multp_double_double:
  "transp R \<Longrightarrow> asymp R \<Longrightarrow> multp R (A + A) (B + B) \<longleftrightarrow> multp R A B"
  using multp_double_doubleD multp_double_doubleI
  by metis

lemma multp_doubleton_doubleton [simp]:
  "transp R \<Longrightarrow> asymp R \<Longrightarrow> multp R {#x, x#} {#y, y#} \<longleftrightarrow> R x y"
  using multp_double_double[of R "{#x#}" "{#y#}", simplified]
  by simp

lemma multp_single_doubleI: "M \<noteq> {#} \<Longrightarrow> multp R M (M + M)"
  using one_step_implies_multp[of M "{#}" _ M, simplified]
  by simp

lemma mult1_implies_one_step_strong:
  assumes "trans r" "asym r" "(A, B) \<in> mult1 r"
  shows "B - A \<noteq> {#}" and "\<forall>k \<in># A - B. \<exists>j \<in># B - A. (k, j) \<in> r"
proof -

  from \<open>(A, B) \<in> mult1 r\<close> obtain b B' A' where
    B_def: "B = add_mset b B'" and
    A_def: "A = B' + A'" and
    "\<forall>a. a \<in># A' \<longrightarrow> (a, b) \<in> r"
    unfolding mult1_def
    by auto

  have "b \<notin># A'"
    by (meson \<open>\<forall>a. a \<in># A' \<longrightarrow> (a, b) \<in> r\<close> assms(2) asym_onD iso_tuple_UNIV_I)

  then have "b \<in># B - A"
    by (simp add: A_def B_def)

  then show "B - A \<noteq> {#}"
    by auto

  show "\<forall>k \<in># A - B. \<exists>j \<in># B - A. (k, j) \<in> r"
    by (metis A_def B_def \<open>\<forall>a. a \<in># A' \<longrightarrow> (a, b) \<in> r\<close> \<open>b \<in># B - A\<close> \<open>b \<notin># A'\<close> add_diff_cancel_left'
        add_single_right_eq_add_mset diff_diff_add_mset diff_single_trivial)
qed

lemma asymp_multp:
  assumes "asymp R" "transp R"
  shows "asymp (multp R)"
  using asymp_multp\<^sub>H\<^sub>O[OF assms]
  unfolding multp_eq_multp\<^sub>H\<^sub>O[OF assms].

lemma multp_doubleton_singleton: "transp R \<Longrightarrow> multp R {# x, x #} {# y #} \<longleftrightarrow> R x y"
  by (cases "x = y") auto

lemma image_mset_remove1_mset:
  assumes "inj f"
  shows "image_mset f X - {#f a#} = image_mset f (X - {#a#})"
proof (cases "a \<in># X")
  case True

  then obtain X' where "X = add_mset a X'"
    using multi_member_split
    by metis

  then show ?thesis
    by simp
next
  case False

  moreover have "f a \<notin># image_mset f X"
    using False inj_image_mem_iff[OF assms]
    by simp

  ultimately show ?thesis
    by (simp add: diff_single_trivial)
qed

lemma multp\<^sub>D\<^sub>M_map_strong:
  assumes
    f_mono: "monotone_on (set_mset (M1 + M2)) R S f" and
    M1_lt_M2: "multp\<^sub>D\<^sub>M R M1 M2"
  shows "multp\<^sub>D\<^sub>M S (image_mset f M1) (image_mset f M2)"
proof -

  obtain Y X where
    "Y \<noteq> {#}" "Y \<subseteq># M2" and M1_eq: "M1 = M2 - Y + X" and
    ex_y: "\<forall>x. x \<in># X \<longrightarrow> (\<exists>y. y \<in># Y \<and> R x y)"
    using M1_lt_M2[unfolded multp\<^sub>D\<^sub>M_def Let_def mset_map]
    by blast

  let ?fY = "image_mset f Y"
  let ?fX = "image_mset f X"

  show ?thesis
    unfolding multp\<^sub>D\<^sub>M_def
  proof (intro exI conjI)

    show "image_mset f Y \<noteq> {#}"
      using \<open>Y \<noteq> {#}\<close>
      unfolding image_mset_is_empty_iff .
  next

    show "image_mset f Y \<subseteq># image_mset f M2"
      using \<open>Y \<subseteq># M2\<close> image_mset_subseteq_mono
      by metis
  next

    show "image_mset f M1 = image_mset f M2 - ?fY + ?fX"
      using M1_eq[THEN arg_cong, of "image_mset f"] \<open>Y \<subseteq># M2\<close>
      by (metis image_mset_Diff image_mset_union)
  next

    obtain g where y: "\<forall>x. x \<in># X \<longrightarrow> g x \<in># Y \<and> R x (g x)"
      using ex_y
      by moura

    show "\<forall>fx. fx \<in># ?fX \<longrightarrow> (\<exists>fy. fy \<in># ?fY \<and> S fx fy)"
    proof (intro allI impI)
      fix x' assume "x' \<in># ?fX"

      then obtain x where x': "x' = f x" and x_in: "x \<in># X"
        by auto

      then have y_in: "g x \<in># Y" and y_gt: "R x (g x)"
        using y[rule_format, OF x_in]
        by blast+

      moreover have "X \<subseteq># M1"
        using M1_eq
        by simp

      ultimately have "f (g x) \<in># ?fY \<and> S (f x)(f (g x)) "
        using f_mono[THEN monotone_onD, of x "g x"] \<open>Y \<subseteq># M2\<close> \<open>X \<subseteq># M1\<close> x_in
        by (metis imageI in_image_mset mset_subset_eqD union_iff)

      then show "\<exists>fy. fy \<in># ?fY \<and> S x' fy"
        unfolding x'
        by auto
    qed
  qed
qed

lemma multp_map_strong:
  assumes
    transp: "transp R" and
    f_mono: "monotone_on (set_mset (M1 + M2)) R S f" and
    M1_lt_M2: "multp R M1 M2"
  shows "multp S (image_mset f M1) (image_mset f M2)"
  using monotone_on_multp_multp_image_mset[THEN monotone_onD, OF f_mono transp _ _ M1_lt_M2]
  by simp

lemma multp\<^sub>H\<^sub>O_add_mset:
  assumes "asymp R" "transp R" "R x y" "multp\<^sub>H\<^sub>O R X Y"
  shows "multp\<^sub>H\<^sub>O R (add_mset x X) (add_mset y Y)"
  unfolding multp\<^sub>H\<^sub>O_def
proof (intro allI conjI impI)

  show "add_mset x X \<noteq> add_mset y Y"
    using assms(1, 3, 4)
    unfolding multp\<^sub>H\<^sub>O_def
    by (metis asympD count_add_mset lessI less_not_refl)
next
  fix x'
  assume count_x': "count (add_mset y Y) x' < count (add_mset x X) x'"

  show "\<exists>y'. R x' y' \<and> count (add_mset x X) y' < count (add_mset y Y) y'"
  proof (cases "x' = x")
    case True

      then show ?thesis
        using assms
        unfolding multp\<^sub>H\<^sub>O_def
        by (metis count_add_mset irreflpD irreflp_on_if_asymp_on not_less_eq transpE)
    next
      case x'_neq_x: False

      show ?thesis
      proof (cases "y = x'")
        case True

        then show ?thesis
          using assms(1, 3, 4) count_x' x'_neq_x
          unfolding multp\<^sub>H\<^sub>O_def count_add_mset
          by (smt (verit) Suc_lessD asympD)
      next
        case False

        then show ?thesis
          using assms count_x' x'_neq_x
          unfolding multp\<^sub>H\<^sub>O_def count_add_mset
          by (smt (verit, del_insts) irreflpD irreflp_on_if_asymp_on not_less_eq transpE)
      qed
    qed
qed

lemma multp_add_mset:
  assumes "asymp R" "transp R" "R x y" "multp R X Y"
  shows "multp R (add_mset x X) (add_mset y Y)"
  using multp\<^sub>H\<^sub>O_add_mset[OF assms(1-3)] assms(4)
  unfolding multp_eq_multp\<^sub>H\<^sub>O[OF assms(1, 2)]
  by simp

lemma multp_add_mset_one_step:
  assumes "R x y"
  shows "multp R (add_mset x X) (add_mset y X)"
  using assms
  by (metis add_single_right_eq_add_mset empty_iff insert_iff one_step_implies_multp
      set_mset_add_mset_insert set_mset_empty)

lemma multp_add_mset_reflclp:
  assumes "asymp R" "transp R" "R x y" "(multp R)\<^sup>=\<^sup>= X Y"
  shows "multp R (add_mset x X) (add_mset y Y)"
  using
    assms(4)
    multp_add_mset_one_step[of R, OF assms(3)]
    multp_add_mset[OF assms(1-3)]
  by blast

lemma multp_add_same [simp]:
  assumes "asymp R" "transp R"
  shows "multp R (add_mset x X) (add_mset x Y) \<longleftrightarrow> multp R X Y"
  by (meson assms asymp_on_subset irreflp_on_if_asymp_on multp_cancel_add_mset top_greatest)

lemma inj_mset_plus_same: "inj (\<lambda>X :: 'a multiset. X + X)"
proof (unfold inj_def, intro allI impI)
  fix X Y :: "'a multiset"
  assume "X + X = Y + Y"

  then show "X = Y"
  proof (induction X arbitrary: Y)
    case empty

    then show ?case
      by simp
  next
    case (add x X)

    then show ?case
      by (metis diff_single_eq_union diff_union_single_conv single_subset_iff
          subset_mset.add_diff_assoc2 union_iff union_single_eq_member)
  qed
qed

lemma multp_image_less_eq_if_all_less_eq:
   assumes
    asymp: "asymp R" and
    transp: "transp R" and
    all_less_eq: "\<forall>x \<in># X. R\<^sup>=\<^sup>= (f x) (g x)"
  shows "(multp R)\<^sup>=\<^sup>= (image_mset f X) (image_mset g X)"
  using assms
  by(induction X) (auto simp: multp_add_mset multp_add_mset_one_step)

lemma multp_image_less_if_all_less_eq_ex_less:
  assumes
    asymp: "asymp R" and
    transp: "transp R" and
    all_less_eq: "\<forall>x \<in># X. R\<^sup>=\<^sup>= (f x) (g x)" and
    ex_less: "\<exists>x \<in># X. R (f x) (g x)"
  shows "multp R {# f x. x \<in># X #} {# g x. x \<in># X #}"
  using all_less_eq ex_less
proof (induction X)
  case empty

  then show ?case
    by simp
next
  case (add x X)

  show ?case
  proof (cases "\<exists>x \<in># X. R (f x) (g x)")
    case True

    then have "\<forall>x \<in># X. R\<^sup>=\<^sup>= (f x) (g x)" "\<exists>x \<in># X. R (f x) (g x)"
      using add.prems
      by auto

    then have "multp R (image_mset f X) (image_mset g X)"
      using add.IH
      by blast

    then show ?thesis
      using add.prems(1) multp_add_mset[OF asymp transp] multp_add_same[OF asymp transp]
      by auto
  next
    case False

    then have "R (f x) (g x)"
      using add.prems(2)
      by fastforce

    moreover have "\<forall>x \<in># X. f x = g x"
      using False add.prems(1)
      by auto

    ultimately show ?thesis
      by (metis image_mset_add_mset multiset.map_cong0 multp_add_mset_one_step)
  qed
qed

lemma not_reflp_multp\<^sub>D\<^sub>M: "\<not> reflp (multp\<^sub>D\<^sub>M R)"
  unfolding multp\<^sub>D\<^sub>M_def reflp_def
  by force

lemma not_less_empty_multp\<^sub>D\<^sub>M: "\<not> multp\<^sub>D\<^sub>M R X {#}"
  by (simp add: multp\<^sub>D\<^sub>M_def)

lemma not_reflp_multp\<^sub>H\<^sub>O: "\<not> reflp (multp\<^sub>H\<^sub>O R)"
  unfolding multp\<^sub>H\<^sub>O_def reflp_def
  by simp

lemma not_less_empty_multp\<^sub>H\<^sub>O: "\<not> multp\<^sub>H\<^sub>O R X {#}"
  by (simp add: multp\<^sub>H\<^sub>O_def)

lemma not_refl_mult: "\<not> refl (mult R)"
  unfolding refl_on_def mult_def
  by (meson UNIV_I not_less_empty trancl.cases)

lemma not_less_empty_mult: "(X, {#}) \<notin> mult R"
  by (metis mult_def not_less_empty tranclD2)

lemma empty_less_mult: "X \<noteq> {#} \<Longrightarrow> ({#}, X) \<in> mult R"
  using subset_implies_mult
  by force

lemma not_reflp_multp: "\<not> reflp (multp R)"
  using not_refl_mult
  unfolding multp_def reflp_refl_eq
  by blast

lemma empty_less_multp: "X \<noteq> {#} \<Longrightarrow> multp R {#} X"
  by (simp add: subset_implies_multp subset_mset.not_eq_extremum)

lemma not_less_empty_multp: "\<not> multp R X {#}"
  using not_less_empty_mult
  unfolding multp_def
  by blast

lemma trans_mult: "trans (mult r)"
  unfolding mult_def
  using trans_trancl
  by blast

lemma transp_multp: "transp (multp r)"
  using trans_mult
  by (metis multp_def transD transp_onI)

text \<open>The multiset extension of a transitive relation that is wellfounded on a set is wellfounded
  on the multisets over that set.\<close>

lemma wfp_on_multp:
  assumes "transp R" "wfp_on A R"
  shows "wfp_on {M. set_mset M \<subseteq> A} (multp R)"
proof -

  let ?R\<^sub>A = "\<lambda>x y. R x y \<and> x \<in> A \<and> y \<in> A"

  have "wfp (multp ?R\<^sub>A)"
    using wfp_multp assms(2) wfp_on_iff_wfp
    by blast

  then have "wfp_on ((\<lambda>M. M) ` {M. set_mset M \<subseteq> A}) (multp ?R\<^sub>A)"
    by (rule wfp_on_subset) simp

  moreover have "multp ?R\<^sub>A M N"
    if "M \<in> {M. set_mset M \<subseteq> A}" "N \<in> {M. set_mset M \<subseteq> A}" "multp R M N" for M N
  proof -

    obtain I J K where
      N: "N = I + J" and M: "M = I + K" and "J \<noteq> {#}" and K_J: "\<forall>k \<in># K. \<exists>j \<in># J. R k j"
      using multp_implies_one_step[OF assms(1) \<open>multp R M N\<close>]
      by blast

    have "\<forall>k \<in># K. \<exists>j \<in># J. ?R\<^sub>A k j"
      using K_J that(1, 2)
      unfolding M N
      by fastforce

    then show ?thesis
      unfolding M N
      by (rule one_step_implies_multp[OF \<open>J \<noteq> {#}\<close>])
  qed

  ultimately show ?thesis
    by (rule wfp_on_if_convertible_to_wfp_on)
qed

text \<open>The multiset extension along a map that is injective on the elements involved.\<close>

lemma multp_image_mset_image_mset_iff:
  assumes "transp R" "inj_on f (set_mset A \<union> set_mset B)"
  shows "multp R (image_mset f A) (image_mset f B) \<longleftrightarrow> multp (\<lambda>x y. R (f x) (f y)) A B"
  using multp_image_mset_image_msetD[OF _ assms] multp_image_mset_image_msetI[OF _ assms(1)]
  by blast

text \<open>Properties of the multiset extension that are reflected to the relation, via singletons.
  Transitivity is not: the multiset extension of every relation is transitive.\<close>

lemma wfp_if_wfp_multp:
  assumes "wfp (multp R)"
  shows "wfp R"
proof (rule wfp_if_convertible_to_wfp[where f = "\<lambda>x. {#x#}", OF assms])
  fix x y
  assume "R x y"

  then show "multp R {#x#} {#y#}"
    using one_step_implies_multp[of "{#y#}" "{#x#}" R "{#}"]
    by simp
qed

lemma irreflp_if_irreflp_multp:
  assumes "irreflp (multp R)"
  shows "irreflp R"
  using assms one_step_implies_multp[of "{#x#}" "{#x#}" R "{#}" for x]
  unfolding irreflp_on_def
  by auto

lemma asymp_if_asymp_multp:
  assumes "asymp (multp R)"
  shows "asymp R"
  using assms one_step_implies_multp[of "{#y#}" "{#x#}" R "{#}" for x y]
  unfolding asymp_on_def
  by auto

lemma totalp_if_totalp_multp:
  assumes "transp R" "totalp (multp R)"
  shows "totalp R"
  using assms(2) multp_singleton_singleton[OF assms(1)]
  unfolding totalp_on_def
  by (metis UNIV_I single_eq_single)

lemma card_Union_le_sum_mset: "card (\<Union> (f ` set_mset M)) \<le> \<Sum>\<^sub># (image_mset (\<lambda>x. card (f x)) M)"
  by (induction M) (auto intro: order.trans[OF card_Un_le])

lemma size_sum_list_mset: "size (sum_list (Ms :: 'a multiset list)) = sum_list (map size Ms)"
  by (induction Ms) simp_all

lemma image_mset_sum_mset: "image_mset f (\<Sum>\<^sub># MM) = \<Sum>\<^sub># (image_mset (image_mset f) MM)"
  by (induction MM) simp_all

lemma exists_non_empty_multiset [intro]: "\<exists>M. M \<noteq> {#}"
  by (metis empty_not_add_mset)

lemma set_mset_repeat_mset: "set_mset (repeat_mset k M) = (if k = 0 then {} else set_mset M)"
  by (induction k) auto

lemma repeat_mset_subseteq_mono:
  assumes "M \<subseteq># N"
  shows "repeat_mset k M \<subseteq># repeat_mset k N"
  using assms
  by (induction k) (simp_all add: subset_mset.add_mono)

lemma subseteq_coefficient_sum:
  fixes n :: nat
  assumes "i < n" "\<And>j. j < n \<Longrightarrow> 0 < c j"
  shows "M i \<subseteq># (\<Sum>j<n. repeat_mset (c j) (M j))"
proof -

  have "M i \<subseteq># repeat_mset (c i) (M i)"
    using assms(2)[OF assms(1)]
    by (cases "c i") simp_all

  moreover have "repeat_mset (c i) (M i) \<subseteq># (\<Sum>j<n. repeat_mset (c j) (M j))"
    using sum.remove[of "{..<n}" i "\<lambda>j. repeat_mset (c j) (M j)", OF finite_lessThan] assms(1)
    by simp

  ultimately show ?thesis
    by (rule subset_mset.order_trans)
qed

lemma coefficient_sum_subseteq_mono:
  fixes n :: nat
  assumes "\<And>j. j < n \<Longrightarrow> M j \<subseteq># N j"
  shows "(\<Sum>j<n. repeat_mset (c j) (M j)) \<subseteq># (\<Sum>j<n. repeat_mset (c j) (N j))"
  using assms
proof (induction n)
  case 0

  show ?case
    by simp
next
  case (Suc n)

  then show ?case
    using repeat_mset_subseteq_mono[of "M n" "N n" "c n"]
    by (simp add: subset_mset.add_mono)
qed

lemma set_mset_coefficient_sum:
  fixes n :: nat
  assumes "\<And>j. j < n \<Longrightarrow> 0 < c j"
  shows "set_mset (\<Sum>j<n. repeat_mset (c j) (M j)) = (\<Union>j<n. set_mset (M j))"
  using assms
proof (induction n)
  case 0

  show ?case
    by simp
next
  case (Suc n)

  have "set_mset (repeat_mset (c n) (M n)) = set_mset (M n)"
    using Suc.prems[of n]
    by (simp add: set_mset_repeat_mset)

  then show ?case
    using Suc
    by (auto simp: lessThan_Suc)
qed

lemma sum_mset_image_coefficient_sum:
  fixes n :: nat
  shows
    "\<Sum>\<^sub># (image_mset f (\<Sum>j<n. repeat_mset (c j) (M j))) =
      (\<Sum>j<n. repeat_mset (c j) (\<Sum>\<^sub># (image_mset f (M j))))"
proof -

  have repeat: "\<Sum>\<^sub># (image_mset f (repeat_mset k N)) = repeat_mset k (\<Sum>\<^sub># (image_mset f N))"
    for k N
    by (induction k) simp_all

  show ?thesis
    by (induction n) (simp_all add: repeat)
qed

lemma sum_mset_image_coefficient_sum_nat:
  fixes g :: "'a \<Rightarrow> nat" and n :: nat
  shows
    "\<Sum>\<^sub># (image_mset g (\<Sum>j<n. repeat_mset (c j) (M j))) =
      (\<Sum>j<n. c j * \<Sum>\<^sub># (image_mset g (M j)))"
proof -

  have repeat: "\<Sum>\<^sub># (image_mset g (repeat_mset k N)) = k * \<Sum>\<^sub># (image_mset g N)" for k N
    by (induction k) simp_all

  show ?thesis
    by (induction n) (simp_all add: repeat)
qed

end
