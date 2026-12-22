(*  Title:      Gelfond_Schneider/Integer_Kernels/Integer_Kernel_Bounds.thy
*)

section \<open>Quantitative nonzero integer kernel vectors for underdetermined matrices\<close>

theory Integer_Kernel_Bounds
  imports
    "Jordan_Normal_Form.Determinant"
    "Linear_Inequalities.Mixed_Integer_Solutions"
begin

lemma det_zero_of_zero_row:
  fixes A :: "'a :: comm_ring_1 mat"
  assumes A: "A \<in> carrier_mat n n"
  assumes k: "k < n"
  assumes row0: "Matrix.row A k = 0\<^sub>v n"
  shows "det A = 0"
proof -
  have rows: "(\<lambda>i. Matrix.row A i) \<in> {0..<n} \<rightarrow> carrier_vec n"
    using A by auto
  have eqA: "A = mat\<^sub>r n n (\<lambda>i. if i = k then 0\<^sub>v n else Matrix.row A i)"
    by (rule eq_rowI) (use A k row0 in auto)
  show ?thesis
    using eqA det_row_0[OF k rows] by presburger
qed

lemma exists_nonzero_int_kernel_vec_rectangular:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes hpq: "p < q"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p"
proof -
  define B where "B \<equiv> A @\<^sub>r 0\<^sub>m (q - p) q"
  have B: "B \<in> carrier_mat q q"
    unfolding B_def using A
    by (metis add_diff_cancel_left' carrier_append_rows hpq less_imp_add_positive zero_carrier_mat)
  have row0: "Matrix.row B p = 0\<^sub>v q"
    using A B hpq by (intro eq_vecI) (auto simp: B_def append_rows_def)
  have detB0: "det B = 0"
    by (rule det_zero_of_zero_row[OF B hpq row0])
  from det_0_iff_vec_prod_zero[OF B] detB0
  obtain x where x: "x \<in> carrier_vec q" "x \<noteq> 0\<^sub>v q" "B *\<^sub>v x = 0\<^sub>v q"
    by auto
  have Ax0: "A *\<^sub>v x = 0\<^sub>v p"
  proof -
    have "A *\<^sub>v x = vec_first (A *\<^sub>v x @\<^sub>v (0\<^sub>m (q - p) q *\<^sub>v x)) p"
      using A x by (force simp: vec_first_def)
    also have "\<dots> = vec_first (B *\<^sub>v x) p"
      unfolding B_def by (simp add: mat_mult_append[OF A zero_carrier_mat x(1)])
    also have "\<dots> = 0\<^sub>v p"
      using x(3) by (simp add: hpq order_less_imp_le)
    finally show ?thesis .
  qed
  show ?thesis
    using x Ax0 by blast
qed

lemma le_zero_and_neg_le_zero_imp_zero:
  fixes v :: "int vec"
  assumes v: "v \<in> carrier_vec n"
  assumes le0: "v \<le> 0\<^sub>v n"
  assumes neg_le0: "- v \<le> 0\<^sub>v n"
  shows "v = 0\<^sub>v n"
  using assms by (intro eq_vecI; force simp add: less_eq_vec_def)

lemma inj_on_vec_of_list_fixed_length:
  "inj_on (vec_of_list :: 'a list \<Rightarrow> 'a vec) {xs. length xs = n}"
  by (meson inj_on_inverseI list_vec)

theorem exists_ne_zero_int_vec_bounded_kernel:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes hpq: "p < q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and>
             x \<in> Bounded_vec (int (q + 1) * det_bound_hadamard q (max 1 Bnd))"
proof -
  obtain w i where w: "w \<in> carrier_vec q" "w \<noteq> 0\<^sub>v q" "A *\<^sub>v w = 0\<^sub>v p" and i: "i < q" "w $ i \<noteq> 0"
    using exists_nonzero_int_kernel_vec_rectangular[OF A hpq] by force
  have ABnd': "A \<in> Bounded_mat (max 1 Bnd)"
    using ABnd Bounded_mat_mono max.cobounded2 by blast
  have negA: "- A \<in> carrier_mat p q"
    using A by auto
  have A1Bnd: "A @\<^sub>r - A \<in> Bounded_mat (max 1 Bnd)"
    using A ABnd'
    by (auto simp: Bounded_mat_elements_mat elements_mat_append_rows)
  have b1Bnd: "(0\<^sub>v p @\<^sub>v 0\<^sub>v p :: int vec) \<in> Bounded_vec (max 1 Bnd)"
    by (auto simp: Bounded_vec_def)
  have A1: "A @\<^sub>r - A \<in> carrier_mat (p + p) q"
    using A negA by auto
  have b1: "(0\<^sub>v p @\<^sub>v 0\<^sub>v p :: int vec) \<in> carrier_vec (p + p)"
    by auto
  have sol_nonstrict: "(A @\<^sub>r - A) *\<^sub>v w \<le> (0\<^sub>v p @\<^sub>v 0\<^sub>v p :: int vec)"
    using w A by (simp add: mat_mult_append[OF A negA])
  show ?thesis
  proof (cases "0 < w $ i")
    case True
    have A2: "mat_of_row (- unit_vec q i :: int vec) \<in> carrier_mat 1 q"
      using i by auto
    have A2Bnd: "mat_of_row (- unit_vec q i :: int vec) \<in> Bounded_mat (max 1 Bnd)"
      using i by (auto simp: Bounded_mat_def mat_of_row_def)
    have b2: "(0\<^sub>v 1 :: int vec) \<in> carrier_vec 1"
      by auto
    have b2Bnd: "(0\<^sub>v 1 :: int vec) \<in> Bounded_vec (max 1 Bnd)"
      by (simp add: Bounded_vec_def)
    have "mat_of_row (- unit_vec q i :: int vec) *\<^sub>v w <\<^sub>v (0\<^sub>v 1 :: int vec)"
      using less_vec_def True i(1) w(1) by fastforce
    then obtain x where x: "x \<in> carrier_vec q" "(A @\<^sub>r - A) *\<^sub>v x \<le> (0\<^sub>v p @\<^sub>v 0\<^sub>v p)" 
                "mat_of_row (- unit_vec q i) *\<^sub>v x <\<^sub>v (0\<^sub>v 1)"
                "x \<in> Bounded_vec (int (q + 1) * det_bound_hadamard q (max 1 Bnd))"
      using small_integer_solution[OF det_bound_hadamard A1 A2 b1 b2 A1Bnd b1Bnd A2Bnd b2Bnd
        w(1) sol_nonstrict]
      by auto
    have Ax_le: "A *\<^sub>v x \<le> 0\<^sub>v p" and neg_Ax_le: "- A *\<^sub>v x \<le> 0\<^sub>v p"
      using x(1-2) A negA
      by (auto simp: append_rows_le)
    have Ax0: "A *\<^sub>v x = 0\<^sub>v p"
      using A Ax_le le_zero_and_neg_le_zero_imp_zero neg_Ax_le x(1) by force
    have xi_neg: "(mat_of_row (- unit_vec q i :: int vec) *\<^sub>v x) $ 0 < 0"
      using less_vecD x(3) by force
    then have x0: "x \<noteq> 0\<^sub>v q"
      using i x by force
    show ?thesis
      using x x0 Ax0 by blast
  next
    case False
    then have wi_neg: "w $ i < 0"
      using i by linarith
    have A2: "mat_of_row (unit_vec q i :: int vec) \<in> carrier_mat 1 q"
      using i by auto
    have A2Bnd: "mat_of_row (unit_vec q i :: int vec) \<in> Bounded_mat (max 1 Bnd)"
      using i by (auto simp: Bounded_mat_def mat_of_row_def)
    have b2: "(0\<^sub>v 1 :: int vec) \<in> carrier_vec 1"
      by auto
    have b2Bnd: "(0\<^sub>v 1 :: int vec) \<in> Bounded_vec (max 1 Bnd)"
      by (simp add: Bounded_vec_def)
    have "mat_of_row (unit_vec q i :: int vec) *\<^sub>v w <\<^sub>v (0\<^sub>v 1 :: int vec)"
      using less_vec_def False i(1) w wi_neg by fastforce
    then obtain x where x: "x \<in> carrier_vec q" "(A @\<^sub>r - A) *\<^sub>v x \<le> (0\<^sub>v p @\<^sub>v 0\<^sub>v p)"
                "mat_of_row (unit_vec q i) *\<^sub>v x <\<^sub>v (0\<^sub>v 1)"
                "x \<in> Bounded_vec (int (q + 1) * det_bound_hadamard q (max 1 Bnd))"
      using small_integer_solution[OF det_bound_hadamard A1 A2 b1 b2 A1Bnd b1Bnd A2Bnd b2Bnd
        w(1) sol_nonstrict]
      by auto
    have Ax_le: "A *\<^sub>v x \<le> 0\<^sub>v p" and neg_Ax_le: "- A *\<^sub>v x \<le> 0\<^sub>v p"
      using x A negA by (auto simp: append_rows_le)
    have Ax0: "A *\<^sub>v x = 0\<^sub>v p"
      using A Ax_le neg_Ax_le x(1) 
      by (intro le_zero_and_neg_le_zero_imp_zero) auto
    have xi_neg: "(mat_of_row (unit_vec q i :: int vec) *\<^sub>v x) $ 0 < 0"
      using less_vecD[OF x(3) b2, of 0] by simp
    have x0: "x \<noteq> 0\<^sub>v q"
      using i xi_neg x(1) by force
    show ?thesis
      using x x0 Ax0 by blast
  qed
qed

text \<open>A counting form of Siegel's lemma. The bound can be selected to suit
  a particular auxiliary-polynomial construction.\<close>

lemma shifted_product_bounds:
  fixes a x C B :: int
  assumes ab: "\<bar>a\<bar> \<le> B" and x0: "0 \<le> x" and xC: "x \<le> C"
  shows "0 \<le> a * x - min 0 a * C \<and> a * x - min 0 a * C \<le> B * C"
proof (cases "a < 0")
  case True
  then have ident: "a * x - min 0 a * C = (-a) * (C-x)"
    by (simp add: algebra_simps)
  have "0 \<le> (-a) * (C-x)" using True xC by (intro mult_nonneg_nonneg) auto
  moreover have "(-a) * (C-x) \<le> B * C"
    using True ab x0 xC by (intro mult_mono) auto
  ultimately show ?thesis unfolding ident by blast
next
  case False
  then have ident: "a * x - min 0 a * C = a * x" by simp
  have "0 \<le> a * x" using False x0 by (intro mult_nonneg_nonneg) auto
  moreover have "a * x \<le> B * C"
    using False ab x0 xC by (intro mult_mono) auto
  ultimately show ?thesis unfolding ident by blast
qed

theorem exists_ne_zero_int_vec_bounded_kernel_card_sharp:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes ppos: "0 < p"
  assumes hpq: "p < q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  assumes count: "Suc (q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and>
    x \<in> Bounded_vec (int C)"
proof -
  define B where "B \<equiv> nat (max 1 Bnd)"
  define M where "M \<equiv> int q * int B * int C"

  let ?L = "{xs :: int list. set xs \<subseteq> {0..int C} \<and> length xs = q}"
  let ?S = "vec_of_list ` ?L"
  let ?K = "{ys :: int list. set ys \<subseteq> {0..M} \<and> length ys = p}"
  let ?R = "vec_of_list ` ?K"
  let ?f = "\<lambda>x. vec p (\<lambda>u. \<Sum>j<q. A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C)"

  have B_int: "int B = max 1 Bnd"
    unfolding B_def by simp
  have C_pos: "0 < C"
    using count unfolding B_def by (cases C) auto
  have card_C_interval: "card {0..int C} = Suc C"
    by simp
  have finL: "finite ?L"
    by (rule finite_lists_length_eq) simp
  have injL: "inj_on vec_of_list ?L"
    by (meson inj_on_inverseI list_vec)
  have cardL: "card ?L = Suc C ^ q"
    using card_C_interval by (simp add: card_lists_length_eq)
  have finS: "finite ?S"
    using finL by simp
  have cardS: "card ?S = Suc C ^ q"
    using cardL injL by (simp add: card_image)

  have M_card: "card {0..M} = Suc (q * B * C)"
    by (simp add: M_def nat_add_distrib nat_mult_distrib)
  have finR: "finite ?R"
    using finite_lists_length_eq by blast
  have injK: "inj_on vec_of_list ?K"
    by (meson inj_on_inverseI list_vec)
  then have cardR: "card ?R = Suc (q * B * C) ^ p"
    by (metis (lifting) ext M_card card_image card_lists_length_eq finite_atLeastAtMost_int)
  have S_props: "x \<in> carrier_vec q \<and> (\<forall>j<q. 0 \<le> x $ j \<and> x $ j \<le> int C)" if xS: "x \<in> ?S" for x
    using xS by force
  have image_sub: "?f ` ?S \<subseteq> ?R"
  proof
    fix y
    assume ymem: "y \<in> ?f ` ?S"
    then obtain x where xS: "x \<in> ?S" and y_def: "y = ?f x"
      by blast
    then have x_carrier: "x \<in> carrier_vec q" and x_bounds: "\<forall>j<q. 0 \<le> x $ j \<and> x $ j \<le> int C"
      using S_props[OF xS] by blast+
    have y_carrier: "y \<in> carrier_vec p"
      unfolding y_def by simp
    have y_bounds: "y $ u \<in> {0..M}" if up: "u < p" for u
    proof -
      have term_bounds: "0 \<le> A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C \<and>
          A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C \<le> int B * int C"
        if j: "j < q" for j
      proof -
        have ab: "\<bar>A $$ (u,j)\<bar> \<le> int B"
          using ABnd A up j by (force simp: Bounded_mat_def B_int)
        have xb: "0 \<le> x $ j" "x $ j \<le> int C"
          using x_bounds j by auto
        show ?thesis
          using shifted_product_bounds[OF ab xb] by blast
      qed
      have term_nonneg: "0 \<le> (\<Sum>j<q. A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C)"
        by (intro sum_nonneg) (use term_bounds in auto)
      have y_nonneg: "0 \<le> y $ u"
        unfolding y_def using up term_nonneg by simp
      have term_le: "(\<Sum>j<q. A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C) \<le>
          (\<Sum>j<q. int B * int C)"
        by (intro sum_mono) (use term_bounds in auto)
      have y_le: "y $ u \<le> M"
        unfolding y_def M_def using up term_le by simp
      show ?thesis using y_nonneg y_le by simp
    qed
    define ys where "ys \<equiv> map (\<lambda>u. y $ u) [0..<p]"
    have ys_mem: "ys \<in> ?K"
      unfolding ys_def using y_bounds by auto
    have "vec_of_list ys = y"
      using y_carrier ys_def by auto
    then show "y \<in> ?R"
      using ys_mem by blast
  qed
  have "card ?R < card ?S"
    using count cardR cardS unfolding B_def by simp
  then have "card (?f ` ?S) < card ?S"
    using card_mono dual_order.strict_trans2 finR image_sub by blast
  with pigeonhole obtain x y 
    where xS: "x \<in> ?S" and yS: "y \<in> ?S" and "x \<noteq> y" and img_eq: "?f x = ?f y"
    unfolding inj_on_def by blast
  have x_carrier: "x \<in> carrier_vec q" 
    and x_bounds: "\<forall>j<q. 0 \<le> x $ j \<and> x $ j \<le> int C"
    and y_carrier: "y \<in> carrier_vec q" 
    and y_bounds: "\<forall>j<q. 0 \<le> y $ j \<and> y $ j \<le> int C"
  using S_props xS yS by blast+
  obtain i where i: "i < q" "x $ i \<noteq> y $ i"
    using x_carrier y_carrier \<open>x \<noteq> y\<close> by force
  define z where "z \<equiv> x - y"
  have z_carrier: "z \<in> carrier_vec q"
    unfolding z_def using x_carrier y_carrier by auto
  have z_nz: "z \<noteq> 0\<^sub>v q"
    using i z_def by (metis index_minus_vec index_zero_vec right_minus_eq)
  have Ay_carrier: "A *\<^sub>v y \<in> carrier_vec p"
    by (rule mult_mat_vec_carrier[OF A y_carrier])
  have Axy: "A *\<^sub>v x = A *\<^sub>v y"
  proof (rule eq_vecI)
    fix u assume up: "u < dim_vec (A *\<^sub>v y)"
    have up_p: "u < p" using A y_carrier up by simp
    have "(?f x) $ u = (?f y) $ u" using img_eq by simp
    then show "(A *\<^sub>v x) $ u = (A *\<^sub>v y) $ u"
      using A x_carrier y_carrier up_p
      by (simp add: atLeast0LessThan scalar_prod_def sum_subtractf)
  next
    show "dim_vec (A *\<^sub>v x) = dim_vec (A *\<^sub>v y)"
      using A x_carrier y_carrier by simp
  qed
  then have Az0: "A *\<^sub>v z = 0\<^sub>v p"
    using Ay_carrier by (simp add: z_def mult_minus_distrib_mat_vec[OF A x_carrier y_carrier])
  have z_bnd: "z \<in> Bounded_vec (int C)"
    unfolding Bounded_vec_def z_def using x_bounds y_bounds y_carrier by fastforce
  show ?thesis
    using z_carrier z_nz Az0 z_bnd by blast
qed

theorem exists_ne_zero_int_vec_bounded_kernel_card:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes ppos: "0 < p"
  assumes hpq: "p < q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  assumes count: "Suc (2 * q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and>
    x \<in> Bounded_vec (int C)"
proof -
  have le: "Suc (q * nat (max 1 Bnd) * C) ^ p \<le>
    Suc (2 * q * nat (max 1 Bnd) * C) ^ p"
    by (intro power_mono) simp_all
  have "Suc (q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
    using le count by linarith
  from exists_ne_zero_int_vec_bounded_kernel_card_sharp[OF A ppos hpq ABnd this]
  show ?thesis .
qed

corollary exists_ne_zero_int_vec_bounded_kernel_linear:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes ppos: "0 < p"
  assumes hpq: "2 * p \<le> q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and> x \<in> Bounded_vec (2 * int q * max 1 Bnd)"
proof -
  define B where "B \<equiv> nat (max 1 Bnd)"
  define C where "C \<equiv> 2 * q * B"
  have B_int: "int B = max 1 Bnd"
    unfolding B_def by simp
  have C_pos: "0 < C"
    unfolding C_def B_def using ppos hpq by simp
  have C_sq_lt: "Suc (C ^ 2) < Suc C ^ 2"
    using C_pos by (simp add: power2_eq_square)
  with ppos have "Suc (C ^ 2) ^ p < (Suc C ^ 2) ^ p"
    by (intro power_strict_mono) auto
  also have "\<dots> = Suc C ^ (2 * p)"
    by (simp add: power_mult)
  also have "\<dots> \<le> Suc C ^ q"
    using hpq C_pos by (intro power_increasing) auto
  finally have count: "Suc (2 * q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
    unfolding C_def B_def by (simp add: power2_eq_square algebra_simps)
  from exists_ne_zero_int_vec_bounded_kernel_card[OF A ppos _ ABnd count] hpq ppos
  show ?thesis
    unfolding C_def using B_int by simp
qed


lemma siegel_exponent_count:
  fixes p q M :: nat
  assumes ppos: "0 < p" and hpq: "p < q" and Mpos: "0 < M"
  defines "C \<equiv> nat \<lfloor>(real M) powr (real p / real (q-p))\<rfloor>"
  shows "(M * C + 1) ^ p < (C + 1) ^ q"
proof -
  let ?r = "real M powr (real p / real (q-p))"
  have gap: "0 < q-p" using hpq by simp
  have r_nonneg: "0 \<le> ?r" using Mpos by simp
  have r_floor: "?r < real (C+1)"
    unfolding C_def using r_nonneg floor_correct[of ?r] by linarith
  have r_power: "?r ^ (q-p) = (real M) ^ p"
    using Mpos gap by (simp add: powr_powr flip: powr_realpow)
  have "?r ^ (q-p) < real (C+1) ^ (q-p)"
    using r_floor gap by (intro power_strict_mono) auto
  then have r_strict: "(real M)^p < real (C+1) ^ (q-p)"
    using r_power by simp
  have Mone: "1 \<le> M" using Mpos by simp
  have MC: "M*C+1 \<le> M*(C+1)" using Mone by (simp add: algebra_simps)
  have le_nat: "(M*C+1)^p \<le> (M*(C+1))^p"
    using MC by (intro power_mono) simp_all
  have "(real (M*C+1))^p \<le> real (M*(C+1))^p"
    using of_nat_mono[OF le_nat] by simp
  also have "... = real M ^ p * real (C+1)^p"
    by (simp only: of_nat_mult power_mult_distrib)
  also have "... < real (C+1) ^ (q-p) * real (C+1)^p"
    using r_strict by auto
  also have "... = real (C+1)^q"
    using hpq by (simp flip: power_add)
  finally have real_lt: "(real (M*C+1))^p < real (C+1)^q" .
  have "real ((M*C+1)^p) < real ((C+1)^q)"
    using real_lt by simp
  then show ?thesis by (simp only: of_nat_less_iff)
qed

theorem exists_ne_zero_int_vec_bounded_kernel_exponent:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
    and ppos: "0 < p" and hpq: "p < q"
    and ABnd: "A \<in> Bounded_mat Bnd"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and>
    A *\<^sub>v x = 0\<^sub>v p \<and>
    (\<forall>j<q. real_of_int (\<bar>x $ j\<bar>) \<le> (real q * of_int (max 1 Bnd)) powr (p / real (q-p)))"
proof -
  define M where "M \<equiv> q * nat (max 1 Bnd)"
  define R where "R \<equiv> real M powr (real p / real (q-p))"
  define C where "C \<equiv> nat \<lfloor>R\<rfloor>"
  have Mpos: "0 < M" unfolding M_def using hpq ppos by simp
  have count_M: "(M * C + 1)^p < (C+1)^q"
    unfolding C_def R_def
    by (rule siegel_exponent_count[OF ppos hpq Mpos])
  have count: "Suc (q * nat (max 1 Bnd) * C)^p < Suc C^q"
    using count_M unfolding M_def by simp
  obtain x where x: "x \<in> carrier_vec q" "x \<noteq> 0\<^sub>v q"
    "A *\<^sub>v x = 0\<^sub>v p" "x \<in> Bounded_vec (int C)"
    using exists_ne_zero_int_vec_bounded_kernel_card_sharp[OF A ppos hpq ABnd count]
    by blast
  have floor_le: "real C \<le> R"
    unfolding C_def using Mpos by (simp add: R_def of_nat_floor)
  have R_eq: "R = (real q * (of_int (max 1 Bnd) :: real)) powr (real p / real (q-p))"
    unfolding R_def M_def by simp
  show ?thesis
  proof (intro exI conjI allI impI)
    show "x \<in> carrier_vec q" "x \<noteq> 0\<^sub>v q" "A *\<^sub>v x = 0\<^sub>v p"
      using x by auto
    fix j assume j: "j < q"
    have int_bound: "\<bar>x $ j\<bar> \<le> int C"
      using x j by (simp add: Bounded_vec_def)
    have "real_of_int (\<bar>x $ j\<bar>) \<le> C"
      using int_bound by simp
    also have "... \<le> R" by (rule floor_le)
    finally show "real_of_int \<bar>x $ j\<bar> \<le> (real q * of_int (max 1 Bnd)) powr (p / real (q-p))"
      unfolding R_eq .
  qed
qed

end
