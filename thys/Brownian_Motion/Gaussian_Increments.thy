theory Gaussian_Increments
  imports "Kolmogorov_Chentsov.Kolmogorov_Chentsov" "HOL-Probability.Distributions"
begin

section \<open>Normal laws for increments\<close>

text \<open>HOL-Probability's @{const normal_density} takes a standard deviation, not a variance.
  The zero-variance case is a point mass; no zero-standard-deviation density is used.
  The negative-variance branch makes this a total measure-valued function, but
  subsequent theorems about Gaussian increments will assume nonnegative variances.\<close>

definition centered_normal :: "real \<Rightarrow> real measure" where
  "centered_normal v =
    (if v \<le> 0 then return borel 0
     else density lborel (normal_density 0 (sqrt v)))"

lemma centered_normal_zero [simp]: "centered_normal 0 = return borel 0"
  by (simp add: centered_normal_def)

lemma centered_normal_nonpositive [simp]:
  "v \<le> 0 \<Longrightarrow> centered_normal v = return borel 0"
  by (simp add: centered_normal_def)

lemma prob_space_centered_normal [intro]: "prob_space (centered_normal v)"
proof (cases "v \<le> 0")
  case True
  then show ?thesis by (simp add: centered_normal_def prob_space_return)
next
  case False
  then have sigma: "0 < sqrt v" by simp
  show ?thesis
    using False sigma by (simp add: centered_normal_def prob_space_normal_density)
qed

lemma sets_centered_normal [simp]: "sets (centered_normal v) = sets borel"
  by (simp add: centered_normal_def)

lemma centered_normal_scale:
  assumes c: "0 < c" and v: "0 \<le> v"
  shows "distr (centered_normal (c * v)) borel (\<lambda>x. x / sqrt c) =
    centered_normal v"
proof (cases "v = 0")
  case True
  show ?thesis using c True by (simp add: distr_return)
next
  case False
  with v have pos: "0 < v" by simp
  have cv: "0 < c * v" using c pos by simp
  have prob: "prob_space (centered_normal (c * v))"
    by (rule prob_space_centered_normal)
  have sigma: "0 < sqrt (c * v)" using cv by simp
  have alpha: "1 / sqrt c \<noteq> 0" using c by simp
  have identity: "distr (centered_normal (c * v)) lborel id =
    centered_normal (c * v)"
    unfolding id_def by (rule distr_id2) (simp add: centered_normal_def cv)
  have initial: "distributed (centered_normal (c * v)) lborel id
    (normal_density 0 (sqrt (c * v)))"
    using identity cv by (simp add: distributed_def centered_normal_def)
  have scaled: "distributed (centered_normal (c * v)) lborel
    (\<lambda>x. 0 + (1 / sqrt c) * id x)
    (normal_density (0 + (1 / sqrt c) * 0)
      (\<bar>1 / sqrt c\<bar> * sqrt (c * v)))"
    by (rule prob_space.normal_density_affine[OF prob initial sigma alpha])
  have simplified: "distributed (centered_normal (c * v)) lborel
    (\<lambda>x. x / sqrt c) (normal_density 0 (sqrt v))"
    using scaled c v by (simp add: real_sqrt_mult)
  have eq_borel: "distr (centered_normal (c * v)) borel (\<lambda>x. x / sqrt c) =
    distr (centered_normal (c * v)) lborel (\<lambda>x. x / sqrt c)"
    by (rule distr_cong) simp_all
  have density_eq: "distr (centered_normal (c * v)) lborel
    (\<lambda>x. x / sqrt c) = centered_normal v"
    using distributed_distr_eq_density[OF simplified] pos
    by (simp add: centered_normal_def)
  show ?thesis using eq_borel density_eq by simp
qed

lemma integrable_centered_normal_moment:
  assumes "0 \<le> v"
  shows "integrable (centered_normal v) (\<lambda>x. x^k)"
proof (cases "v = 0")
  case True
  then show ?thesis
    by (intro integrableI_bounded) (simp_all add: nn_integral_return)
next
  case False
  with assms have "0 < v" by simp
  then show ?thesis
    using integrable_normal_moment[of "sqrt v" 0 k]
    by (simp add: centered_normal_def integrable_density)
qed

lemma centered_normal_mean:
  assumes "0 \<le> v"
  shows "(\<integral>x. x \<partial>centered_normal v) = 0"
proof (cases "v = 0")
  case True
  then show ?thesis by (simp add: integral_return)
next
  case False
  with assms have "0 < v" by simp
  then have "0 < sqrt v" by simp
  then show ?thesis
    using \<open>0 < v\<close> integral_normal_moment_nz_1[of "sqrt v" 0]
    by (simp add: centered_normal_def integral_density)
qed

lemma centered_normal_fourth_moment:
  assumes "0 \<le> v"
  shows "(\<integral>x. x^4 \<partial>centered_normal v) = 3 * v^2"
proof (cases "v = 0")
  case True
  then show ?thesis by (simp add: integral_return)
next
  case False
  with assms have v: "0 < v" by simp
  then have sigma: "0 < sqrt v" by simp
  have "(\<integral>x. x^4 \<partial>centered_normal v) =
        (\<integral>x. normal_density 0 (sqrt v) x * x^4 \<partial>lborel)"
    using v by (simp add: centered_normal_def integral_density)
  also have "... = 3 * v^2"
    using integral_normal_moment_even[OF sigma, of 0 2]
    by (simp add: power2_eq_square fact_numeral)
  finally show ?thesis .
qed

lemma centered_normal_fourth_nn_integral:
  assumes v: "0 \<le> v"
  shows "(\<integral>\<^sup>+x. ennreal (x^4) \<partial>centered_normal v) = ennreal (3 * v^2)"
proof (cases "v = 0")
  case True
  then show ?thesis
    by (simp add: centered_normal_def nn_integral_return)
next
  case False
  with v have pos: "0 < v" by simp
  then have sigma: "0 < sqrt v" by simp
  have integrable: "integrable lborel (\<lambda>x. normal_density 0 (sqrt v) x * x^4)"
    using integrable_normal_moment[OF sigma, of 0 4] by simp
  have "(\<integral>\<^sup>+x. ennreal (x^4) \<partial>centered_normal v) =
    (\<integral>\<^sup>+x. ennreal (normal_density 0 (sqrt v) x * x^4) \<partial>lborel)"
    using pos by (simp add: centered_normal_def nn_integral_density ennreal_mult')
  also have "... = (\<integral>x. normal_density 0 (sqrt v) x * x^4 \<partial>lborel)"
    by (rule nn_integral_eq_integral) (auto intro: integrable)
  also have "... = 3 * v^2"
    using integral_normal_moment_even[OF sigma, of 0 2]
    by (simp add: power2_eq_square fact_numeral)
  finally show ?thesis .
qed

lemma centered_normal_add_positive:
  assumes prob: "prob_space M"
    and indep: "prob_space.indep_var M borel X borel Y"
    and measurable_X: "X \<in> borel_measurable M"
    and measurable_Y: "Y \<in> borel_measurable M"
    and v: "0 < v" and w: "0 < w"
    and X: "distr M borel X = centered_normal v"
    and Y: "distr M borel Y = centered_normal w"
  shows "distr M borel (\<lambda>z. X z + Y z) = centered_normal (v + w)"
proof -
  interpret P: prob_space M by (rule prob)
  have eq_X: "distr M lborel X = distr M borel X"
    by (rule distr_cong) (simp_all add: measurable_X)
  have eq_Y: "distr M lborel Y = distr M borel Y"
    by (rule distr_cong) (simp_all add: measurable_Y)
  have distributed_X: "distributed M lborel X (normal_density 0 (sqrt v))"
    using X v measurable_X
    by (simp add: distributed_def centered_normal_def eq_X)
  have distributed_Y: "distributed M lborel Y (normal_density 0 (sqrt w))"
    using Y w measurable_Y
    by (simp add: distributed_def centered_normal_def eq_Y)
  have distributed_sum: "distributed M lborel (\<lambda>z. X z + Y z)
    (normal_density 0 (sqrt (v + w)))"
    using P.add_indep_normal[OF indep _ _ distributed_X distributed_Y]
      v w
    by (simp add: power2_eq_square)
  have eq_sum: "distr M borel (\<lambda>z. X z + Y z) =
      distr M lborel (\<lambda>z. X z + Y z)"
    by (rule distr_cong) (simp_all add: measurable_X measurable_Y)
  show ?thesis
    using distributed_distr_eq_density[OF distributed_sum] v w
    by (simp add: centered_normal_def eq_sum)
qed

lemma centered_normal_add:
  assumes prob: "prob_space M"
    and indep: "prob_space.indep_var M borel X borel Y"
    and measurable_X: "X \<in> borel_measurable M"
    and measurable_Y: "Y \<in> borel_measurable M"
    and v: "0 \<le> v" and w: "0 \<le> w"
    and X: "distr M borel X = centered_normal v"
    and Y: "distr M borel Y = centered_normal w"
  shows "distr M borel (\<lambda>z. X z + Y z) = centered_normal (v + w)"
proof (cases "v = 0")
  case True
  have ae: "AE z in M. X z = 0"
  proof (rule AE_distrD[OF measurable_X])
    have ae_zero: "AE x in return borel (0::real). x = 0"
      by (subst AE_return) (auto simp: Measurable.pred_def)
    have law0: "distr M borel X = return borel 0" using X True by simp
    show "AE x in distr M borel X. x = 0"
      using ae_zero by (simp only: law0)
  qed
  have eq: "distr M borel (\<lambda>z. X z + Y z) = distr M borel Y"
    by (rule distr_cong_AE[OF refl refl])
       (use ae measurable_X measurable_Y in \<open>auto intro: borel_measurable_add\<close>)
  show ?thesis using True Y eq by simp
next
  case v_pos: False
  show ?thesis
  proof (cases "w = 0")
    case True
    have ae: "AE z in M. Y z = 0"
    proof (rule AE_distrD[OF measurable_Y])
      have ae_zero: "AE y in return borel (0::real). y = 0"
        by (subst AE_return) (auto simp: Measurable.pred_def)
      have law0: "distr M borel Y = return borel 0" using Y True by simp
      show "AE y in distr M borel Y. y = 0"
        using ae_zero by (simp only: law0)
    qed
    have eq: "distr M borel (\<lambda>z. X z + Y z) = distr M borel X"
      by (rule distr_cong_AE[OF refl refl])
         (use ae measurable_X measurable_Y in \<open>auto intro: borel_measurable_add\<close>)
    show ?thesis using True X eq by simp
  next
    case False
    with v_pos v w have "0 < v" "0 < w" by auto
    then show ?thesis
      by (rule centered_normal_add_positive[OF prob indep measurable_X measurable_Y _ _ X Y])
  qed
qed

end
