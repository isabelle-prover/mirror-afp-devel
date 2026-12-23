theory Surface_Orientation_Examples
  imports Surface_Isometry_Examples
begin

section \<open>Orientation reversal\<close>

text \<open>Reflecting the first parameter has Jacobian minus one. Unlike a
  half-turn of the parameter plane, it reverses orientation. We first prove
  the transformation laws for an arbitrary regular patch, then specialize
  them to spheres, where the curvature is nonzero.\<close>

definition parameter_reflection :: "surface_parameter \<Rightarrow> surface_parameter" where
  "parameter_reflection p = vector [-p$1, p$2]"

lemma parameter_reflection_bounded_linear:
  "bounded_linear parameter_reflection"
  unfolding linear_conv_bounded_linear[symmetric]
  by (unfold_locales;
    simp add: parameter_reflection_def vec_eq_iff forall_2 vector_def algebra_simps)

lemma parameter_reflection_derivative:
  "frechet_derivative parameter_reflection (at p) = parameter_reflection"
  by (rule bounded_linear.frechet_derivative[OF parameter_reflection_bounded_linear])

lemma parameter_reflection_smooth:
  "3-smooth_on U parameter_reflection"
  unfolding smooth_on_def
  using bounded_linear.higher_differentiable_on[OF parameter_reflection_bounded_linear]
  by blast

lemma parameter_reflection_involution:
  "parameter_reflection (parameter_reflection p) = p"
  by (simp add: parameter_reflection_def vec_eq_iff forall_2 vector_def)

lemma parameter_reflection_jacobian:
  "parameter_jacobian parameter_reflection p = -1"
  by (simp add: parameter_jacobian_def parameter_reflection_derivative
    parameter_reflection_def vector_def axis_def)

subsection \<open>Reflection of any regular patch\<close>

context regular_surface_patch
begin

lemma reflection_coordinate_change:
  "surface_coordinate_change U X (parameter_reflection -` U) parameter_reflection"
proof
  show "open (parameter_reflection -` U)"
    by (rule continuous_open_vimage[OF open_domain])
      (intro continuous_intros bounded_linear.continuous[OF parameter_reflection_bounded_linear])
  show "3-smooth_on (parameter_reflection -` U) parameter_reflection"
    by (rule parameter_reflection_smooth)
  show "parameter_reflection ` (parameter_reflection -` U) \<subseteq> U" by auto
  show "parameter_jacobian parameter_reflection p \<noteq> 0"
    if "p \<in> parameter_reflection -` U" for p
    by (simp add: parameter_reflection_jacobian)
qed

lemma reflected_patch_regular:
  "regular_surface_patch (parameter_reflection -` U) (X \<circ> parameter_reflection)"
  by (rule surface_coordinate_change.composite_regular[OF reflection_coordinate_change])

lemma reflection_local_isometry:
  "surface_local_isometry (parameter_reflection -` U) (X \<circ> parameter_reflection)
    U X parameter_reflection"
  by (rule surface_coordinate_change.pullback_local_isometry[OF reflection_coordinate_change])

lemma reflection_inverse_local_isometry:
  "surface_local_isometry U X (parameter_reflection -` U)
    (X \<circ> parameter_reflection) parameter_reflection"
  by (rule surface_local_isometry.inverse_local_isometry[OF reflection_local_isometry])
    (auto simp: parameter_reflection_involution intro: parameter_reflection_smooth)

lemma reflected_gauss_map:
  assumes "parameter_reflection p \<in> U"
  shows "gauss_map (X \<circ> parameter_reflection) p = -gauss_map X (parameter_reflection p)"
  using surface_coordinate_change.gauss_map_pullback[OF reflection_coordinate_change, of p]
    assms by (simp add: parameter_reflection_jacobian)

lemma reflected_second_form:
  assumes "parameter_reflection p \<in> U"
  shows "second_fundamental_form (X \<circ> parameter_reflection) p a b =
    -second_fundamental_form X (parameter_reflection p)
      (parameter_reflection a) (parameter_reflection b)"
  using surface_coordinate_change.second_form_pullback[OF reflection_coordinate_change, of p a b]
    assms by (simp add: parameter_reflection_jacobian parameter_reflection_derivative)

theorem reflected_curvature:
  assumes "parameter_reflection p \<in> U"
  shows "gaussian_curvature (X \<circ> parameter_reflection) p =
    gaussian_curvature X (parameter_reflection p)"
  using surface_local_isometry.theorema_egregium[OF reflection_local_isometry, of p]
    assms by simp

end

subsection \<open>Nonzero curvature on reflected sphere patches\<close>

context sphere_radius_patch
begin

theorem reflected_spherical_curvature:
  assumes "parameter_reflection p \<in> U"
  shows "gaussian_curvature (X \<circ> parameter_reflection) p = 1 / radius^2"
  by (simp add: reflected_curvature[OF assms] spherical_curvature[OF assms])

end

text \<open>For the latitude parametrization the reflection preserves the
  domain. The normal now points inward and the second fundamental form is
  the first fundamental form, while Gaussian curvature is still one.\<close>

lemma parameter_reflection_sphere_domain:
  "parameter_reflection p \<in> sphere_domain \<longleftrightarrow> p \<in> sphere_domain"
  by (simp add: sphere_domain_def parameter_reflection_def vector_def)

lemma reflected_sphere_gauss_map:
  assumes p: "p \<in> sphere_domain"
  shows "gauss_map (sphere_patch \<circ> parameter_reflection) p =
    -sphere_patch (parameter_reflection p)"
  by (simp add: p parameter_reflection_sphere_domain
    sphere_gauss_map sphere_surface.reflected_gauss_map)

lemma reflected_sphere_second_form:
  assumes p: "p \<in> sphere_domain"
  shows "second_fundamental_form (sphere_patch \<circ> parameter_reflection) p a b =
    first_fundamental_form (sphere_patch \<circ> parameter_reflection) p a b"
proof -
  have rp: "parameter_reflection p \<in> sphere_domain"
    using p by (simp add: parameter_reflection_sphere_domain)
  show ?thesis
    using surface_coordinate_change.metric_pullback[OF
      sphere_surface.reflection_coordinate_change, of p a b] p
    by (simp add: sphere_surface.reflected_second_form[OF rp] sphere_second_form[OF rp]
      parameter_reflection_sphere_domain parameter_reflection_derivative)
qed

theorem reflected_sphere_curvature:
  assumes p: "p \<in> sphere_domain"
  shows "gaussian_curvature (sphere_patch \<circ> parameter_reflection) p = 1"
  by (simp add: p parameter_reflection_sphere_domain
    sphere_curvature sphere_surface.reflected_curvature)

end
