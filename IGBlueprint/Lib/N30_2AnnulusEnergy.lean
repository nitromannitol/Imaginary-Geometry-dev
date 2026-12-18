import IGBlueprint.Lib.N30_2AnnulusCircle
import LQGMetric.Field.MarkovVer2Poinc

/-! Angular Poincaré integrated over the radii of an annulus. A
smooth test vanishing at one point of every intermediate circle has
its weighted local L² norm bounded by its full Dirichlet energy. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Real Complex
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2AnnulusEnergy

open N30_2AnnulusCircle

/-- Polar coordinates with radius on the outside, around an arbitrary
fixed center. -/
theorem lintegral_polar_radius (z : ℂ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w = ∫⁻ r in Ioi (0:ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * F (circleMap z r θ) := by
  have htr : (∫⁻ w, F w) = ∫⁻ w, F (z+w) := by
    symm
    exact lintegral_add_left_eq_self F z
  rw [htr, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · congr 1
    funext r
    congr 1
    funext θ
    rw [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
    simp
  · exact ((ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hF.comp (by
        have he : (fun p : ℝ × ℝ => z+Complex.polarCoord.symm p) = fun p => z+(p.1:ℂ)*(Real.cos p.2+Real.sin p.2*Complex.I) := by
          funext p; rw [Complex.polarCoord_symm_apply]
        rw [he]; fun_prop : Measurable fun p : ℝ × ℝ => z+Complex.polarCoord.symm p))).aemeasurable

/-- A circle crossing the zero set supplies the weighted angular
inequality in nonnegative integral form. -/
theorem angular_lintegral_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∃ w ∈ sphere z r, f w = 0) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (f (circleMap z r θ)^2/r^2) ≤
      ENNReal.ofReal ((2*Real.pi)^2) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖fderiv ℝ f (circleMap z r θ)‖^2) := by
  let e (θ : ℝ) := ‖fderiv ℝ f (circleMap z r θ)‖^2
  have he : Continuous e := ((hf.continuous_fderiv one_ne_zero).comp (continuous_circleMap z r)).norm.pow 2
  have he0 : 0 ≤ ∫ θ in -Real.pi..Real.pi, e θ := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => sq_nonneg _)
  have hlin : ENNReal.ofReal (∫ θ in -Real.pi..Real.pi, e θ) = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (e θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (he.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (ae_of_all _ fun _ => sq_nonneg _)]
  calc
    _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((2*Real.pi) * ∫ α in -Real.pi..Real.pi, e α) := by
      refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      have h := circle_sq_le_energy hf hr hzero (Ioo_subset_Icc_self hθ)
      change _ ≤ (2*Real.pi)*r^2 * ∫ α in -Real.pi..Real.pi, e α at h
      calc
        _ ≤ (2*Real.pi)*r^2 * ∫ α in -Real.pi..Real.pi, e α := h
        _ = _ := by ring
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
      rw [show Real.pi - -Real.pi = 2*Real.pi by ring, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi),hlin,
        pow_two, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi)]
      simp only [e]
      ac_rfl

/-- The annulus weighted Dirichlet estimate, with a fixed numerical
constant independent of its center, radii and zero set. -/
theorem annulus_lintegral_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℂ} {a b : ℝ} (ha : 0 < a)
    (hzero : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, f w = 0) :
    ∫⁻ w in {w : ℂ | ‖w-z‖ ∈ Ioo a b}, ENNReal.ofReal (f w^2/‖w-z‖^2) ≤
      ENNReal.ofReal ((2*Real.pi)^2) * ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ f w‖^2) := by
  let D := {w : ℂ | ‖w-z‖ ∈ Ioo a b}
  let F (w : ℂ) := ENNReal.ofReal (f w^2/‖w-z‖^2)
  let G (w : ℂ) := ENNReal.ofReal (‖fderiv ℝ f w‖^2)
  have hD : MeasurableSet D := (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((hf.continuous.pow 2).measurable.div
    ((continuous_id.sub continuous_const).norm.pow 2).measurable)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (((hf.continuous_fderiv one_ne_zero).norm.pow 2).measurable)
  change ∫⁻ w in D, F w ≤ _ * ∫⁻ w, G w
  rw [← lintegral_indicator hD,lintegral_polar_radius z (hF.indicator hD),lintegral_polar_radius z hG]
  have hpol : Measurable fun p : ℝ × ℝ => circleMap z p.1 p.2 := by unfold circleMap; fun_prop
  have hmeas : Measurable (fun r : ℝ => ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * G (circleMap z r θ)) :=
    Measurable.lintegral_prod_right' ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hG.comp hpol))
  rw [← lintegral_const_mul _ hmeas]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  change (∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * D.indicator F (circleMap z r θ)) ≤
    ENNReal.ofReal ((2*Real.pi)^2) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * G (circleMap z r θ)
  have hr' : 0 < r := hr
  have hnorm (θ : ℝ) : ‖circleMap z r θ-z‖ = r := by simp [abs_of_pos hr']
  by_cases h : r ∈ Ioo a b
  · have heq : (fun θ => D.indicator F (circleMap z r θ)) = fun θ => ENNReal.ofReal (f (circleMap z r θ)^2/r^2) := by
      funext θ
      rw [indicator_of_mem (show circleMap z r θ ∈ D by change ‖circleMap z r θ-z‖ ∈ Ioo a b; rwa [hnorm])]
      change ENNReal.ofReal (f (circleMap z r θ)^2/‖circleMap z r θ-z‖^2) = _
      rw [hnorm]
    rw [show (fun θ => ENNReal.ofReal r * D.indicator F (circleMap z r θ)) =
      (fun θ => ENNReal.ofReal r * ENNReal.ofReal (f (circleMap z r θ)^2/r^2)) from
      funext fun θ => congrArg (ENNReal.ofReal r * ·) (congrFun heq θ)]
    have hmeasF : Measurable (fun θ => ENNReal.ofReal (f (circleMap z r θ)^2/r^2)) := ENNReal.measurable_ofReal.comp (((hf.continuous.comp (continuous_circleMap z r)).pow 2).div_const _).measurable
    have hmeasG : Measurable (fun θ => G (circleMap z r θ)) := hG.comp (continuous_circleMap z r).measurable
    rw [lintegral_const_mul _ hmeasF,lintegral_const_mul _ hmeasG]
    calc
      _ ≤ ENNReal.ofReal r * (ENNReal.ofReal ((2*Real.pi)^2) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap z r θ)) :=
        mul_le_mul_of_nonneg_left (angular_lintegral_le hf hr' (hzero r h)) zero_le
      _ = _ := by ac_rfl
  · have heq : (fun θ => D.indicator F (circleMap z r θ)) = 0 := by
      funext θ
      exact indicator_of_notMem (show circleMap z r θ ∉ D by change ‖circleMap z r θ-z‖ ∉ Ioo a b; rwa [hnorm]) F
    have heq' : (fun θ => ENNReal.ofReal r * D.indicator F (circleMap z r θ)) = 0 := by
      funext θ
      rw [congrFun heq θ,Pi.zero_apply,mul_zero]
    rw [heq']
    change (∫⁻ θ in Ioo (-Real.pi) Real.pi, (0:ℝ≥0∞)) ≤ _
    rw [lintegral_zero]
    exact zero_le

end IGBlueprint.Lib.N30_2AnnulusEnergy
