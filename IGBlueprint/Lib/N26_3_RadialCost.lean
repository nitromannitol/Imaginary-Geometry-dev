import IGBlueprint.Lib.N26_3_Types
import IGBlueprint.Lib.N30_2AnnulusEnergy

/-! 26.3: the energy on one circle joining the values zero and one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem radial_cost {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∃ w ∈ Metric.sphere z r, f w = 0)
    (hone : ∃ w ∈ Metric.sphere z r, f w = 1) :
    ENNReal.ofReal (r⁻¹ / (2 * Real.pi)) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
        ENNReal.ofReal (‖fderiv ℝ f (circleMap z r θ)‖^2) := by
  obtain ⟨w, hw, h1⟩ := hone
  obtain ⟨θ, hθ, hθw⟩ := N30_2AnnulusCircle.exists_circle_angle hr hw
  have hle := N30_2AnnulusCircle.circle_sq_le_energy hf hr hzero hθ
  rw [hθw, h1, one_pow] at hle
  have hEc : Continuous (fun t => ‖fderiv ℝ f (circleMap z r t)‖^2) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_circleMap z r)).norm.pow 2
  have h2 : r⁻¹ / (2 * Real.pi) ≤
      r * ∫ α in -Real.pi..Real.pi, ‖fderiv ℝ f (circleMap z r α)‖^2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi), inv_le_iff_one_le_mul₀ hr]
    refine hle.trans_eq ?_
    ring
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.ofReal_mul hr.le, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioo (-Real.pi) Real.pi))
      (hEc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (ae_of_all _ fun t => sq_nonneg _)]
  exact (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hEc.measurable)).symm

end IGBlueprint.Lib.N26_3
