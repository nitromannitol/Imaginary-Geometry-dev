import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform geometric coefficient bounds on the analytic circle family.
The coefficients are the actual Cauchy coefficients on a fixed larger
circle, so the same finite truncation works for every chart. -/

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory Filter Topology
open scoped NNReal BigOperators

namespace IGBlueprint.Lib.N76_1AnalyticCoefficients

/-- A map bounded by `B` on a disk of radius `R > 1` has a single sequence
of coefficients, uniformly geometrically bounded and recovering the map
on the closed unit disk. -/
theorem exists_coefficients {f : ℂ → ℂ} {R : ℝ≥0} (hR : 1<(R:ℝ))
    (hd : DifferentiableOn ℂ f (closedBall 0 (R:ℝ))) {B : ℝ} (hB : 0≤B)
    (hbound : ∀ z∈closedBall 0 (R:ℝ), ‖f z‖≤B) :
    ∃ c : ℕ→ℂ, (∀ n,‖c n‖≤B*(R:ℝ)⁻¹^n) ∧
      ∀ z : ℂ, ‖z‖≤1 → HasSum (fun n=>z^n*c n) (f z) := by
  let p := cauchyPowerSeries f 0 R
  let c : ℕ→ℂ := fun n=>p n (fun _=>1)
  have hR0 : 0<(R:ℝ) := lt_trans zero_lt_one hR
  have hs : ∀ θ : ℝ, circleMap 0 (R:ℝ) θ∈closedBall 0 (R:ℝ) := by
    intro θ
    exact sphere_subset_closedBall (circleMap_mem_sphere 0 R.coe_nonneg θ)
  have hc : Continuous (fun θ : ℝ=>‖f (circleMap 0 R θ)‖) :=
    (hd.continuousOn.comp_continuous (continuous_circleMap _ _) hs).norm
  have hi : (∫ θ : ℝ in 0..2*Real.pi,‖f (circleMap 0 R θ)‖)≤B*(2*Real.pi) := by
    calc
      _ ≤ ∫ θ : ℝ in 0..2*Real.pi,B := intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (hc.intervalIntegrable _ _) (intervalIntegrable_const) (fun θ _=>hbound _ (hs θ))
      _ = _ := by rw [intervalIntegral.integral_const]; simp [mul_comm]
  have hp : ∀ n, ‖p n‖≤B*(R:ℝ)⁻¹^n := by
    intro n
    have he := norm_cauchyPowerSeries_le f 0 (R:ℝ) n
    dsimp [p]
    rw [abs_of_pos hR0] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.2 hR0.le) _))
    calc
      _ ≤ (2*Real.pi)⁻¹*(B*(2*Real.pi)) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = B := by field_simp [Real.pi_ne_zero]
  refine ⟨c,fun n=>?_,fun z hz=>?_⟩
  · have he := (p n).le_opNorm (fun _=> (1:ℂ))
    have he' : ‖c n‖≤‖p n‖ := by simpa [c] using he
    exact he'.trans (hp n)
  · have he := hd.hasFPowerSeriesOnBall (show 0<R from by exact_mod_cast hR0)
    have hzR : z∈Metric.eball (0:ℂ) R := by
      rw [Metric.eball_coe,mem_ball,dist_zero_right]
      exact hz.trans_lt hR
    have hsum := he.hasSum_sub hzR
    have hval : ∀ n, cauchyPowerSeries f 0 R n (fun _=>z-0)=z^n*c n := by
      intro n
      simp [c,p,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,mul_comm]
    simpa only [hval] using hsum

/-- The tail of the common truncation is geometric, uniformly for all
unit-disk parameters. -/
theorem uniform_tail {c : ℕ→ℂ} {q B : ℝ} (hq : 0≤q) (hq1 : q<1) (hB : 0≤B)
    (hc : ∀ n,‖c n‖≤B*q^n) {f : ℂ→ℂ}
    (hf : ∀ z : ℂ,‖z‖≤1→HasSum (fun n=>z^n*c n) (f z))
    (N : ℕ) (z : ℂ) (hz : ‖z‖≤1) :
    ‖f z-∑ n∈Finset.range N,z^n*c n‖≤B*q^N/(1-q) := by
  have hb (n : ℕ) : ‖z^n*c n‖≤B*q^n := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)).trans (by simpa using hc n)
  rw [←dist_eq_norm,dist_comm,dist_eq_norm]
  exact norm_sub_le_of_geometric_bound_of_hasSum hq1 hb (hf z hz) N

end IGBlueprint.Lib.N76_1AnalyticCoefficients

#print axioms IGBlueprint.Lib.N76_1AnalyticCoefficients.exists_coefficients
#print axioms IGBlueprint.Lib.N76_1AnalyticCoefficients.uniform_tail
