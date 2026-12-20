import IGBlueprint.RadialMarkov
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N20_0

/-- The stationary gap density is smooth and positive in the sided interval,
with logarithmic derivative twice the gap drift divided by the variance. -/
theorem gapDensity_pos (q ρ μ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : 0 < gapDensity q ρ μ x := by
  unfold gapDensity
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
    (by linarith [hx.2])) _)

theorem continuous_gapDensity {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) : Continuous (gapDensity q ρ μ) := by
  unfold gapDensity
  exact (continuous_const.mul continuous_id).rexp.mul
    ((Real.continuous_sin.comp (continuous_id.div_const 2)).rpow_const (fun _ => Or.inr (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hq.le)))

theorem contDiffOn_gapDensity {q ρ μ : ℝ} : ContDiffOn ℝ ⊤ (gapDensity q ρ μ) (Ioo 0 (2 * π)) := by
  unfold gapDensity
  apply ContDiffOn.mul (by fun_prop)
  apply ContDiffOn.rpow_const_of_ne (by fun_prop)
  intro x hx
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'

theorem hasDerivAt_gapDensity {q ρ μ : ℝ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) :
    HasDerivAt (gapDensity q ρ μ)
      (gapDensity q ρ μ x * ((ρ + 2) / q * Real.cot (x / 2) - 2 * μ)) x := by
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have h₁ := ((hasDerivAt_id x).const_mul (-2 * μ)).exp
  have h₂ := (((hasDerivAt_id x).div_const 2).sin).rpow_const (p := 2 * (ρ + 2) / q) (Or.inl hs.ne')
  refine (h₁.mul h₂).congr_deriv ?_
  simp only [id_eq, one_mul, mul_one, gapDensity, Real.cot_eq_cos_div_sin]
  rw [Real.rpow_sub hs, Real.rpow_one]
  field_simp
  ring

/-- The frozen measure obtained by normalizing this density is well defined
as a probability measure, supported in the open gap interval. -/
theorem gapLaw_probability {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    IsProbabilityMeasure (gapLaw q ρ μ) ∧ (gapLaw q ρ μ) (Ioo 0 (2 * π))ᶜ = 0 := by
  let ν := weight (volume.restrict (Ioo 0 (2 * π))) (gapDensity q ρ μ)
  let D := gapDensity q ρ μ
  have hDc := continuous_gapDensity (μ := μ) hq hρ
  have hD : Integrable D (volume.restrict (Ioo 0 (2 * π))) :=
    (hDc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hν : ν univ = ∫⁻ x in Ioo 0 (2 * π), ENNReal.ofReal (D x) := by
    simp [ν, D, weight, withDensity_apply _ MeasurableSet.univ]
  have hfin : ν univ ≠ ⊤ := by
    rw [hν]
    exact (lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self _))
      (show (∫⁻ x in Ioo 0 (2 * π), ENNReal.ofReal |D x|) < ∞ from by
        simpa only [← Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm D).1 hD.hasFiniteIntegral)).ne
  have hpos : ν univ ≠ 0 := by
    rw [hν, ← pos_iff_ne_zero, lintegral_pos_iff_support hDc.measurable.ennreal_ofReal]
    have hs : Ioo 0 (2 * π) ⊆ Function.support (fun x => ENNReal.ofReal (D x)) := fun x hx =>
      ENNReal.ofReal_ne_zero_iff.2 (gapDensity_pos q ρ μ hx)
    apply lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith [Real.pi_pos])
  have he : gapLaw q ρ μ = (ν univ)⁻¹ • ν := rfl
  refine ⟨⟨?_⟩, ?_⟩
  · rw [he, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]
  · rw [he, Measure.smul_apply, show ν (Ioo 0 (2 * π))ᶜ = 0 by
      dsimp [ν, weight]
      rw [withDensity_apply _ measurableSet_Ioo.compl, Measure.restrict_restrict measurableSet_Ioo.compl,
        compl_inter_self, Measure.restrict_empty, lintegral_zero_measure], smul_zero]

end IGBlueprint.Lib.N20_0
