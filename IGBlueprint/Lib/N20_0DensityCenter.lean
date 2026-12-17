import IGBlueprint.Lib.N20_0Density

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Real ENNReal

namespace IGBlueprint.Lib.N20_0

/-- Centering a smooth interior test under the frozen normalized density is
exactly centering its product with the density on an enclosing interval. -/
theorem density_centered_of_gapLaw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 2 * π)
    (hg : ∀ x ∉ Ioo a b, g x = 0) (hmean : ∫ x, g x ∂gapLaw q ρ μ = 0) :
    ∫ x in a..b, g x * gapDensity q ρ μ x = 0 := by
  let D := gapDensity q ρ μ
  let J := Ioo (0 : ℝ) (2 * π)
  let ν := weight (volume.restrict J) D
  have hN : gapLaw q ρ μ = (ν univ)⁻¹ • ν := rfl
  have hP := (gapLaw_probability (μ := μ) hq hρ).1
  have hmass := hP.measure_univ
  rw [hN, Measure.smul_apply, smul_eq_mul] at hmass
  have hν₀ : ν univ ≠ 0 := fun h => by simp [h] at hmass
  have hνtop : ν univ ≠ ⊤ := fun h => by simp [h] at hmass
  have hscale : ((ν univ)⁻¹).toReal ≠ 0 := (ENNReal.toReal_pos (by simp [hνtop]) (by simp [hν₀])).ne'
  rw [hN, MeasureTheory.integral_smul_measure, smul_eq_mul, mul_eq_zero] at hmean
  have hmean' : ∫ x, g x ∂ν = 0 := hmean.resolve_left hscale
  have hDc := continuous_gapDensity (μ := μ) hq hρ
  have he : ∫ x, g x ∂ν = ∫ x in J, g x * D x := by
    change (∫ x, g x ∂(volume.restrict J).withDensity (fun x => ENNReal.ofReal (D x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hDc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with x hx
    rw [ENNReal.toReal_ofReal (gapDensity_pos q ρ μ hx).le, smul_eq_mul, mul_comm]
  have hsub : Ioo a b ⊆ J := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hsmall : (∫ x in Ioo a b, g x * D x) = ∫ x in J, g x * D x :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
      (fun x hx => by rw [hg x hx.2, zero_mul])).symm
  rw [he] at hmean'
  rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  exact hsmall.trans hmean'

end IGBlueprint.Lib.N20_0
