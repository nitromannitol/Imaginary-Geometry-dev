import IGBlueprint.Lib.N30_3FinDefs
import IGBlueprint.Lib.N30_2AnnulusCircle
import IGBlueprint.Lib.N39_1

/-!
# Node 30.3: energy across an annulus (`CircleBound`)

If `g` takes the values `α` and `β` on every circle of radius `ρ ∈ (ε, R)` around `x`, then the angular
Poincaré bound for `g - β` gives `(α - β)² ≤ 2π ρ² ∫ ‖∇g‖² dθ` on each circle, so in polar coordinates
`(α - β)² log (R/ε) / (2π) ≤ ∫ ‖∇g‖²`. The energy has the factor `1/(2π)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N30_3FinCir

open IGBlueprint IGBlueprint.Lib.N30_3Fin

/-- One circle: the angular integral of the squared gradient, with the Jacobian. -/
theorem circle_grad {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) {x : ℂ} {ρ α β : ℝ} (hρ : 0 < ρ)
    (ha : ∃ y ∈ Metric.sphere x ρ, g y = α) (hb : ∃ y ∈ Metric.sphere x ρ, g y = β) :
    ENNReal.ofReal ((α - β) ^ 2 / (2 * π) * ρ⁻¹) ≤ ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ *
      ENNReal.ofReal (‖fderiv ℝ g (x + (ρ : ℂ) * Complex.exp (θ * Complex.I))‖ ^ 2) := by
  have hf : ContDiff ℝ 1 fun y => g y - β := hg.sub contDiff_const
  have hfd : ∀ y, fderiv ℝ (fun y => g y - β) y = fderiv ℝ g y := fun y => fderiv_sub_const β
  obtain ⟨y, hy, hya⟩ := ha
  obtain ⟨θ, hθ, hθy⟩ := N30_2AnnulusCircle.exists_circle_angle hρ hy
  have h := N30_2AnnulusCircle.circle_sq_le_energy hf hρ
    (by obtain ⟨w, hw, hwb⟩ := hb; exact ⟨w, hw, sub_eq_zero.2 hwb⟩) hθ
  simp only [hfd, hθy, hya] at h
  set F : ℝ → ℝ := fun t => ‖fderiv ℝ g (circleMap x ρ t)‖ ^ 2 with hF
  have hFc : Continuous F :=
    ((hg.continuous_fderiv one_ne_zero).comp (continuous_circleMap x ρ)).norm.pow 2
  have hpp : -π ≤ π := by linarith [Real.pi_pos]
  have e1 : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ *
      ENNReal.ofReal (‖fderiv ℝ g (x + (ρ : ℂ) * Complex.exp (θ * Complex.I))‖ ^ 2) =
        ENNReal.ofReal (ρ * ∫ t in -π..π, F t) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hρ.le]
    congr 1
    rw [intervalIntegral.integral_of_le hpp, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((hFc.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall fun t => sq_nonneg _)]
    rfl
  rw [e1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hπ := Real.pi_pos
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  calc (α - β) ^ 2 ≤ _ := h
    _ = _ := by ring

theorem circle_bound : CircleBound := by
  intro U g x ε R α β hU hg hgc hε hεR hball ha hb
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hR : 0 < R := hε.trans hεR
  have hπ := Real.pi_pos
  set F : ℂ → ℝ := fun z => ‖fderiv ℝ g z‖ ^ 2 with hF
  have hFc : Continuous F := (hg1.continuous_fderiv one_ne_zero).norm.pow 2
  have hFi : Integrable F := by
    refine hFc.integrable_of_hasCompactSupport ?_
    exact (hgc.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  set A : Set ℂ := {z : ℂ | ‖z - x‖ ∈ Ioo ε R} with hA
  have hAU : A ⊆ U := fun z hz => hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hz.2)
  have hAm : MeasurableSet A := measurableSet_Ioo.preimage
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  have h1 : ENNReal.ofReal ((α - β) ^ 2 / (2 * π) * Real.log (R / ε)) ≤ ENNReal.ofReal (∫ z in A, F z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFi.integrableOn (Eventually.of_forall fun z => sq_nonneg _),
      N39_1.polar_annulus x hε.le (fun z => ENNReal.ofReal (F z)) (hFc.measurable.ennreal_ofReal)]
    have hi : IntervalIntegrable (fun ρ : ℝ => (α - β) ^ 2 / (2 * π) * ρ⁻¹) volume ε R := by
      refine (intervalIntegral.intervalIntegrable_inv (fun ρ hρ => ?_) continuousOn_id).const_mul _
      rw [uIcc_of_le hεR.le] at hρ
      exact (hε.trans_le hρ.1).ne'
    calc ENNReal.ofReal ((α - β) ^ 2 / (2 * π) * Real.log (R / ε))
        = ENNReal.ofReal (∫ ρ in ε..R, (α - β) ^ 2 / (2 * π) * ρ⁻¹) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε hR]
      _ = ∫⁻ ρ in Ioo ε R, ENNReal.ofReal ((α - β) ^ 2 / (2 * π) * ρ⁻¹) := by
          rw [intervalIntegral.integral_of_le hεR.le, integral_Ioc_eq_integral_Ioo]
          refine ofReal_integral_eq_lintegral_ofReal
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le hεR.le).1 hi).mono_set Ioo_subset_Ioc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          have : 0 < ρ := hε.trans hρ.1
          show 0 ≤ (α - β) ^ 2 / (2 * π) * ρ⁻¹
          positivity
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun ρ hρ =>
          circle_grad hg1 (hε.trans hρ.1) (ha ρ hρ) (hb ρ hρ)
  have h2 : (α - β) ^ 2 / (2 * π) * Real.log (R / ε) ≤ ∫ z in A, F z :=
    (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hAm fun z _ => sq_nonneg _)).1 h1
  have h3 : ∫ z in A, F z ≤ ∫ z in U, F z :=
    setIntegral_mono_set hFi.integrableOn (Eventually.of_forall fun z => sq_nonneg _) hAU.eventuallyLE
  show _ ≤ (2 * π)⁻¹ * ∫ z in U, F z
  calc (α - β) ^ 2 * Real.log (R / ε) / (4 * π ^ 2)
      = (2 * π)⁻¹ * ((α - β) ^ 2 / (2 * π) * Real.log (R / ε)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

end IGBlueprint.Lib.N30_3FinCir
