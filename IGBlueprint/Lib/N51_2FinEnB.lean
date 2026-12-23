import IGBlueprint.Lib.N51_2FinEnA
import IGBlueprint.Lib.MathlibAll

/-!
# Node 51.2, the length–area estimate: a fan of segments

`fan`: let `Φ` be a holomorphic map of the strip into itself with `Re Φ < α` near the top line (apart from one
point) and `Re Φ ≥ β + 2 exp π` at `ξ₀`.  Then the integral of `‖Φ'‖² τ ^ (-c)` over the part of the band
`{α < Re Φ < β}` in the cone above `ξ₀` is at least a constant times `(β - α)²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

/-- The point with coordinates `a`, `τ`. -/
def pnt (a τ : ℝ) : ℂ := ⟨a, τ⟩

theorem continuous_pnt : Continuous fun p : ℝ × ℝ => pnt p.1 p.2 :=
  Complex.equivRealProdCLM.symm.continuous

theorem pnt_eq (a τ : ℝ) : pnt a τ = (a : ℂ) + τ * Complex.I := by
  apply Complex.ext <;> simp [pnt]

/-- The density of the area of the band. -/
def dens (Φ : ℂ → ℂ) (α β : ℝ) : ℂ → ℝ≥0∞ :=
  (band Φ α β).indicator fun ξ => ENNReal.ofReal (‖deriv Φ ξ‖ ^ 2)

theorem measurable_dens {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (α β : ℝ) : Measurable (dens Φ α β) :=
  Measurable.indicator ((measurable_deriv Φ).norm.pow_const 2).ennreal_ofReal (isOpen_band hd α β).measurableSet

/-- The distance to the boundary of the strip. -/
theorem start_bound {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (hm : MapsTo Φ Strip Strip) {ξ ζ : ℂ}
    {m : ℝ} (hm0 : 0 < m) (h1 : m ≤ ξ.im) (h2 : m ≤ π - ξ.im) (h : ‖ζ - ξ‖ ≤ m / 2) :
    (Φ ξ).re - 2 * Real.exp π ≤ (Φ ζ).re := by
  have hin : ∀ z ∈ Metric.closedBall ξ (m / 2), Metric.closedBall z (m / 4) ⊆ Strip := by
    intro z hz w hw
    rw [mem_closedBall_iff_norm] at hz hw
    have e1 := (Complex.abs_im_le_norm (z - ξ)).trans hz
    have e2 := (Complex.abs_im_le_norm (w - z)).trans hw
    rw [Complex.sub_im, abs_le] at e1 e2
    exact ⟨by linarith [e1.1, e2.1], by linarith [e1.2, e2.2]⟩
  have hsub : ∀ z ∈ Metric.closedBall ξ (m / 2), z ∈ Strip := fun z hz =>
    hin z hz (Metric.mem_closedBall_self (by linarith))
  have h3 := (convex_closedBall ξ (m / 2)).norm_image_sub_le_of_norm_deriv_le (f := Φ) (C := Real.exp π / (m / 4))
    (fun z hz => hd.differentiableAt (isOpen_Strip.mem_nhds (hsub z hz)))
    (fun z hz => norm_deriv_strip hd hm (by linarith) (hin z hz))
    (Metric.mem_closedBall_self (by linarith)) (mem_closedBall_iff_norm.2 h)
  have h4 : Real.exp π / (m / 4) * ‖ζ - ξ‖ ≤ 2 * Real.exp π := by
    calc Real.exp π / (m / 4) * ‖ζ - ξ‖ ≤ Real.exp π / (m / 4) * (m / 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * Real.exp π := by field_simp; ring
  have h5 := (Complex.abs_re_le_norm (Φ ζ - Φ ξ)).trans (h3.trans h4)
  rw [Complex.sub_re, abs_le] at h5
  linarith [h5.1]

/-- The weight along a segment of the fan. -/
theorem weight_tail {c τ₀ m : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ < π)
    (hm : m = min τ₀ (π - τ₀)) :
    ∫⁻ τ in Ioo (τ₀ + m / 4) π, ENNReal.ofReal (τ ^ c / (τ - τ₀)) ≤ ENNReal.ofReal (9 * π / c) := by
  have hπ : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hm0 : 0 < m := by rw [hm]; exact lt_min hτ₀ (by linarith)
  have hπc : π ^ c ≤ π := by
    simpa using Real.rpow_le_rpow_of_exponent_le hπ hc1
  rcases le_total τ₀ (π - τ₀) with h | h
  · have em : m = τ₀ := by rw [hm, min_eq_left h]
    have hint : IntervalIntegrable (fun τ : ℝ => 5 * τ ^ (c - 1)) volume 0 π :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 5
    calc ∫⁻ τ in Ioo (τ₀ + m / 4) π, ENNReal.ofReal (τ ^ c / (τ - τ₀))
        ≤ ∫⁻ τ in Ioo (τ₀ + m / 4) π, ENNReal.ofReal (5 * τ ^ (c - 1)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun τ hτ => ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 < τ := by linarith [hτ.1]
          have h2 : 0 < τ - τ₀ := by linarith [hτ.1]
          rw [Real.rpow_sub_one h1.ne', div_le_iff₀ h2, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h1]
          have h3 : τ ≤ 5 * (τ - τ₀) := by linarith [hτ.1]
          have h4 := Real.rpow_nonneg h1.le c
          nlinarith
      _ ≤ ∫⁻ τ in Ioc 0 π, ENNReal.ofReal (5 * τ ^ (c - 1)) :=
          lintegral_mono_set fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
      _ = ENNReal.ofReal (∫ τ in (0 : ℝ)..π, 5 * τ ^ (c - 1)) := by
          rw [intervalIntegral.integral_of_le Real.pi_pos.le, ofReal_integral_eq_lintegral_ofReal]
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).1 hint
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            exact mul_nonneg (by norm_num) (Real.rpow_nonneg hτ.1.le _)
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
            Real.zero_rpow hc0.ne', sub_zero, mul_div_assoc', div_le_div_iff_of_pos_right hc0]
          linarith [Real.pi_pos]
  · have em : m = π - τ₀ := by rw [hm, min_eq_right h]
    calc ∫⁻ τ in Ioo (τ₀ + m / 4) π, ENNReal.ofReal (τ ^ c / (τ - τ₀))
        ≤ ∫⁻ _ in Ioo (τ₀ + m / 4) π, ENNReal.ofReal (π * (4 / m)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun τ hτ => ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 < τ := by linarith [hτ.1]
          have h2 : m / 4 < τ - τ₀ := by linarith [hτ.1]
          have h3 : τ ^ c ≤ π := (Real.rpow_le_rpow h1.le hτ.2.le hc0.le).trans hπc
          rw [div_eq_mul_inv, show 4 / m = (m / 4)⁻¹ by rw [inv_div]]
          exact mul_le_mul h3 (inv_anti₀ (by linarith) h2.le) (inv_nonneg.2 (by linarith)) (by linarith)
      _ = ENNReal.ofReal (π * (4 / m)) * ENNReal.ofReal (π - (τ₀ + m / 4)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : π - (τ₀ + m / 4) ≤ m := by rw [em]; linarith
          calc π * (4 / m) * (π - (τ₀ + m / 4)) ≤ π * (4 / m) * m := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * π := by field_simp
            _ ≤ 9 * π / c := by
              rw [le_div_iff₀ hc0]
              nlinarith [Real.pi_pos]

end IGBlueprint.Lib.N51_2Fin
