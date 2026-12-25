import MoT.S03A10AB

/-!
# A10a, part D: the Green functions of two disks

`os w R x w = log (1 - |x-w|²/R²)`, and `os z r` is continuous and zero on the diagonal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A

theorem os_center {w x : ℂ} {R : ℝ} (hR : 0 < R) (hx : ‖x - w‖ ≤ 3 / 4 * R) : -os w R x w ≤ 3 * (‖x - w‖ / R) ^ 2 := by
  set d := ‖x - w‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h1 : zbg w R x w = -Real.log R := by
    unfold zbg
    rw [sub_self, star_zero, mul_zero, sub_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.log_pow]
    push_cast; ring
  have h2 : zbg w R w w = -Real.log R := by
    unfold zbg
    rw [sub_self, zero_mul, sub_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, Real.log_pow]
    push_cast; ring
  have hp : 0 < R ^ 2 - d ^ 2 := by nlinarith
  have h3 : zbg w R x x = -Real.log (R ^ 2 - d ^ 2) + Real.log R := by
    unfold zbg
    congr 3
    have e : (x - w) * star (x - w) = ((d ^ 2 : ℝ) : ℂ) := by
      rw [hd]; push_cast; exact Complex.mul_conj' _
    rw [e, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hp.le]
  have h4 : os w R x w = Real.log ((R ^ 2 - d ^ 2) / R ^ 2) := by
    unfold os
    rw [h1, h2, h3, Real.log_div hp.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h5 := Real.one_sub_inv_le_log_of_pos (show 0 < (R ^ 2 - d ^ 2) / R ^ 2 by positivity)
  rw [h4]
  have h6 : ((R ^ 2 - d ^ 2) / R ^ 2)⁻¹ - 1 ≤ 3 * (d / R) ^ 2 := by
    rw [inv_div, div_sub_one hp.ne', div_pow, ← mul_div_assoc, div_le_div_iff₀ hp (by positivity)]
    have : 0 ≤ d ^ 2 * (2 * R ^ 2 - 3 * d ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    nlinarith
  linarith

theorem os_self (z : ℂ) (r : ℝ) (w : ℂ) : os z r w w = 0 := by unfold os; ring

theorem os_cont (z : ℂ) (r : ℝ) : ContinuousOn (fun p : ℂ × ℂ => os z r p.1 p.2) (Metric.ball z r ×ˢ Metric.ball z r) := by
  have h : ContinuousOn (fun p : ℂ × ℂ => -zbg z r p.1 p.2) (Metric.ball z r ×ˢ Metric.ball z r) := (split_zb z r).gc
  have h1 : ContinuousOn (fun p : ℂ × ℂ => -zbg z r p.1 p.1) (Metric.ball z r ×ˢ Metric.ball z r) :=
    h.comp (f := fun p : ℂ × ℂ => (p.1, p.1)) (by fun_prop) fun p hp => ⟨hp.1, hp.1⟩
  have h2 : ContinuousOn (fun p : ℂ × ℂ => -zbg z r p.2 p.2) (Metric.ball z r ×ˢ Metric.ball z r) :=
    h.comp (f := fun p : ℂ × ℂ => (p.2, p.2)) (by fun_prop) fun p hp => ⟨hp.2, hp.2⟩
  exact (h1.sub (h.const_smul (2 : ℝ))).add h2

/-- Uniform bound on a compact set. -/
theorem os_bdd (z : ℂ) (r : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ Metric.ball z r) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ∀ w ∈ K, |os z r x w| ≤ B := by
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn ((os_cont z r).mono (prod_mono hKU hKU))
  exact ⟨max B 0, le_max_right _ _, fun x hx w hw => (hB (x, w) ⟨hx, hw⟩).trans (le_max_left _ _)⟩

/-- Small near the diagonal. -/
theorem os_small {z w : ℂ} {r : ℝ} (hw : w ∈ Metric.ball z r) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ x, ‖x - w‖ ≤ δ → |os z r x w| ≤ η := by
  have h : ContinuousAt (fun p : ℂ × ℂ => os z r p.1 p.2) (w, w) :=
    (os_cont z r).continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hw, hw⟩)
  have h1 : ContinuousAt (fun x : ℂ => os z r x w) w :=
    h.comp (f := fun x : ℂ => (x, w)) (by fun_prop)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 η hη
  refine ⟨δ / 2, by positivity, fun x hx => ?_⟩
  have := h2 (x := x) (by rw [dist_eq_norm]; linarith)
  rw [os_self, dist_zero_right, Real.norm_eq_abs] at this
  exact this.le

end MoT.S03A10A
