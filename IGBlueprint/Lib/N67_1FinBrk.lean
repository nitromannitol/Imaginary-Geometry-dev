import IGBlueprint.Lib.N67_1FinDat
import IGBlueprint.Lib.N43_3FinVerC

/-!
# Node 67.1: the rays do not land at the marks

`no_mark`: a ray in the outward data of a two-ended word does not land at a mark `x ≠ 0` of the data, also not at a mark of weight zero, for all `K > 4`. This is the
argument of `N43_3Fin.not_break` (stated there for `8 ≤ K`) away from the origin: by the repaired 25.6 the ray lands at `x` only if the heights jump by `-2 λ` or more,
and the cumulative weights are in `(-2, K/2 - 2)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Lands)
open IGBlueprint.Lib.N43_3Fin (value_compl breaks_compl steps_valid zero_mem_breaks ae_test valid_height value_left value_right cum_bounds lam_mul compl_twoEnded)

variable {K : ℝ} {w : Word} {y : ℝ} {z : ℂ} {θ : ℝ}

/-- The outward data are the unsigned data of the complement. -/
theorem outer_unsigned (hK : 0 < K) (hw : w.ordered) (hy : y ∉ (w.outerSteps K).changes) :
    (w.outerSteps K).value y = ((w.complement K).unsigned K).value y := by
  have h0 : y ≠ 0 := fun h => hy (h ▸ outer_zero)
  have h1 : -y⁻¹ ∉ w.breaks := fun h => hy ((outer_changes h0).2 h)
  have h2 := value_compl (x := -y⁻¹) hK hw h1
  rw [neg_inv_inv] at h2
  have e2 : (w.outerSteps K).value y = (w.unsigned K).value (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) := rfl
  rw [h2, e2]
  unfold period
  rcases h0.lt_or_gt with h | h
  · have h3 : y⁻¹ < 0 := inv_lt_zero.2 h
    rw [ite_eq_left h, ite_eq_right (show ¬ -y⁻¹ < 0 by linarith)]; ring
  · have h3 : 0 < y⁻¹ := inv_pos.2 h
    rw [ite_eq_right h.not_gt, ite_eq_left (show -y⁻¹ < 0 by linarith)]; ring

theorem outer_breaks (hy : y ≠ 0) : y ∈ (w.complement K).breaks ↔ y ∈ (w.outerSteps K).changes := by
  rw [outer_changes hy, ← breaks_compl K w (x := -y⁻¹) (neg_ne_zero.2 (inv_ne_zero hy)), neg_inv_inv]

/-- **No landing at a mark.** -/
theorem no_mark (R : N43_2Fin.R25.Repaired25_6) (hK : 4 < K) (hw : w.twoEnded K) (hz : z ∈ IGBlueprint.H) :
    ∀ᵐ h ∂(w.outerSteps K).law, ∀ x ∈ (w.outerSteps K).changes, x ≠ 0 → ¬ Lands (dual K) θ (w.outerSteps K) z h (realPt x) := by
  have hk := N47_2Fin.dual_flowing hK
  have hK0 : 0 < K := by linarith
  have hv := N47_2Fin.outerSteps_valid K w
  have hw' := compl_twoEnded hw
  refine (ae_ball_iff (w.outerSteps K).changes.countable_toSet).2 fun x _ => ?_
  filter_upwards [ae_test (θ := θ) R hk hv hz x] with h h1 hx0 h2
  obtain ⟨h3, -⟩ := h1 h2
  set c := θ * chi (dual K)
  have hc := valid_height hv c
  have off : ∀ᶠ y in 𝓝 x, 0 < y * x := same_sign hx0
  obtain ⟨y₁, ⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := ((N5_2Fin.eventually_limL hc x).and ((N5_2Fin.eventually_limL hv x).and (nhdsWithin_le_nhds off))).exists
  obtain ⟨y₂, ⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := ((N5_2Fin.eventually_limR hc x).and ((N5_2Fin.eventually_limR hv x).and (nhdsWithin_le_nhds off))).exists
  have v1 : ((w.outerSteps K).withHeight c).value y₁ = ((w.complement K).unsigned K).value y₁ + c := by
    show (w.outerSteps K).value y₁ + c = _
    rw [outer_unsigned hK0 hw.1.1 a3]
  have v2 : ((w.outerSteps K).withHeight c).value y₂ = ((w.complement K).unsigned K).value y₂ + c := by
    show (w.outerSteps K).value y₂ + c = _
    rw [outer_unsigned hK0 hw.1.1 b3]
  rw [← a2, ← b2, v1, v2] at h3
  have n1 : y₁ ≠ 0 := fun h => by rw [h, zero_mul] at a5; exact lt_irrefl _ a5
  have n2 : y₂ ≠ 0 := fun h => by rw [h, zero_mul] at b5; exact lt_irrefl _ b5
  have m1 : y₁ ∉ (w.complement K).breaks := fun h => a3 ((outer_breaks n1).1 h)
  have m2 : y₂ ∉ (w.complement K).breaks := fun h => b3 ((outer_breaks n2).1 h)
  have hl : 0 < lam (dual K) := N4_3.lam_pos hk.1
  have hl' : 0 < lam K := N4_3.lam_pos hK0
  have hKk := lam_mul hK0
  rcases hx0.lt_or_gt with hx | hx
  · have s1 : y₁ < 0 := by nlinarith
    have s2 : y₂ < 0 := by nlinarith
    rw [value_left hw' s1 m1, value_left hw' s2 m2, div_le_iff₀ hl] at h3
    have b1 := cum_bounds hw' .left y₁
    have b2 := cum_bounds hw' .left y₂
    nlinarith
  · have s1 : 0 < y₁ := by nlinarith
    have s2 : 0 < y₂ := by nlinarith
    rw [value_right hw' s1 m1, value_right hw' s2 m2, div_le_iff₀ hl] at h3
    have b1 := cum_bounds hw' .right y₁
    have b2 := cum_bounds hw' .right y₂
    nlinarith

end IGBlueprint.Lib.N67_1Fin
