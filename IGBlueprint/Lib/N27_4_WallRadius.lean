import IGBlueprint.Lib.N27_4_WallTest

/-! A transition map passes the wall test on a small interval (Node 27.4, card 154). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem wallTest_of_transition {F τ : ℂ → ℂ} {x δ r : ℝ}
    (hr : 0 < r) (hδ : r < δ) (ht : R16.IsRealBoundaryConformal τ x δ)
    (he : ∀ z ∈ H, F z = τ (z + (x : ℂ))) : WallTest r F := by
  have hsub : closedBall (x : ℂ) r ⊆ ball (x : ℂ) δ := closedBall_subset_ball hδ
  have hu := (isCompact_closedBall (x : ℂ) r).uniformContinuousOn_of_continuous
    (ht.differentiableOn_schwarzReflect.continuousOn.mono hsub)
  intro m
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  refine ⟨n, fun i h1 h2 => ?_⟩
  have hz : 0 < (denseHPt i).im := denseHPt_mem_H i
  have hp : denseHPt i + (x : ℂ) ∈ closedBall (x : ℂ) r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact h1.le
  have hq : ((denseHPt i).re : ℂ) + (x : ℂ) ∈ closedBall (x : ℂ) r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans h1.le
  have e1 : denseHPt i + (x : ℂ) - (((denseHPt i).re : ℂ) + (x : ℂ)) =
      ((denseHPt i).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h3 := h _ hp _ hq (by
    rw [dist_eq_norm, e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hz]
    exact h2.trans hn)
  have i1 : 0 ≤ (denseHPt i + (x : ℂ)).im := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz.le
  have i2 : (((denseHPt i).re : ℂ) + (x : ℂ)).im = 0 := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]
  have e2 : QuantumZipper.CA.schwarzReflect τ (denseHPt i + (x : ℂ)) = F (denseHPt i) := by
    rw [he _ (denseHPt_mem_H i)]
    simp only [QuantumZipper.CA.schwarzReflect, if_pos i1]
  have e3 : (QuantumZipper.CA.schwarzReflect τ (((denseHPt i).re : ℂ) + (x : ℂ))).im = 0 := by
    simp only [QuantumZipper.CA.schwarzReflect, if_pos i2.ge]
    exact ht.2.2.1 _ (hsub hq) i2
  rw [dist_eq_norm, e2] at h3
  have h4 := (Complex.im_le_norm _).trans h3.le
  rwa [Complex.sub_im, e3, sub_zero] at h4

end IGBlueprint.Lib.N27_4
