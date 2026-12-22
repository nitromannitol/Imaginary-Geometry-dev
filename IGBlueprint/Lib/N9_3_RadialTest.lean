import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart

/-! 9.3/10. The radial test on the sphere. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3

theorem RadialTest {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : v < r/4) :
    ∃ ψ : Sph → ℝ, Continuous ψ ∧ ContDiff ℝ 1 (ψ ∘ pt) ∧ HasCompactSupport (ψ ∘ pt) ∧
    (∀ y ∈ pt '' Metric.closedBall x v, ψ y = 1) ∧
    (∀ y ∉ pt '' Metric.ball x (r/2), ψ y = 0) ∧
    (∫ y : ℂ, ‖fderiv ℝ (ψ ∘ pt) y‖ ^ 2) ≤ 128 * π / Real.log (r / (2*v)) := by
  have h1 : 0 < v/2 := by linarith
  have h2 : 2*(v/2) < r/2 := by linarith
  set φ : ℂ → ℝ := fun z => 1 - logCutoff x (v/2) (r/2) z with hφ
  set ψ : Sph → ℝ := fun p => p.elim 0 φ with hψ
  have hψφ : ψ ∘ pt = φ := rfl
  have hcd : ContDiff ℝ 1 φ := by
    have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff x (v/2) (r/2)) := by
      unfold logCutoff
      exact (bubbleCutoff_contDiff_logCutoffRadial h1 h2).comp
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    exact contDiff_const.sub (h.of_le (by exact_mod_cast le_top))
  have hout : ∀ z : ℂ, r/2 ≤ ‖z - x‖ → φ z = 0 := by
    intro z hz
    simp only [hφ, bubbleCutoff_logCutoff_eq_one x h1 h2 hz, sub_self]
  have hcs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall x (r/2)) fun z hz => hout z ?_
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
    exact hz.le
  have hcont : Continuous ψ := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, hcd.continuous⟩
    exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (hasCompactSupport_iff_eventuallyEq.1 hcs).symm
  refine ⟨ψ, hcont, hψφ ▸ hcd, hψφ ▸ hcs, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    show φ z = 1
    simp only [hφ, bubbleCutoff_logCutoff_eq_zero x h1 h2 (x := z) (by linarith), sub_zero]
  · intro y hy
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      refine hout z ?_
      by_contra h
      exact hy ⟨z, by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 h, rfl⟩
  · rw [hψφ]
    have hfd : ∀ y, ‖fderiv ℝ φ y‖ ^ 2 = ‖fderiv ℝ (logCutoff x (v/2) (r/2)) y‖ ^ 2 := by
      intro y
      have e : fderiv ℝ φ y = -fderiv ℝ (logCutoff x (v/2) (r/2)) y := fderiv_const_sub (1 : ℝ)
      rw [e, norm_neg]
    simp_rw [hfd]
    refine (N25_1.integral_norm_fderiv_logCutoff_sq_le x h1 h2).trans_eq ?_
    have e : (r/2)/(2*(v/2)) = r/(2*v) := by field_simp
    rw [e]
    unfold logCutoffConst
    ring

end IGBlueprint.Lib.N9_3
