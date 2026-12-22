import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N27_1WallGap

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ShortExp {I : Set ℝ} {v : ℝ → ℂ} (ho : IsOpen I)
    (hc : ContinuousOn v I) (hi : InjOn v I) {s : ℝ} (hs : s ∈ I) :
    ∃ d : ℝ, 0 < d ∧ Icc (s-d) (s+d) ⊆ I ∧
    ∀ u ∈ Icc (s-d) (s+d), ∀ t ∈ Icc (s-d) (s+d), u < t →
      0 < ((Complex.exp (v t - v u) - 1) / (v t - v u)).re := by
  have hslope : ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℂ, ‖w‖ < ε → w ≠ 0 →
      0 < ((Complex.exp w - 1) / w).re := by
    have h := (Complex.hasDerivAt_exp 0).continuousAt_div
    have h1 : Tendsto (fun w => (Function.update
        (fun x => (Complex.exp x - Complex.exp 0) / (x - 0)) 0 (Complex.exp 0) w).re)
        (𝓝 0) (𝓝 1) := by
      have := (Complex.continuous_re.tendsto _).comp h.tendsto
      simpa [Function.comp_def] using this
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (h1.eventually (lt_mem_nhds zero_lt_one))
    refine ⟨ε, hε, fun w hw hw0 => ?_⟩
    have := hball (show dist w 0 < ε by simpa using hw)
    simpa [Function.update_of_ne hw0] using this
  obtain ⟨ε, hε, hpos⟩ := hslope
  have hcont : ContinuousAt v s := hc.continuousAt (ho.mem_nhds hs)
  have hnhds : I ∩ v ⁻¹' Metric.ball (v s) (ε / 2) ∈ 𝓝 s :=
    inter_mem (ho.mem_nhds hs) (hcont (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  rw [Real.closedBall_eq_Icc] at hsub
  refine ⟨d, hd, fun x hx => (hsub hx).1, fun u hu t ht hut => ?_⟩
  have h1 : dist (v u) (v s) < ε / 2 := (hsub hu).2
  have h2 : dist (v t) (v s) < ε / 2 := (hsub ht).2
  refine hpos _ ?_ (sub_ne_zero.2 (hi.ne (hsub ht).1 (hsub hu).1 hut.ne'))
  rw [← dist_eq_norm]
  calc dist (v t) (v u) ≤ dist (v t) (v s) + dist (v u) (v s) := dist_triangle_right _ _ _
    _ < ε := by linarith

end IGBlueprint.Lib.N27_1
