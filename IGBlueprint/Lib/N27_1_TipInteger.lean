import IGBlueprint.Lib.N27_1_tip_phase_mod
import IGBlueprint.Lib.N29_1TurnConstant

/-! Node 27.1, card 175. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem TipInteger {e y : PlaneRay} {T : ℝ} {σ : ℝ ≃o ℝ} {α : ℂ → ℝ}
    (he : ContinuousOn e.tipLog (Iic T)) (hy : ContinuousOn y.tipLog (Iic (σ T)))
    (ha : ContinuousOn (fun s => α (y.η (σ s))) (Iic T))
    (h : ∀ s ≤ T, e.atTip s ∧ y.atTip (σ s) ∧ e.η s ≠ 0 ∧ y.η (σ s) ≠ 0 ∧
      ArgOf (α (y.η (σ s))) (e.η s / y.η (σ s))) :
    ∃ n : ℤ, ∀ s ≤ T,
      (e.tipLog s).im - ((y.tipLog (σ s)).im + α (y.η (σ s))) = n * fullTurn := by
  have hmod : ∀ s ∈ Iic T, ∃ n : ℤ,
      (e.tipLog s).im - ((y.tipLog (σ s)).im + α (y.η (σ s))) = n * fullTurn := by
    intro s hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := h s hs
    exact tip_phase_mod h1 h2 h3 h4 h5
  have hys : ContinuousOn (fun s => y.tipLog (σ s)) (Iic T) :=
    hy.comp σ.continuous.continuousOn fun s hs => σ.monotone hs
  have hc : ContinuousOn
      (fun s => (e.tipLog s).im - ((y.tipLog (σ s)).im + α (y.η (σ s)))) (Iic T) :=
    (Complex.continuous_im.comp_continuousOn he).sub
      ((Complex.continuous_im.comp_continuousOn hys).add ha)
  obtain ⟨n, hn⟩ := hmod T self_mem_Iic
  refine ⟨n, fun s hs => ?_⟩
  rw [← hn]
  exact N29_1.connected_turn_constant isPreconnected_Iic hc hmod hs self_mem_Iic

end IGBlueprint.Lib.N27_1
