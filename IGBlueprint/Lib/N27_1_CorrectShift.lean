import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N25_1Replay

/-! 27.1: a full turn of the index cancels the turn of the chart argument. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem CorrectShift {b : PlaneRay} {s k : ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} (hk : flowing k)
    (hc : IsClosed (b.trace s)) (hb : b.hasBanks (Seed.flow k 0 0) s)
    (hf : MapsTo f IGBlueprint.H (b.outside s)) (j : ℤ) :
    EqOn (fun z => (b.addIndex j).mean (Seed.flow k 0 0) s (f z) -
        chi k * (a z + (j : ℝ)*fullTurn))
      (fun z => b.mean (Seed.flow k 0 0) s (f z) - chi k * a z) IGBlueprint.H := by

  have h := (N26_1.addIndex_hasBanks_and_mean (flow_good' hk) j hc hb).2
  intro z hz
  simp only
  rw [h (f z) (hf hz), N26_1.flow_seed_r hk]
  unfold period fullTurn
  ring

end IGBlueprint.Lib.N27_1
