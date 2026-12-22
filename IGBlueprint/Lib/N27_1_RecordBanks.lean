import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N27_1_RecordVersion
import IGBlueprint.Lib.N27_1_WholeKernel
import IGBlueprint.Lib.N27_1_FullGround

/-! 27.1: almost every cut record has banks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem RecordBanks (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) (i : ℕ) (s : ℝ) :
    ∀ᵐ x ∂wallLaw k e, let r := wallCut i s x
      r.2.hasBanks (Seed.flow k 0 0) r.1 := by

  obtain ⟨F, hF, he⟩ := RecordVersion h22 hk e i s
  obtain ⟨Q, hQm, -, hQc⟩ := WholeKernel h22 hk e hF he
  have := hQm
  have h1 := ae_of_ae_map hF.aemeasurable (FullGround h22 hk e hF he hQc)
  filter_upwards [h1, he] with x hx hex
  intro r
  obtain ⟨M, hM, -⟩ := hx
  show (wallCut i s x).2.hasBanks (Seed.flow k 0 0) (wallCut i s x).1
  rw [← hex]
  exact hM.1

end IGBlueprint.Lib.N27_1
