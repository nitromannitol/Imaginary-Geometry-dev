import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N27_1_StoppedAccess
import IGBlueprint.Lib.N27_1_WallStage

/-! Node 27.1, card 66: a.e. access at the first exit under the wall law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem WallAccess (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) :
    ∃ i, ball (0 : ℂ) (1/2) ⊆ points (exhauster (around hWin Complex.I) i) ∧
      ∀ᵐ y ∂wallLaw k e, tipAccess (y.1 i) := by
  obtain ⟨i, hi⟩ := WallStage h22 hk e
  refine ⟨i, hi, ?_⟩
  have hp := flow_good' hk
  have hU := properData_aroundI (e.sign * lam k)
  have hex := exhausts_exhauster h22 hp hU
  have hspec := (exitJoint_spec h22 hp hU (hex.1 i).1).2.1
  have hlaw := hasLawOn_maximal h22 hp hU i
  rw [← hlaw.2] at hspec
  filter_upwards [ae_of_ae_map hlaw.1 hspec] with y hy
  exact StoppedAccess hy.1 hy.2.1 hi

end IGBlueprint.Lib.N27_1
