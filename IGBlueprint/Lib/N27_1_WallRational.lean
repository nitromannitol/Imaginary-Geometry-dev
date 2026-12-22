import IGBlueprint.Lib.N27_1_WallStage
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N27_1_ChooseRational
import IGBlueprint.Lib.N27_1_SeparatedStage

/-! Node 27.1, card 232: almost every wall ray has a rational cut with access data. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric

theorem WallRational (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) :
    ∃ i, ball (0 : ℂ) (1/2) ⊆ points (exhauster (around hWin Complex.I) i) ∧
      ∀ᵐ y ∂wallLaw k e, ∃ s : ℚ, rationalAccess (y.1 i) s := by
  obtain ⟨i, hi⟩ := WallStage h22 hk e
  refine ⟨i, hi, ?_⟩
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hv := ((exhausts_exhauster h22 hp hU).1 i).1
  filter_upwards [WallLevels h22 hk e, Q025.separatedStage hk e i] with x h1 h2
  obtain ⟨_, hs, ha⟩ := h1 i
  have hL := StageLog hv h2.1
  exact ChooseRational hs ha hi ⟨hL.1, hL.2.1, hL.2.2.1⟩ h2.2

end IGBlueprint.Lib.N27_1
