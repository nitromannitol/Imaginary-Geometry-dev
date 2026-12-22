import IGBlueprint.Lib.N27_1_WallAccess
import IGBlueprint.Lib.N27_1_TipChart

/-! Node 27.1, card 88: chart data almost surely under the wall law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem WallChart (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) :
    ∃ i, ball (0 : ℂ) (1/2) ⊆ points (exhauster (around hWin Complex.I) i) ∧
      ∀ᵐ y ∂wallLaw k e, tipChartData (y.1 i) := by
  obtain ⟨i, hi, h⟩ := WallAccess h22 hk e
  exact ⟨i, hi, h.mono fun y hy => TipChart hy⟩

end IGBlueprint.Lib.N27_1
