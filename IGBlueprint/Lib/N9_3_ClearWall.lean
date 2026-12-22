import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_CapInverse
import IGBlueprint.Lib.N9_3_OmittedZero

/-! Card 9.3/05: a clear cap bounds the side derivative. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem ClearWall {c : Curve} {s : Side} (hc : halfChord c) (hs : c.Simple) (hd : Disjoint c.trace s.physicalRay) {x h : ℝ} (hx : x ∈ s.ray) (hh : h ∈ Ioo (0 : ℝ) 1) (hclear : c ∉ N9_2.approaches x h) :
    sideD c x ≤ 48 / h := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [Side.ray] at hx
  rw [N7_2Pocket.sideD_eq_single hs hc hd hx]
  exact OmittedZero hx0 hh.1 (CapInverse hc hs hd hx hh hclear)

end IGBlueprint.Lib.N9_3
