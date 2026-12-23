import IGBlueprint.Lib.N11_3RmuOne
import IGBlueprint.Lib.S2_WallChangeB

/-!
# Node 11.4: the old words of `S2_WallChangeB` from the repaired ones

`N11_3WR` and `SingleW` of `S2_WallChangeB`, without hypotheses. This file imports the chain of the wall change; the other files
`N11_3Rmu*` do not.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_3Rmu

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4.R

/-- The repaired statement contains the old one. -/
theorem singleW_of_U (h : SingleWU) : SingleW := by
  intro k δ B H hk hd hB hH N n r r' hr hr' F G hF hG hq hqG
  obtain ⟨M, hM, h1⟩ := h k δ B H hk hd hB hH N n r r' hr hr' F G hF hG hq hqG
  refine ⟨M, hM, fun T hT => ?_⟩
  obtain ⟨a, b, c⟩ := h1 T hT
  exact ⟨a, b, fun Z hZ hS => c Z hZ hS.toU⟩

/-- The hypothesis `N11_3WR` of `S2_WallChangeB` holds. -/
theorem n11_3WR : N11_3WR := by
  intro k δ B H hk hd hB hH N r hr F hF hq
  obtain ⟨p, M, hp, hM, h1, h2⟩ := n11_3WU k δ B H hk hd hB hH N r hr F hF hq
  exact ⟨p, M, hp, hM, h1, departuresW_of_U h2⟩

/-- `SingleW` of `S2_WallChangeB`, no hypotheses. -/
theorem singleW_closed : SingleW := singleW_of_U singleWU_closed

end IGBlueprint.Lib.N11_3Rmu
