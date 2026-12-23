import IGBlueprint.Lib.N79_1RulNeaDet
import IGBlueprint.Lib.N79_1RulHldPts

/-!
# `NeatStep` from the four almost sure parts of `HoldStep`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1Rul.Nea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1RulOrd (MarkStep)

/-- `NeatStep` from the two properties of the held line. -/
theorem neatStep_of_tame (hC : CopyStep) (hS : SkipStep) : NeatStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (receiveStep I hI _), hC p hp hL I hI hs hm second, hS p hp hL I hI hs hm second]
    with h h1 h2 h3
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1
  exact neat_of_tame hI hs a1 a2 a3 a4 a5 ⟨h2, h3⟩

/-- **`NeatStep`** from the almost sure parts of `HoldStep`. -/
theorem neatStep_of (hMeet : CopyMeetStep) (hBase : CopyBaseStep) (hMark : MarkStep) (hSec : SkipSecondStep) : NeatStep :=
  neatStep_of_tame (copyStep_of hMeet hBase hMark) (skipStep_of hMark hSec)

end IGBlueprint.Lib.N79_1Rul.Nea
