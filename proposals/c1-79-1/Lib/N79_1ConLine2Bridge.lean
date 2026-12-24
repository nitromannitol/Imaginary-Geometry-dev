import IGBlueprint.Lib.N79_1ConMeetCases
import IGBlueprint.Lib.N79_1ConLine2Meet

/-! `MeetOn2Line` from the self-contained statement `Line2Meet.MeetOn2Line`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2
open IGBlueprint AnnularCut MeasureTheory

theorem meetOn2Line_of_line2Meet (p : PairParameters) (hL : IGBlueprint.Line2Meet.MeetOn2Line p) :
    MeetOn2Line p := by
  intro I hI s hs K hK
  filter_upwards [hL I hI s hs K hK] with J hJ h1 h2 h3 h4
  filter_upwards [hJ h1 h2 h3 h4] with f hf A T hA hG Φ hR hL1 hL2 Φc hC
  exact hf A T hA hG Φ hR hL1 hL2 Φc ⟨hC.cont, hC.eq, hC.maps, hC.comm, hC.edge, hC.near⟩

end IGBlueprint.Root79Line2
