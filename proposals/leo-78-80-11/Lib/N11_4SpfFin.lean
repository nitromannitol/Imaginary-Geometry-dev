import IGBlueprint.Lib.N11_4SpfLin
import IGBlueprint.Lib.N11_4SdpRoot

/-! Node 11.4, the departure of a walk: the assembly with `FrontStep` and `LineStep` put in. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Spf

open IGBlueprint IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdp

/-- **`DepPart` for the walk `i`** from the three steps which are left. -/
theorem depPart_of_three {i : Bool} (hK : CarryStep i) (hC : CompareStep) (hMt : MeetStep) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (h1 : p.one = none) : DepPart N11_4Gek.AdmUsedK i k p :=
  depPart_of_steps hK frontStep lineStep hC hMt hk hp h1

end IGBlueprint.Lib.N11_4Spf
