import IGBlueprint.Lib.N11_4SdpRoot
import IGBlueprint.Lib.N11_4SpfLin

/-! # Node 11.4, the departure of a walk: the assembly with the two steps which are left -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib.N11_4Sde

/-- **`DepPart` for the walk `i`** from `CarryStep i` and `CompareStep`. -/
theorem depPart_of_two {i : Bool} (hK : CarryStep i) (hC : CompareStep) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid)
    (h1 : p.one = none) : DepPart N11_4Gek.AdmUsedK i k p :=
  depPart_of_four hK N11_4Spf.frontStep N11_4Spf.lineStep hC hk hp h1

end IGBlueprint.Lib.N11_4Sdp
