import IGBlueprint.Lib.N11_4SdpTwo
import IGBlueprint.Lib.N11_4SdpCps

/-! # Node 11.4, the departure of a walk: the assembly with the one step which is left -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib.N11_4Sde

/-- **`DepPart` for the walk `i`** from `CarryStep i`. -/
theorem depPart_of_carry {i : Bool} (hK : CarryStep i) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) :
    DepPart N11_4Gek.AdmUsedK i k p :=
  depPart_of_two hK compareStep hk hp h1

end IGBlueprint.Lib.N11_4Sdp
