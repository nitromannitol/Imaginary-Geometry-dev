import IGBlueprint.Lib.N11_4SdpOne
import IGBlueprint.Lib.N11_4ScaRoot

/-! # Node 11.4: the departure of a side, `N11_4Sde.DepPart`, for both walks -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Sca

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sde

/-- **The start of a side**, for both walks. -/
theorem depPart (i : Bool) {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : DepPart N11_4Gek.AdmUsedK i k p :=
  N11_4Sdp.depPart_of_carry (carryStep i) hk hp h1

end IGBlueprint.Lib.N11_4Sca
