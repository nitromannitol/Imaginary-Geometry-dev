import IGBlueprint.Lib.N11_4RdpRds
import IGBlueprint.Lib.N11_4RdpBox
import IGBlueprint.Lib.N11_4RdpAgr

/-!
# Node 11.4: the departure part of the redrawing

`depPartS`: `DepPartS` for the labels `AdmUsedK`, without open steps; `depPart`: the version with `live`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl

/-- **The departure part**, for the tested walks with the record of a live walk. -/
theorem depPartS {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : DepPartS N11_4Gek.AdmUsedK k p :=
  depPartS_of_steps rearStep agreeStep hk hp h1

/-- **The departure part.** -/
theorem depPart {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) : DepPart N11_4Gek.AdmUsedK k p :=
  (depPartS hk hp h1).dep

end IGBlueprint.Lib.N11_4Rdp
