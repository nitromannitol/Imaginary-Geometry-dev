import IGBlueprint.Lib.N37_4FinBnkRadE
import IGBlueprint.Lib.N37_4FinBnkHldB

/-!
# Node 37.4, parts of `BankPath`: `RadialMiss` from `Approach` alone

`NeverBack` (N37_4FinBnkHldB) and `RadiusOut` (N37_4FinBnkRadC) are proved, so only `Approach` is left.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N37_4Fin

/-- **The radial path misses each compact set which does not separate**, given that it comes close to the target first. -/
theorem radialMiss_of (h : Approach) : RadialMiss := missStep neverBack radiusOut h

end IGBlueprint.Lib.N37_4Fin
