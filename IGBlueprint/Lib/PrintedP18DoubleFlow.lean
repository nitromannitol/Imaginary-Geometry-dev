import IGBlueprint.Lib.PrintedP18EndB
import IGBlueprint.Lib.PrintedP18TouchLine
import IGBlueprint.Lib.PrintedP18TouchSelf
import IGBlueprint.Lib.PrintedP18DoubleGoes

/-!
# IG IV, Theorem 1.8, last sentence: tips on another line at a point of the line's own past

The two pieces of `PrintedP18EndB` on such tips: the continuation is run by helper lines, and it is
the flow line from the tip in the sense of `RayDoubleOnly` and `InteriorDoubleOnly`. In the half
plane the gaps between the lines from the boundary are below `π`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.P18

/-- **`RayDoubleFlow` in the half plane, for gaps below `π`.** -/
theorem rayDoubleFlow_narrow : InHalfPlane (fun _ x φ => BoundaryNarrow x φ) RayDoubleFlow :=
  fun _ _ _ _ _ P _ S hS => ⟨ae_goes_off P S hS, rayDoubleOnly P S hS⟩

/-- **`InteriorDoubleFlow`**, in every background, the plane included. -/
theorem interiorDoubleFlow : InteriorDoubleFlow :=
  ⟨fun _ _ _ _ _ P r hl ho => ae_followsNear_off P r hl ho, interiorDoubleOnly⟩

end IGBlueprint.PrintedIV.P18
