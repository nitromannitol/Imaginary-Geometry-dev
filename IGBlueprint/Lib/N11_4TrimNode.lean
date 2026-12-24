import IGBlueprint.Lib.N11_4TrimAltParts
import IGBlueprint.Lib.N11_4TrimFirstF

/-!
# The first gates of 11.4 from the parts of the trimmed comparison

`firstGatesF_of_trimParts`: `FirstGatesF κ` from `TrimGateStmt`, the six statements under `TrimAltStmt`, the tip (`TrimTipStmt`) and `ClearPicBorel`.
Node 11.4 follows from `FirstGatesF .redraw`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Tfg

/-- The first gates from the parts. -/
theorem firstGatesF_of_trimParts {κ : Shape} (hGate : TrimGateStmt κ) (hC : TrimAltChoiceStep κ) (hRegion : TrimAltRegionStep κ)
    (hW : TrimAltWordStep κ) (hA : TrimAltAgreeStep κ) (hO : TrimAltOrderStep κ) (hR : TrimAltReadStep κ) (hT : TrimTipStmt κ)
    (hM : ClearPicBorel) : FirstGatesF κ :=
  firstGatesF_of_pictures (trimAltPicturesF_of_parts hGate (trimAltStmt_of_parts hC hRegion hW hA hO hR) hT) hM

end IGBlueprint.Lib.N11_4
