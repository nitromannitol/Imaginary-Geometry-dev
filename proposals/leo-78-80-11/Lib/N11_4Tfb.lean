import IGBlueprint.Lib.N11_4TfbLft
import IGBlueprint.Lib.N11_4TfbCor
import IGBlueprint.Lib.N11_4TfgRoot

/-! # Node 11.4, the middle comparison: the assembly with the two Borel choices put in

`LiftStep` (`N11_4TfbLft.liftStep`) and `CoreStep` (`N11_4TfbCor.coreStep`) are proved; the first gates, the third gate, `RailStep` and `FrameStep` remain. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Tfb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4Rdm2

variable {κ : Shape}

/-- **The frames**, without the two Borel choices. -/
theorem trimFrames_rest (hA : FirstGatesF κ) (hroom : ∀ J : Junction, J.OK → J.LabelRoom κ)
    (h1 : FarGateStep κ) (h4 : RailStep κ) (h5 : FrameStep κ) : TrimFrames κ :=
  trimFrames_of hA hroom h1 liftStep coreStep h4 h5

/-- **The middle comparison**, without the two Borel choices. -/
theorem middleTrimAtS_rest (hA : FirstGatesF κ) (hroom : ∀ J : Junction, J.OK → J.LabelRoom κ)
    (h1 : FarGateStep κ) (h4 : RailStep κ) (h5 : FrameStep κ) (hD : TrimChoice κ) : MiddleTrimAtS κ :=
  middleTrimAtS_ofF hA hroom h1 liftStep coreStep h4 h5 hD

end IGBlueprint.Lib.N11_4Tfb
