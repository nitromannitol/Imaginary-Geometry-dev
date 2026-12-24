import IGBlueprint.Lib.N11_4TfaSew
import IGBlueprint.Lib.N11_4TfsRed
import IGBlueprint.Lib.N11_4TfcFin
import IGBlueprint.Lib.N11_4TfhTop
import IGBlueprint.Lib.N11_4TfdRoot
import IGBlueprint.Lib.N11_4TfeFin
import IGBlueprint.Lib.N11_4TchFin
import IGBlueprint.Lib.N11_4LrcMtr

/-! # Node 11.4, the third gate: the parts put together

`farGateStepW_redraw`: the third gate (corrected text) for the shape which is used. `trimFrames_redraw`, `middleTrimAtS_redraw`: the frames and the middle
comparison for this shape, for junctions which have the room clause, from the first gates alone. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- **The third gate.** -/
theorem farGateStepW_redraw : FarGateStepW .redraw :=
  farGateStepW_of setStepW N11_4Tfs.sideStepW_redraw N11_4Tfc.chartStep N11_4Tfh.roomStep N11_4Tfd.pickStep (N11_4Tfe.readStepW .redraw)

/-- **The frames, from the first gates.** -/
theorem trimFrames_redraw (hA : FirstGatesF .redraw) : N11_4Lrc.TrimFramesL .redraw :=
  trimFrames_rem hA setStepW N11_4Tfs.sideStepW_redraw N11_4Tfc.chartStep N11_4Tfh.roomStep N11_4Tfd.pickStep (N11_4Tfe.readStepW .redraw)

/-- **The middle comparison, from the first gates.** -/
theorem middleTrimAtS_redraw (hA : FirstGatesF .redraw) : N11_4Lrc.MiddleTrimAtL .redraw :=
  N11_4Lrc.middleTrimAtL_of_design (N11_4Lrc.trimDesignL_of_frames (trimFrames_redraw hA) (N11_4Tch.trimChoice .redraw))

end IGBlueprint.Lib.N11_4Tfa
