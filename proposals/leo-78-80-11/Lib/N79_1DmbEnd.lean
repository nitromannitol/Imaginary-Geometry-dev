import IGBlueprint.Lib.N79_1DmbGeo
import IGBlueprint.Lib.N79_1Dmc
import IGBlueprint.Lib.N79_1DmdMrg
import IGBlueprint.Lib.N79_1HitLowTurnProof

/-! # Node 79.1: `OneCutLow` without open parts -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmb

open IGBlueprint

/-- **`OneCutLow`** for good parameters. -/
theorem oneCutLow (p : PairParameters) (hp : p.good) : Root79Line2.OneCutLow p :=
  Root79Line2.oneCutLow_of_parts p hp lowGeom (Root79Line2.lowTurn p hp) (N79_1Dmc.lowLine p hp) (N79_1Dmd.lowMerge p hp)

end IGBlueprint.Lib.N79_1Dmb
