import IGBlueprint.Lib.N11_4TrimFarSideParts
import IGBlueprint.Lib.N11_4TrimFirstChart
import IGBlueprint.Lib.N11_4TrimRegionFar
import IGBlueprint.Lib.N11_4TrimNearSideFit

/-!
# Node 11.4: `TrimAltSidesStep` from its open leaves

Part A is `trimFirstChart`, part B is `trimNearSideStep`, part C is `trimFarSideStep_of_parts` over
`trimAltFarStep`.  Open: `FarBeyondStep`, `FarSeenStep` (premises here) and `side_chain` (a lemma with `sorry` under
part B).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

theorem trimAltSidesStep_of_leaves (κ : Shape) (hbeyond : FarBeyondStep) (hseen : FarSeenStep) : TrimAltSidesStep κ :=
  trimAltSides_of_commonChart (trimCommonChart_of_parts (trimFirstChart κ)
    (trimNearSideStep κ)
    (trimFarSideStep_of_parts (trimAltFarStep κ) hbeyond hseen))

end IGBlueprint.Lib.N11_4
