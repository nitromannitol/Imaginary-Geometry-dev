import IGBlueprint.Lib.N11_4TrimFarSideParts
import IGBlueprint.Lib.N11_4TrimFirstChart
import IGBlueprint.Lib.N11_4TrimRegionFar
import IGBlueprint.Lib.N11_4TrimNearSideFit
import IGBlueprint.Lib.N11_4TrimFarSeen

/-!
# Node 11.4: `TrimAltSidesStep` from its open leaves

Part A is `trimFirstChart`, part B is `trimNearSideStep`, part C is `trimFarSideStep_of_parts` over
`trimAltFarStep` and `farSeen`.  `FarBeyondStep` is a premise here; `N11_4OursClosed` puts in its proof `farBeyondStep`, which is built
over group L's field `path_half`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

theorem trimAltSidesStep_of_leaves (κ : Shape) (hbeyond : FarBeyondStep) : TrimAltSidesStep κ :=
  trimAltSides_of_commonChart (trimCommonChart_of_parts (trimFirstChart κ)
    (trimNearSideStep κ)
    (trimFarSideStep_of_parts (trimAltFarStep κ) hbeyond farSeen))

end IGBlueprint.Lib.N11_4
