import IGBlueprint.Lib.N72_8FinDryAsm
import IGBlueprint.Lib.N72_8FinDryCha
import IGBlueprint.Lib.N72_8FinDryWal
import IGBlueprint.Lib.N72_8FinDryFit
import IGBlueprint.Lib.N72_8FinDryLaw
import IGBlueprint.Lib.N72_8FinDryCar

/-!
# Node 72.8, `DiskRay`: the assembly

Open: `LineRay`, `PastChart`, `PlaneToDisk`. `diskRayL_of_parts`: from these the walls run along listed rays of some angle of the sheets. `wallMeet_of_parts`: this is enough for `WallMeet`.
`diskRay_of_parts`: the exact text `DiskRay`, with `PinStep` for the angle `0`; it is not needed for `WallMeet`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint.Lib.N72_3Fin.Roo (StripLaw)

/-- **`DiskRayL`** from its open parts. -/
theorem diskRayL_of_parts (hS : StripLaw) (h1 : LineRay) (h2 : PastChart) (h3 : PlaneToDisk) : DiskRayL :=
  diskRayL_of (h3 (planeMeet_of h1 h2 sheetAc (fieldFit hS) (wallPic hS) chartAc)) dflAc

/-- **`WallMeet`** from the same open parts; the angle `0` is not needed. -/
theorem wallMeet_of_parts (hS : StripLaw) (h1 : LineRay) (h2 : PastChart) (h3 : PlaneToDisk) (hC : ChartRay) : WallMeet :=
  carryStepL (diskRayL_of_parts hS h1 h2 h3) hC

/-- **`DiskRay`** from its open parts. -/
theorem diskRay_of_parts (hS : StripLaw) (h1 : LineRay) (h2 : PastChart) (h3 : PlaneToDisk) (h4 : PinStep) : DiskRay :=
  h4 (diskRayL_of_parts hS h1 h2 h3)

end IGBlueprint.Lib.N72_8Fin.Dry
