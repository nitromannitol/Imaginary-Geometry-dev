import IGBlueprint.Lib.N27_5FinCon
import IGBlueprint.Lib.N27_5RpmCore

/-!
# Node 27.5: representations are measurable

`repMeas` is `N27_5Rpm.measurableSet_repF` for the image of an open set of the plane in the sphere.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N27_5Fin

/-- **Representations are measurable.** -/
theorem repMeas : RepMeas := fun _ hO => N27_5Rpm.measurableSet_repF (OnePoint.isOpen_image_coe.2 hO)

end IGBlueprint.Lib.N27_5Fin
