import IGBlueprint.Lib.RingStrandsRoot
import IGBlueprint.Lib.RingStrandsDisc
import IGBlueprint.Lib.RingStrandsCount
import IGBlueprint.Lib.RingStrandsHelp
import IGBlueprint.Lib.RingStrandsLoc

/-!
# Finitely many strands of one angle cross a ring, for every `0 < κ < 4`

The statement `CrossRing`, from the pieces on the discs (`discTransfer`), on the line which follows a strand
(`helper_follows`), on the count (`cross_le`) and on localisation (`localJoin`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.RingStrands

/-- The bound, from the localisation. -/
theorem crossRing_of_join (h1 : LocalJoin) : CrossRing :=
  crossRing_of h1 discTransfer helper_follows cross_le

/-- **Finitely many strands cross a ring.** -/
theorem crossRing : CrossRing := crossRing_of_join localJoin

end IGBlueprint.Lib.RingStrands
