import IGBlueprint.Lib.RingStrandsLocRoot
import IGBlueprint.Lib.RingStrandsLocA
import IGBlueprint.Lib.RingStrandsLocB
import IGBlueprint.Lib.RingStrandsLocC

/-!
# Lines merge into a flow line at each of its points

`localJoin`: almost surely, for every time `c` and every `ε > 0`, the line from some dyadic point merges into the given
line at a time in `[c - ε, c]` and stays within `ε` of the point at the time `c` until then.
-/

namespace IGBlueprint.Lib.RingStrands

/-- **Localisation.** -/
theorem localJoin : LocalJoin := localJoin_of nullLoc trialLoc tipSeats locRec locInv

end IGBlueprint.Lib.RingStrands
