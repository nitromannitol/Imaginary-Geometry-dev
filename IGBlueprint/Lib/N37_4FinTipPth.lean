import IGBlueprint.Lib.N37_4FinTipRef
import IGBlueprint.Lib.N37_4FinTipAsm
import IGBlueprint.Lib.N37_4FinHtsTip
import IGBlueprint.Lib.N37_4FinTipKer

/-!
# Node 37.4: the path after a stop at a free tip

`tipPath : TipPath`, from the bank values `tipHeights`, the assembly `tipTrace_from` and the partner chord `refStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **The ray after the stop runs through the image of the chord read from the view.** -/
theorem tipTrace : TipTrace := tipTrace_from refStep

/-- **The path after a stop at a free tip.** -/
theorem tipPath : TipPath := tipPath_from tipHeights tipTrace

end IGBlueprint.Lib.N37_4Fin
