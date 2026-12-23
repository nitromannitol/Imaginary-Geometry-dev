import IGBlueprint.Lib.N14_1FinTrcFwdTop
import IGBlueprint.Lib.N14_1FinTrcBweTop
import IGBlueprint.Lib.N14_1FinTrcPos
import IGBlueprint.Lib.N14_1FinTrcSrgGlu
import IGBlueprint.Lib.N14_1FinTrcSrg

/-!
# The two comparisons from the chain statement alone

`fwd_of_chain : ChainS .right → Fwd k w`, `bwd_of_chain : ChainS .left → Bwd k w`. All other parts are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc

variable {k : ℝ} {w : Word}

/-- **Step 6 from the chain statement.** -/
theorem fwd_of_chain (hk : ordinary k) (hw : w.legal) (h : ChainS .right) : Fwd k w :=
  fwd_of_parts hk hw surg glue shortPic (N14_1FinTrcTrb.turnTop hk hw) (N14_1FinTrcTrb.turnBot hk hw) (endIn hk) (trf_of_open hk h (IGBlueprint.Lib.N14_1FinTrcPos.posS hk .right))

/-- **Step 7 from the chain statement.** -/
theorem bwd_of_chain (hk : ordinary k) (hw : w.legal) (h : ChainS .left) : Bwd k w :=
  bwd_of_open hk hw (endB hk) h (IGBlueprint.Lib.N14_1FinTrcPos.posS hk .left)

end IGBlueprint.Lib.N14_1FinTrcFwd
