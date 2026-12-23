import IGBlueprint.Lib.N14_1FinTrcBweAsm
import IGBlueprint.Lib.N14_1FinTrcSrl
import IGBlueprint.Lib.N14_1FinTrcTrb
import IGBlueprint.Lib.N14_1FinTrcTrf
import IGBlueprint.Lib.N14_1FinTrcTrfLowS
import IGBlueprint.Lib.N14_1FinTrcTrfUpp

/-!
# The backward comparison from the statements which are still open

`bwd_of_open`: `Bwd k w` follows from `EndB k`, `ChainS .left` and `PosS .left k`. `trf_of_open`: the transfer which the forward comparison
uses follows from `ChainS .right` and `PosS .right k`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

variable {k : ℝ} {w : Word}

theorem trfB_of_open (hk : ordinary k) (h1 : ChainS .left) (h2 : PosS .left k) : TrfB k :=
  trfB_of_parts hk (lowS hk .left) (uppS_of_chain hk h1) h2

theorem trf_of_open (hk : ordinary k) (h1 : ChainS .right) (h2 : PosS .right k) : Trf k :=
  trf_of (trfR_of_parts hk (lowS hk .right) (uppS_of_chain hk h1) h2)

theorem bwd_of_open (hk : ordinary k) (hw : w.legal) (h1 : EndB k) (h2 : ChainS .left) (h3 : PosS .left k) : Bwd k w :=
  bwd_of_ends_parts hk hw surgL glueR picR (N14_1FinTrcTrb.turnTopS .left hk hw) (N14_1FinTrcTrb.turnBotS .left hk hw) h1 (trfB_of_open hk h2 h3)

end IGBlueprint.Lib.N14_1FinTrc
