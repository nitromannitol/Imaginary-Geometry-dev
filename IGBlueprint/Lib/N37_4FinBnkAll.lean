import IGBlueprint.Lib.Stm37_4
import IGBlueprint.Lib.N37_4FinBnkTwG
import IGBlueprint.Lib.N37_4FinBnkStp
import IGBlueprint.Lib.N37_4FinBnkHldA
import IGBlueprint.Lib.N37_4FinBnkHldB
import IGBlueprint.Lib.N37_4FinBnkRadF
import IGBlueprint.Lib.N37_4FinBnkAppE
import IGBlueprint.Lib.N37_4FinBnkOrbI
import IGBlueprint.Lib.N37_4FinBnkCutLat
import IGBlueprint.Lib.N37_4FinBnkCutTop
import IGBlueprint.Lib.N37_4FinBnkTwC
import IGBlueprint.Lib.N37_4FinBnkIdxE
import IGBlueprint.Lib.N37_4FinBnkWay
import IGBlueprint.Lib.N37_4FinBnkPasA
import IGBlueprint.Lib.N37_4FinBnkFaiA
import IGBlueprint.Lib.N37_4FinBnkEndD
import IGBlueprint.Lib.N37_4FinBnkPlaD
import IGBlueprint.Lib.N37_4FinTipKer
import IGBlueprint.Lib.N37_4FinTipPth
import IGBlueprint.Lib.N37_4FinLawInhE
import IGBlueprint.Lib.N37_4FinLawSel
import IGBlueprint.Lib.N37_4FinCrdAll
import IGBlueprint.Lib.N37_4FinCrdEnd
import IGBlueprint.Lib.N37_4FinRed

/-!
# Node 37.4: the assembly

`twinRead`, `bankPath`: the last steps of the node. `n37_4`: **the node**, "Proper-domain two-angle law in IV 1.11", with the frozen statement and
without hypotheses.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib

theorem twinRead : TwinRead := twinRead_of (planeMeet lensFit) indexStep freeStep pastStep fairStep (endStep lensFit)

theorem bankStep_path (h : BankPath) : BankStep :=
  bankStep_from inheritStep bankMean h faceStep passStep measStep fieldStep (localStep passStep)

theorem tipStep : TipStep := tipStep_from inheritStep tipKernel tipPath faceStep passStep measStep fieldStep (localStep passStep)

/-- **In a face, the second ray is the path of the field from the opening.** -/
theorem bankPath : BankPath :=
  bankPath_of holdFlow neverStep tipOnce radiusStep approach missStep orbitStep freeLater cutStep twinRead

/-- **37.4.** -/
theorem n37_4 : IGBlueprint.Lib.Stm.n37_4 :=
  n37_4_rest measStep chordStep lensStep (localStep passStep) sealStep (bankStep_path bankPath) tipStep

end IGBlueprint.Lib.N37_4Fin
