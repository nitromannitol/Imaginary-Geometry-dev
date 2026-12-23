import IGBlueprint.Lib.Stm53_4
import IGBlueprint.Lib.Stm56_4
import IGBlueprint.Lib.N56_4FinAsm
import IGBlueprint.Lib.N56_4FinCol
import IGBlueprint.Lib.N56_4FinLoc
import IGBlueprint.Lib.N56_4FinRay
import IGBlueprint.Lib.N56_4FinGap
import IGBlueprint.Lib.N56_4FinBak
import IGBlueprint.Lib.N56_4FinMir
import IGBlueprint.Lib.N56_4FinHit
import IGBlueprint.Lib.N56_4FinVis

/-!
# Node 56.4: low-variance original-circle levels in the collision window

`n56_4_of`: the frozen statement from one clause of 53.4: the low strip is the inward graph. `n56_4_of_53_4`: the same from the text of 53.4.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 56.4**, from the second clause of 53.4. -/
theorem n56_4_of (h : ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p)) : IGBlueprint.Lib.Stm.n56_4 :=
  frozen (n56_4_of_steps colStep locStep rayStep rimStep gapStep denStep backStep mirStep driftStep turnStep hitStep plnStep visStep h)

/-- **Node 56.4**, from the text of 53.4. -/
theorem n56_4_of_53_4 (h : IGBlueprint.Lib.Stm.n53_4) : IGBlueprint.Lib.Stm.n56_4 :=
  n56_4_of fun K p hK hp => (h K p hK hp).2.1

end IGBlueprint.Lib.N56_4Fin
