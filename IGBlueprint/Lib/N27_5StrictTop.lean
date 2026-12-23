import IGBlueprint.Lib.Stm27_5
import IGBlueprint.Lib.N27_3StrictTop
import IGBlueprint.Lib.N27_5FinAsmB
import IGBlueprint.Lib.N27_5FinMark
import IGBlueprint.Lib.N27_5FinHR

/-!
# Node 27.5: the assembly

`n27_5_of`: the frozen statement of node 27.5 from the second clause
of node 27.1 (`ShrinkingTrials`) and the short helpers of a conical ray as paths (`ConicPath`).
The heights of these helpers are read by `N27_5FinHR.heightRead`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N27_5Final

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- **Node 27.5** from its two open inputs. -/
theorem n27_5_of (hS : ∀ k, flowing k → ShrinkingTrials k)
    (hC : ∀ k, flowing k → N27_5Fin.ConicPath k) : IGBlueprint.Lib.Stm.n27_5 :=
  N27_5Fin.n27_5_from (N27_3Final.n27_3_of hS)
    (fun k hk T hT => N27_3K13.pairCuts_of_cuts hk (bddCuts hk hT))
    (fun k hk => N27_5Fin.conicHelp_of (N27_5FinHR.heightRead hk) (hC k hk))

end IGBlueprint.Lib.N27_5Final
