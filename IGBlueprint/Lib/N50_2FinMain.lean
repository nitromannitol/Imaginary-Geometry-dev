import IGBlueprint.Lib.N50_2FinAsm
import IGBlueprint.Lib.N50_2FinBck
import IGBlueprint.Lib.N50_2FinBst
import IGBlueprint.Lib.N50_2FinTmf
import IGBlueprint.Lib.N50_2FinEnt
import IGBlueprint.Lib.N50_2FinExs
import IGBlueprint.Lib.N36_2FinEnd
import IGBlueprint.Lib.N48_3Fin
import IGBlueprint.Lib.N48_4Fin
import IGBlueprint.Lib.N49_5Fin

/-!
# Node 50.2: what is left

`inps_of`: the inputs follow from 34.2, 34.3, 34.4 and 35.3. `statement_open`: node 50.2 from these four inputs and
from the three steps `StemStep`, `BandForm → LawStep`, `LastStep`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **The inputs** of the steps. -/
theorem inps_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Inp := by
  have h36 : N36_2Fin.Repaired36_2 := N36_2Fin.n36_2_end (by intro _ _ _ _ _ P; exact h2 P) h3 h4 h35
  have h1 : Dev48_1 := N48_1Fin.dev48_1_of h4 h36
  have h3' : Dev48_3 := N48_3Fin.dev48_3_of h4 h36
  have h5 : N36_2Fin.Open34_5 := N34_5Fin.n34_5_top (by intro _ _ _ _ _ P; exact h2 P) h3 h4
  exact ⟨by intro _ _ _ _ _ P; exact h2 P, h3, h4, h35, h36, h1, h3', N48_4Fin.dev48_4_of h4 h5 h1 h3'⟩

/-- **The assembly with the proved steps.** -/
theorem statement_open (stem : StemStep) (law : BandForm → LawStep) (last : LastStep) (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4)
    (h35 : Open35_3) : Statement :=
  statement_of ⟨covStep, fldStep, backStep, siteStep, resStep, pathStep, bandStep, stem, law bandForm, typStep, exStep, measStep, tailStep, last⟩
    (inps_of (by intro _ _ _ _ _ P; exact h2 P) h3 h4 h35) (N49_5Fin.n49_5_of h35)

end IGBlueprint.Lib.N50_2Fin
