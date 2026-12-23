import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N53_3FinTop
import IGBlueprint.Lib.N53_3FinBks
import IGBlueprint.Lib.N53_3FinMeM
import IGBlueprint.Lib.N53_1Fin

/-!
# Node 53.3: real target readings below eight

The text of the shared repository (`Typed`) asks in its first clause that `ConeVisits.record` be measurable; its last entry `outerPatch` picks a period
representative at a random window, and nothing says that this is measurable (the fault found in 46.2). Proved here is `Corrected`: the same text with the
corrected record `N46_2Fin.record'` of 46.2 and 53.1, whose last entry is the field outside in the pin outside.

`n53_3_of`: from 53.1 (either corrected form), 34.4 and 36.2 (repaired). `n53_3_end`: 53.1 is replaced by its own inputs. 53.2 is used as proved.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)

/-- **The arms run to infinity**, from 34.4. -/
theorem armEnd (h34 : IGBlueprint.Lib.Stm.n34_4) : ArmEnd := armEnd_of (N53_1Fin.armStep h34)

/-- **Node 53.3, corrected**, from 53.1. -/
theorem n53_3_of (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) (h53 : N53_1Fin.Corrected ∨ N53_1Fin.Versioned) : Corrected :=
  corrected_of h34 h36 (armEnd h34) measStep bankStep h53

/-- **Node 53.3, corrected**, with 53.1 from its inputs. `Split` is the splitting lemma of 33.2, a theorem. -/
theorem n53_3_end (hs : N46_2Fin.Split) (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : Corrected :=
  n53_3_of h34 h36 (.inl (N53_1Fin.n53_1_corrected_of hs h34 h36))

/-- The same with 36.2 from 34.2, 34.3, 34.4 and 35.3. -/
theorem n53_3_all (hs : N46_2Fin.Split) (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : N36_2Fin.Open35_3) : Corrected :=
  n53_3_end hs h4 (N36_2Fin.n36_2_end h2 h3 h4 h35)

end IGBlueprint.Lib.N53_3Fin
