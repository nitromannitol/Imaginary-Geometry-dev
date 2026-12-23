import IGBlueprint.Lib.N68_4FinLow
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N27_6Fin

/-!
# Node 68.4: topological noncrossing of the filling

The text as typed is false at `K = 6` and says nothing about words which are not legal. `Statement` (`N68_4FinDefs`) is the corrected text: the word has a stopped
profile, and the filling is given with its order, by `stoppedFilling` (68.3) below eight and by `highOrder` (44.1) from eight on.

`n68_4_of`: the corrected statement from the inputs. Hypotheses: 34.2, 34.3, 34.4, 35.3, and those of 68.3 (`N68_3Fin.n68_3_of`): the first clause of 51.3 and 64.7 over the
rooted filling `rootFillN`, 64.5, the parts `Used66_3` and `BankMatch` of 66.3, the step `RideStep` of 65.4, 67.1, the repaired 25.6. From eight on only 25.6 is used.
Not used: 44.3, 60.4, 68.1, 68.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin (rootFillN)

/-- **68.4, topological noncrossing of the filling**, corrected, from its open inputs. -/
theorem n68_4_of (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h35 : N36_2Fin.Open35_3)
    (h51 : N68_3Fin.Open51_3 rootFillN) (h64 : N64_5Fin.Statement) (h647 : N67_2Fin.Open64_7 rootFillN)
    (h66 : N56_9Fin.Used66_3) (hB : N67_1Fin.BankMatch) (hR : N65_4Fin.RideStep) (h67 : N56_9Fin.Open67_1) (h25 : N43_2Fin.R25.Repaired25_6) : Statement := by
  intro K w G hK hw hl hh U a b f hb hf
  have h : N68_3Fin.Inp rootFillN := ⟨h35, h51, h64, h647, h66, hB, hR, h67, h25⟩
  rcases lt_or_ge K 8 with h8 | h8
  · filter_upwards [low_ae h2 h3 h4 h ⟨hK, h8⟩ hw, (N68_3Fin.statement_of h K w ⟨hK, h8⟩ hw).2.1 G (hl h8)] with g a1 a2
    rw [a2]
    exact both_of a1.1 a1.2 hb hf
  · exact statement_high (N43_3Fin.n43_3_of h25 N27_6Fin.n27_6) N43_4Fin.n43_4 K w G h8 (N56_9Fin.twoEnded_of hw) (hh h8) U a b f hb hf

end IGBlueprint.Lib.N68_4Fin
