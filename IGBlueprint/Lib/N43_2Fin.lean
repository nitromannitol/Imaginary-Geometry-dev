import IGBlueprint.Lib.Stm43_2
import IGBlueprint.Lib.Stm31_2
import IGBlueprint.Lib.N43_2FinPol
import IGBlueprint.Lib.N43_2FinTal

/-!
# Node 43.2: continuous landing and harmonic measure

`n43_2_of`: the frozen statement of node 43.2, from the frozen statement of node 31.2 and the third clause of node 25.6 in the
wording of the other group (`R25.Repaired25_6`). The input 27.6 is not used.

* The ray lands (`landStep`): boundary chords over intervals without changes are represented by rays (`chordStep`); the ray does not
  cross them (`contactStep`), so it cannot oscillate (`barrierStep`).
* It misses null sets (`nullStep`): comparison with the field of a constant height, which is invariant under translations.
* It misses the pole for a constant height and `k > 2` (`poleStep`): inversion and the bound of 25.6.
* The curves of the ray converge (`closeStep`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N43_2Fin

/-- **Node 43.2**, from the frozen statement of 31.2 and the repaired statement of 25.6. -/
theorem n43_2_of (h31_2 : IGBlueprint.Lib.Stm.n31_2) (h25_6 : R25.Repaired25_6) : IGBlueprint.Lib.Stm.n43_2 :=
  n43_2_of_steps (landStep h31_2) (nullStep h31_2) (poleStep h31_2 h25_6) closeStep

end IGBlueprint.Lib.N43_2Fin
