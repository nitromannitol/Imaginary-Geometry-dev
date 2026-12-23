import IGBlueprint.Lib.N65_3FinBiK
import IGBlueprint.Lib.N65_3FinWst

/-!
# Node 65.3 from its inputs

`n65_3_of`: 65.3 in the wording of the shared main (`Statement`, N65_3FinDefs) from `N66_3Fin.Inp`, that is 35.3, 47.2, the first clause of 50.2 and 63.7. `n65_3_of_inputs`: the same with the
four inputs written out. `crossLeft`: the crossing at the new birth lift. Nothing of 65.4, 66.3, 67, 68 is used.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **The crossing at the new birth lift.** -/
theorem crossLeft (hi : N66_3Fin.Inp) : CrossStep .left := crossLeft_of_wall hi (wallStep hi)

/-- **65.3**, from its inputs. -/
theorem n65_3_of (hi : N66_3Fin.Inp) : Statement := statement_of_wall (wallStep hi) hi.h35 hi.h47 hi.h50 hi.h63

/-- **65.3**, with the four inputs written out: 35.3, 47.2, the first clause of 50.2, 63.7. -/
theorem n65_3_of_inputs (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement :=
  n65_3_of ⟨h35, h47, h50, h63⟩

end IGBlueprint.Lib.N65_3Fin
