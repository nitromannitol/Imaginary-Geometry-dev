import IGBlueprint.Lib.N48_5FinAsm
import IGBlueprint.Lib.N48_5FinCel
import IGBlueprint.Lib.N49_1Fin
import IGBlueprint.Lib.N49_2Fin

/-!
# Node 48.5: the critical pair, its filling and the reversal

`n48_5_of`: the 48.5 of the shared main (`Statement` in `N48_5FinDefs.lean`), from 34.2, 34.3, 34.4, 35.3, the first clause of 51.3 and 68.3. The last two are over
the rooted filling `RF = N49_2Fin.rootFillN` of 49.2.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N48_5Fin

/-- **48.5**, from its open inputs. -/
theorem n48_5_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) (h51 : N68_3Fin.Open51_3 RF) (h68 : N68_3Fin.Statement RF) : Statement :=
  have S := N49_1Fin.steps36 h2 h3 h4 h35
  statement_of (fun K hK => S.repaired K hK) h51 h68
    (treeStep_of S (N49_2Fin.n49_2_of h2 h3 h4 h35) pairStep cellStep Tou.tourStep)

end IGBlueprint.Lib.N48_5Fin
