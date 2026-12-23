import IGBlueprint.Lib.N65_1FinSho
import IGBlueprint.Lib.N65_1FinGlu
import IGBlueprint.Lib.N65_1FinGeo
import IGBlueprint.Lib.N59_1Fin
import IGBlueprint.Lib.N60_4Fin
import IGBlueprint.Lib.N64_4Fin

/-!
# Node 65.1: the original-word witness at every forward perimeter visit

`strong_of_arm`: the strong form, in which the cuts come from one countable set of turns fixed before the sample, from the step `ArmStep` and the statements of
35.3, 47.2, 57.2 and 63.7. The nodes 60.4 and 64.4 follow from these inputs. `open65_1_of_arm`: the statement of the node.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **The strong form of node 65.1 from the step of the banks.** -/
theorem strong_of_arm (s2 : ArmStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) : Strong :=
  strong_of fitStep shoreStep sideStep s2 geoStep glueStep h35 h47 h57 (N60_4Fin.n60_4_of h35 h47 N59_1Fin.n59_1) h63 (N64_4Fin.n64_4_of h35 h57 h63)

/-- **Node 65.1 from the step of the banks.** -/
theorem open65_1_of_arm (s2 : ArmStep) (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) :
    N65_2Fin.Open65_1 := open65_1_of_strong (strong_of_arm s2 h35 h47 h57 h63)

end IGBlueprint.Lib.N65_1Fin
