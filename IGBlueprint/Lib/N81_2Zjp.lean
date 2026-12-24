import IGBlueprint.Lib.N81_2ZjnG
import IGBlueprint.Lib.N80_1ZEnd
import IGBlueprint.Lib.N79_1DmfNod

/-!
# Nodes 79.1 and 80.2 to 80.5 without hypotheses; the last join from `ExperimentsEndWell` alone

`node79_1` is `N79_1Dmf.n79_1`. Nodes 80.2 to 80.5 use 79.1 and 80.1 only. Nodes 81.1, 81.2, 77.0, 77.1, 78.1 still take `E3.ExperimentsEndWell`
(78.1 at the levels `u + s`, `u + t`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_2Zjp

open IGBlueprint IGBlueprint.Lib.N81_2Zjn

/-- **Node 79.1.** -/
theorem node79_1 : T791 := fun p I hp hI hs hm => N79_1Dmf.n79_1 p I hp hI hs hm

/-- **Node 80.2.** -/
theorem node80_2 : N80_2Fin.Stm80_2 := N81_2Zjn.node80_2 node79_1 N80_1Z.node80_1

/-- **Node 80.3.** -/
theorem node80_3 : N80_3Fin.Nod.Stm80_3 := N81_2Zjn.node80_3 node79_1 N80_1Z.node80_1

/-- **Node 80.4.** -/
theorem node80_4 : Stm80_4 := N81_2Zjn.node80_4 node79_1 N80_1Z.node80_1

/-- **Node 80.5.** -/
theorem node80_5 : Stm80_5 := N81_2Zjn.node80_5 node79_1 N80_1Z.node80_1

/-- **The last join**, from one open statement. -/
theorem allNodes (h781 : E3.ExperimentsEndWell) :
    N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 ∧ Stm78_1 :=
  ⟨node81_1 node79_1 N80_1Z.node80_1 h781, node81_2 node79_1 N80_1Z.node80_1 h781, node77_0 node79_1 N80_1Z.node80_1 h781,
    node77_1 node79_1 N80_1Z.node80_1 h781, node78_1 node79_1 N80_1Z.node80_1 h781⟩

end IGBlueprint.Lib.N81_2Zjp
