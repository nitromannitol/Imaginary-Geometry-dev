import IGBlueprint.Lib.N81_2ZjnG
import IGBlueprint.Lib.N80_1ZEnd
import IGBlueprint.Lib.N78_2Node
import IGBlueprint.Lib.N77_3FinSuh

/-!
# The new last join

`allNodes`: 79.1, 80.1 to 80.5, 81.1, 81.2, 77.0, 77.1, 78.1 in their frozen words from exactly two statements, the remainder of the second line
(`RemainderFullStep true`, 79.1) and `ExperimentsEndWell` (78.1 at the levels `u + s`, `u + t`). Nodes 78.2 and 80.1 have no hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_2Zjo

open IGBlueprint IGBlueprint.Lib.N81_2Zjn

/-- **Node 78.2.** -/
theorem node78_2 : N79_1Dkf.N78_2 := fun I p hp hI hs hm =>
  Root782.n78_2 I p hp hI hs hm fun q hq => (N77_3Fin.corrected q 0 0 hq (by norm_num) (by norm_num)).2.2

/-- **Node 79.1** from the remainder of the second line. -/
theorem node79_1 (hf : N79_1Dkf.RemainderFullStep true) : T791 := N81_2Zjn.node79_1 hf node78_2

/-- 80.2 to 80.5 from the remainder of the second line. -/
theorem nodes80 (hf : N79_1Dkf.RemainderFullStep true) : N80_2Fin.Stm80_2 ∧ N80_3Fin.Nod.Stm80_3 ∧ Stm80_4 ∧ Stm80_5 :=
  have h791 := node79_1 hf
  ⟨node80_2 h791 N80_1Z.node80_1, node80_3 h791 N80_1Z.node80_1, node80_4 h791 N80_1Z.node80_1, node80_5 h791 N80_1Z.node80_1⟩

/-- **The last join.** -/
theorem allNodes (hf : N79_1Dkf.RemainderFullStep true) (h781 : E3.ExperimentsEndWell) :
    T791 ∧ T801 ∧ N80_2Fin.Stm80_2 ∧ N80_3Fin.Nod.Stm80_3 ∧ Stm80_4 ∧ Stm80_5 ∧ N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧
      Stm77_1 ∧ Stm78_1 :=
  have ⟨h791, a, b, c, d, e, f, g, i, j⟩ := allNodes_of_open hf node78_2 N80_1Z.node80_1 h781
  ⟨h791, N80_1Z.node80_1, a, b, c, d, e, f, g, i, j⟩

end IGBlueprint.Lib.N81_2Zjo
