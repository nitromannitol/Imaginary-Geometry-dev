import IGBlueprint.Lib.N79_1DkmTop
import IGBlueprint.Lib.N79_1DkfFin
import IGBlueprint.Lib.N80_2Fin
import IGBlueprint.Lib.N80_3FinNod
import IGBlueprint.Lib.N79_1Lwc
import IGBlueprint.Lib.N80_4FinEnt
import IGBlueprint.Lib.N80_4FinExt
import IGBlueprint.Lib.N80_4FinRot
import IGBlueprint.Lib.N81_2ZjnE
import IGBlueprint.Lib.N81_1FinGmk
import IGBlueprint.Lib.N77_0FinTop
import IGBlueprint.Lib.N77_1Fin

/-!
# The last join: 80.2 to 80.5, 81.1, 81.2, 77.0, 77.1

Each node in its frozen words from three texts: 79.1 (`T791`), 80.1 (`T801`) and `ExperimentsEndWell` (78.1 at the levels `u + s`, `u + t`).
Order of the proof: 80.2, 80.3, 80.4, 80.5, 81.1, 81.2, 77.0, 77.1. `allNodes_of_two` has the two open statements below 79.1 in place of 79.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_2Zjn

open IGBlueprint

/-- The text of node 79.1. -/
abbrev T791 : Prop := Root802.T79_1

/-- The text of node 80.1. -/
abbrev T801 : Prop := Root802.T80_1

/-- The text of node 80.4. -/
def Stm80_4 : Prop := Root812I.T804

/-- The text of node 77.1. -/
def Stm77_1 : Prop := ∀ (p : PairParameters), p.good →
    ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)

/-- **Node 79.1** from the remainder of the second line and 78.2. -/
theorem node79_1 (hf : N79_1Dkf.RemainderFullStep true) (h78 : N79_1Dkf.N78_2) : T791 := N79_1Dkm.n79_1_of_two hf h78

/-- **Node 80.2.** -/
theorem node80_2 (h791 : T791) (h801 : T801) : N80_2Fin.Stm80_2 := N80_2Fin.n80_2_of h791 h801

/-- **Node 80.3.** The four texts about the lines of 79.1 are proved. -/
theorem node80_3 (h791 : T791) (h801 : T801) : N80_3Fin.Nod.Stm80_3 :=
  N80_3Fin.Nod.n80_3_of_lines h791 h801 (node80_2 h791 h801) N79_1Dkf.linesNested N79_1Dkf.tipLine
    (N79_1Dkf.lineReferenceSecond N79_1Dkf.foreGapStep)

/-- **Node 80.4.** -/
theorem node80_4 (h791 : T791) (h801 : T801) : Stm80_4 := fun p M hp hM hm =>
  Root80_4.n80_4_of h791 h801 (node80_2 h791 h801) (node80_3 h791 h801) Root80_4.entrance p M hp hM hm
    (N79_1Lwc.lawCode p) (Root80_4.fieldExtension_of_law p hp) QMeas.edgeAngle_borel
    fun μ h1 h2 => (N79_1Lwc.lawCode p μ h1 h2).1

/-- **Node 80.5.** -/
theorem node80_5 (h791 : T791) (h801 : T801) : Stm80_5 :=
  n80_5_of_lines h791 h801 (fun p hp => N79_1Dkf.nested p hp) fun p hp => N79_1Dkf.drivenLines p hp

/-- **Node 81.1.** -/
theorem node81_1 (h791 : T791) (h801 : T801) (h781 : Root812.ExperimentsEndWell) : N81_1Fin.Stm81_1 :=
  N81_1Fin.n81_1_of_end h781 h791 h801 (node80_4 h791 h801) (node80_5 h791 h801)

/-- **Node 81.2.** -/
theorem node81_2 (h791 : T791) (h801 : T801) (h781 : Root812.ExperimentsEndWell) : N81_2Fin.Stm81_2 :=
  N81_1Fin.n81_2_of_end h781 h791 h801 (node80_4 h791 h801) (node80_5 h791 h801)

/-- **Node 77.0.** -/
theorem node77_0 (h791 : T791) (h801 : T801) (h781 : Root812.ExperimentsEndWell) : N77_0Fin.Stm77_0 :=
  N77_0Fin.n77_0_of_nodes (node81_1 h791 h801 h781) (node81_2 h791 h801 h781)

/-- **Node 77.1.** -/
theorem node77_1 (h791 : T791) (h801 : T801) (h781 : Root812.ExperimentsEndWell) : Stm77_1 :=
  N77_1Fin.n77_1_of (node77_0 h791 h801 h781) (node81_1 h791 h801 h781)

/-- **The last join**: the eight nodes from 79.1, 80.1 and `ExperimentsEndWell`. -/
theorem allNodes (h791 : T791) (h801 : T801) (h781 : Root812.ExperimentsEndWell) :
    N80_2Fin.Stm80_2 ∧ N80_3Fin.Nod.Stm80_3 ∧ Stm80_4 ∧ Stm80_5 ∧ N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 :=
  ⟨node80_2 h791 h801, node80_3 h791 h801, node80_4 h791 h801, node80_5 h791 h801, node81_1 h791 h801 h781, node81_2 h791 h801 h781,
    node77_0 h791 h801 h781, node77_1 h791 h801 h781⟩

/-- The same with 79.1 replaced by the remainder of the second line and 78.2. -/
theorem allNodes_of_two (hf : N79_1Dkf.RemainderFullStep true) (h78 : N79_1Dkf.N78_2) (h801 : T801) (h781 : Root812.ExperimentsEndWell) :
    N80_2Fin.Stm80_2 ∧ N80_3Fin.Nod.Stm80_3 ∧ Stm80_4 ∧ Stm80_5 ∧ N81_1Fin.Stm81_1 ∧ N81_2Fin.Stm81_2 ∧ N77_0Fin.Stm77_0 ∧ Stm77_1 :=
  allNodes (node79_1 hf h78) h801 h781

end IGBlueprint.Lib.N81_2Zjn
