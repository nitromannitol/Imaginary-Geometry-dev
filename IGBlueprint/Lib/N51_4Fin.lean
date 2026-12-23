import IGBlueprint.Lib.N51_4FinAsm
import IGBlueprint.Lib.N51_4FinCnd
import IGBlueprint.Lib.N51_4FinCrt
import IGBlueprint.Lib.N51_4FinGrm
import IGBlueprint.Lib.N51_4FinCut

/-!
# Node 51.4: germ of the target for branchable profiles

`n51_4_of` proves the agreed text (`Statement` in `N51_4FinDefs`) from 35.3 and the first clause of 50.2. `n51_4_field` is the separate clause that the
audit asks for: after the cut the field is the ordinary unweighted one, given the past. It needs 35.3 only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **51.4**, from 35.3 and the first clause of 50.2. -/
theorem n51_4_of (h35 : Open35_3) (h50 : Used50_2) : Statement :=
  statement_of cutStep condStep critStep chartStep h35 h50

/-- **After the cut the field is the unweighted one**, given the past. -/
theorem n51_4_field (h35 : Open35_3) (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    let d := fun g => fusedAt K w g u
    let c := piCut ∘ d
    let field := fun g => (c g).field K g
    Given (w.field K) (fun g => (Fusion.code (d g), oneMark (Fusion.r (d g)) (c g).index (c g).t)) field
      (fun _ => Word.bare.field K) :=
  (cutStep h35 K w hK hw u hu).1

end IGBlueprint.Lib.N51_4Fin
