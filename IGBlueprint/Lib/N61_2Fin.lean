import IGBlueprint.Lib.N61_2FinNea
import IGBlueprint.Lib.N61_2FinCha
import IGBlueprint.Lib.N61_2FinWrs
import IGBlueprint.Lib.N61_2FinJmp
import IGBlueprint.Lib.N61_2FinTrn
import IGBlueprint.Lib.N61_2FinMar
import IGBlueprint.Lib.N61_2FinHit
import IGBlueprint.Lib.N61_2FinNst

/-!
# Node 61.2: interior location of fusion

`n61_2_of`: 61.2 (`Statement`, Lib/N61_2FinDefs.lean), from 35.3 alone. 47.2, 51.1, 58.1, 60.1 are not used as
inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 61.2**, conditional on 35.3. -/
theorem n61_2_of (h35 : Open35_3) :
    ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
      let P := w.field K
      let D := fun g => fusedAt K w g u
      (∀ᵐ g ∂P, (Fusion.past (D g)).finish ∈ half ∧ ∃ q : ℚ, lastChart (D g) (q : ℝ).toNNReal) ∧
      ∀ q : ℚ, let t := (q : ℝ).toNNReal
               Conditional P (fun g => (Fusion.r (D g)).past t) id (fun _ J =>
                 ∀ N, circleNull N → ∀ᵐ g ∂J, lastChart (D g) t → (closingSegment (D g) t).finish ∉ N) :=
  statement_of chartStep (landStep wordStep jumpStep moveStep) markovStep nearStep tendStep nullStep accessStep hitMeas h35

example (h35 : Open35_3) : Statement := n61_2_of h35

end IGBlueprint.Lib.N61_2Fin
