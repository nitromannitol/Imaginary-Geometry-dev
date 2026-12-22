import IGBlueprint.Lib.N38_3FinAsm
import IGBlueprint.Lib.N38_3FinChord
import IGBlueprint.Lib.N38_3FinDet
import IGBlueprint.Lib.N38_3FinRadStep
import IGBlueprint.Lib.N38_3FinOwn
import IGBlueprint.Lib.N38_3FinFul
import IGBlueprint.Lib.N38_3FinGrm
import IGBlueprint.Lib.N38_3FinNoh

/-!
# Node 38.3: first visits to the original circle

`n38_3_of`: the frozen statement `IGBlueprint.n38_3` from the two remaining steps `UpCopy` and `LowCopy`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **38.3**, given the two comparisons of the unforced side with the driver without force. -/
theorem n38_3_of (up : UpCopy) (low : LowCopy) (K ρ μ w : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    ∀ᵐ r ∂OneRadial K ρ μ w fullTurn,
      let A := r.firstCircle true
      let B := r.firstCircle false
      (avoid K ≤ ρ → A = ∅) ∧
      (ρ < avoid K → dimH A = ENNReal.ofReal (forcedDim K ρ)) ∧
      (K < 8 → dimH B = ENNReal.ofReal (2-8/K)) ∧
      (8 ≤ K → hasArc B ∧ ∃ z ∈ B, 2 ≤ r.path.visits (pt z)) :=
  n38_3_of_steps radStep (chordStep ownStep fullStep up low germStep hitStep sideStep doubleStep) noHitStep
    K ρ μ w hK hr

end IGBlueprint.Lib.N38_3Fin
