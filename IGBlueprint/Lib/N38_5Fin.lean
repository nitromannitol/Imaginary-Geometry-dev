import IGBlueprint.Lib.N38_5FinAsm
import IGBlueprint.Lib.N38_5FinBack
import IGBlueprint.Lib.N38_5FinCut
import IGBlueprint.Lib.N38_5FinLaw

/-!
# Node 38.5: critical multiplicity in prime ends

`n38_5`: almost surely, a critical chord for `4 < K < 8` visits no point of the closed half-plane three times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 38.5.** -/
theorem n38_5 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ z ∈ closure half, c.visits z ≤ 2 :=
  n38_5_of fixedStep rimStep lawStep sideStep sepStep backStep cutStep K hK

end IGBlueprint.Lib.N38_5Fin
