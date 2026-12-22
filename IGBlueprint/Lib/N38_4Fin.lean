import IGBlueprint.Lib.N38_4FinCount
import IGBlueprint.Lib.N38_4FinSteps

/-!
# Node 38.4: repeats on a critical shore

The set `e.physicalRay ∩ c.multiple` is `c.repetitions e.physicalRay` of the frozen file, written out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N38_4Fin

open IGBlueprint

/-- **Node 38.4.** Both open shores in one sample. -/
theorem n38_4 (K : ℝ) (hK : narrow K) :
    ∀ᵐ c ∂critical K, ∀ e : Side, let B := e.physicalRay ∩ c.multiple
      B.Nonempty ∧ B.Countable :=
  n38_4_of frontStep backStep onceStep twiceStep countStep K hK

end IGBlueprint.Lib.N38_4Fin
