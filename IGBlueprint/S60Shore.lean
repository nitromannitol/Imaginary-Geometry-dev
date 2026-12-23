import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N60_2Fin
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.Lib.N60_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 60.1. The null tests use boundary measure class in the
respective prime-end coordinates. The targets may repeat. -/
theorem n60_1 (K : ℝ) (w : Word) (z : SeedList) (hK : narrow K)
    (hw : w.branching K) (hz : range z ⊆ H) :
    ∀ᵐ g ∂w.field K, ∀ i,
      (fusedAt K w g (z i)).exposedShore (radialComparisons K w (z i)) := by
  exact (Lib.N60_1Fin.n60_1_of n35_3 n47_2) K w z hK hw hz

/-- 60.2. Both possible rotations are retained. -/
theorem n60_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneTurn := by
  exact Lib.N60_2Fin.n60_2 K w u hK hw hu

end IGBlueprint
