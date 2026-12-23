import IGBlueprint.S60LapData
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S59Side
import IGBlueprint.Lib.N60_3Fin
import IGBlueprint.Lib.N60_4Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 60.3. The single choice of color fixes the orientation and
the same forward tail for every compact subarc. -/
theorem n60_3 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∃ s T, (fusedAt K w g u).perimeterWord s T := by
  exact (Lib.N60_3Fin.n60_3_of n35_3 n47_2 n59_1) K w u hK hw hu

/-- 60.4. The comparison family can be enlarged by any
preassigned countable list of valid candidates. -/
theorem n60_4 (K : ℝ) (w : Word) (u : ℂ) (L : Set Candidate) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H)
    (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w) :
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∃ s I T, d.oldLap s I T) ∧
        d.lateSides (L ∪ radialComparisons K w u) := by
  exact (Lib.N60_4Fin.n60_4_of n35_3 n47_2 n59_1) K w u L hK hw hu hc hl

end IGBlueprint
