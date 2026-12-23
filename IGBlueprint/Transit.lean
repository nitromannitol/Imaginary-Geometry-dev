import IGBlueprint.TransitData
import IGBlueprint.Lib.N64_8Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S63Graphs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.8. Every gap can be used. First and last are first
visits to the two lifted ends in global inward order. -/
theorem n64_8 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∀ s, BackwardsOn d.X (d.joined s)) ∧
      d.betweenJoins d.J ∧ d.joined.ordered d.X ∧
      ∀ C F, let j := Transit.mk d C F
             j.valid → j.growth := by
  exact (Lib.N64_8Fin.n64_8_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7) K w u hK hw hu

end IGBlueprint
