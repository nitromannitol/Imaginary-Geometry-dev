import IGBlueprint.S64DiskData
import IGBlueprint.Lib.N64_6Fin
import IGBlueprint.Lib.N64_7Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S57Rooted
import IGBlueprint.S63Graphs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.6. The two tests defining p and y are in the cover.
The actual gap graph includes the old or rooted field. -/
theorem n64_6 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).oneJoin := by
  exact (Lib.N64_6Fin.n64_6_of n35_3 n47_2 n57_2 n63_7) K w u hK hw hu

/-- 64.7. The matching separating arc turns back toward the
terminal visit, unlike the retained part of the final frontier. -/
theorem n64_7 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).rootedPast := by
  exact (Lib.N64_7Fin.n64_7_of n34_2 n34_3 n34_4 n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7) K w u hK hw hu

end IGBlueprint
