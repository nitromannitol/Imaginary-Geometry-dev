import IGBlueprint.S49FillData
import IGBlueprint.FusionCells
import IGBlueprint.Lib.N49_4Fin
import IGBlueprint.S35Targets
import IGBlueprint.S51Tour

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 49.4. The collapse clock is constant exactly on the
insertion intervals of the corresponding cells and their ends. -/
theorem n49_4 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.filling K) :
    insertsInChord K w (insertedFill K w) ∧
    (∀ G, insertsInChord K w G → G =ᵐ[w.field K] insertedFill K w) ∧
    (∀ v ∈ frontier half, ∀ᵐ g ∂w.field K,
      targetBranch K w v g = (graphPath K w g).through {v}) := by
  exact (Lib.N49_4Fin.n49_4_of n35_3 n51_3) K w hK hw

end IGBlueprint
