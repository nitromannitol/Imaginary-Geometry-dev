import IGBlueprint.S64CellData
import IGBlueprint.Lib.N64_2Fin
import IGBlueprint.S35Targets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 64.2. Even when a target is selected from the list after
sampling, the intrinsic graph uses the actual restricted field. -/
theorem n64_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    (∀ e ∈ frontier half \ {pt 0},
      ¬ (if e = pole then w else w.retarget K (value e).re).filling K →
      ∀ᵐ g ∂w.field K, (TargetFrame.mk K w e g).reduction u) ∧
    ∀ E : BoundaryList, E.original → ∀ᵐ g ∂w.field K,
      ∃ i, let d := TargetFrame.mk K w (E i) g
           (fusedAt K w g u).witness (E i) ∧ d.reduction u ∧
           ∃ C, d.surrounds C u := by
  exact (Lib.N64_2Fin.n64_2_of n35_3) K w u hK hw hu

end IGBlueprint
