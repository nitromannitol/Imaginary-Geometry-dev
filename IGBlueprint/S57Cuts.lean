import IGBlueprint.S57CutsData
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N57_1Fin
import IGBlueprint.Lib.N58_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 57.1. The real parameter x chooses the temporary closing.
All cuts are compared before any noninjective boundary projection. -/
theorem n57_1 (K : ℝ) (s : Side) (x : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    ∀ᵐ h ∂s.rootLaw K, (rootBranch K s x (pt u) h).rootCuts := by
  exact (Lib.N57_1Fin.n57_1_of n35_3) K s x u hK hu

/-- 58.1. The extra statement about all rooted disks uses
the list with the original closing included as in 51.1. -/
theorem n58_1 (K : ℝ) (w : Word) (e : BoundaryList) (hK : narrow K)
    (hw : w.branching K) (he : e.original) :
    (∀ u ∈ H, ∀ᵐ g ∂w.field K, (fusedAt K w g u).witnessInterval e) ∧
    (e.good → ∀ᵐ g ∂w.field K,
      ∀ U ∈ componentsOf (half \ (boundaryTree K w e g).skeleton),
        ∃ u ∈ H, let d := fusedAt K w g u
                 d.cell = U ∧ d.witnessInterval e) := by
  exact (Lib.N58_1Fin.n58_1_of n35_3) K w e hK hw he

end IGBlueprint
