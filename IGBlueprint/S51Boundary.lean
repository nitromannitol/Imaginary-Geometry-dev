import IGBlueprint.S51BoundaryData
import IGBlueprint.HighSlit
import IGBlueprint.Lib.N51_1Fin
import IGBlueprint.S35Targets
import IGBlueprint.S49Root

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 51.1. Everything except the test of area is invariant
under changing the Jordan chart. The null assertion is open area. -/
theorem n51_1 (K : ℝ) (w : Word) (e : BoundaryList)
    (hK : narrow K) (hw : w.branching K) (he : e.good) :
    boundaryDisks K w e ∧
    ∀ U a b f, StripChart f U a b →
      ∀ᵐ g ∂w.field K,
        volume (pt ⁻¹' (U ∩ f '' (boundaryTree K w e g).skeleton)) = 0 := by
  exact (Lib.N51_1Fin.n51_1_of n35_3 n49_2) K w e hK hw he

end IGBlueprint
