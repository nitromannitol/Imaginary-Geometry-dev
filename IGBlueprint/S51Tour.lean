import IGBlueprint.S51TourData
import IGBlueprint.BoundaryTour
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N51_2Fin
import IGBlueprint.Lib.N51_3Fin
import IGBlueprint.S36Jordan
import IGBlueprint.S49Root

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 51.2. A common prefix is compared as a directed curve.
The two limits are simultaneous over the whole remaining list. -/
theorem n51_2 (K : ℝ) (w : Word) (e : BoundaryList) (U : Window) (a b : Sph)
    (f : SphereMap) (hK : narrow K) (hw : w.twoEnded K) (he : e.good)
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b) :
    ∀ᵐ g ∂w.field K, (boundaryTree K w e g).smallSuffixes (onSphere U) f := by
  exact (Lib.N51_2Fin.n51_2_of n35_3) K w e U a b f hK hw he hb hf

/-- 51.3. Use one common area curve for every prescribed list.
At this point the definition imposes no comparison with a
two-color stopped order. -/
theorem n51_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.twoEnded K) :
    toursBoundary K w (treeFill K w) ∧
    (∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w) ∧
    (w.filling K → treeFill K w =ᵐ[w.field K] insertedFill K w) := by
  exact (Lib.N51_3Fin.n51_3_of n36_2 n35_3 n49_2) K w hK hw

end IGBlueprint
