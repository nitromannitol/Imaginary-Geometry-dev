import IGBlueprint.S33AreaData
import IGBlueprint.Targets
import IGBlueprint.S23
import IGBlueprint.Lib.N33_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 33.1. All targets in the original half-plane chart. Compose
with f to read the physical projection. The area excludes the whole
boundary, even for a positive-area Jordan curve. -/
theorem n33_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K)
    (U : Window) (x y : Sph) (f : SphereMap) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) x y) :
    filledTargets K w ∧ mutualChord (paired K w) K f U ∧
    AEMeasurable (areaPath U) (chordIn f K w) ∧
    (∀ᵐ c ∂chordIn f K w, c.fillsByArea U ∧
      (w.nonneg → ∀ t, areaPath U c.rev t = areaPath U c (areaLength U-t))) ∧
    (w.nonneg → HasLawOn (chordIn f K w)
      (fun c t => areaPath U c (areaLength U-t))
      ((chordIn (f ∘ exchange) K (w.complement K)).map (areaPath U))) := by
  exact Lib.N33_1Fin.n33_1 K w hK hw U x y f hb hf

end IGBlueprint
