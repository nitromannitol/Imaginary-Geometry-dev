import IGBlueprint.Lib.N33_1FinAsm
import IGBlueprint.Lib.N33_1FinInt
import IGBlueprint.Lib.N33_1FinDetCirc
import IGBlueprint.Lib.N33_1FinDetMove
import IGBlueprint.Lib.N33_1FinDetRead
import IGBlueprint.Lib.N33_1FinArMain
import IGBlueprint.Lib.N33_1FinHoMain
import IGBlueprint.Lib.N33_1FinFieMain
import IGBlueprint.Lib.N33_1FinBd
import IGBlueprint.Lib.N33_1FinFil

/-!
# Node 33.1: ordinary filling, area, inverse field and target projections

The frozen statement, from the eleven steps of `N33_1FinDefs` and the nodes 19.2 (`fills`) and 19.3 (`reverses`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 33.1.** -/
theorem n33_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K)
    (U : Window) (x y : Sph) (f : SphereMap) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) x y) :
    filledTargets K w ∧ mutualChord (paired K w) K f U ∧
    AEMeasurable (areaPath U) (chordIn f K w) ∧
    (∀ᵐ c ∂chordIn f K w, c.fillsByArea U ∧
      (w.nonneg → ∀ t, areaPath U c.rev t = areaPath U c (areaLength U-t))) ∧
    (w.nonneg → HasLawOn (chordIn f K w)
      (fun c t => areaPath U c (areaLength U-t))
      ((chordIn (f ∘ exchange) K (w.complement K)).map (areaPath U))) :=
  n33_1_of_steps holeStep boundaryStep circularStep interiorStep fieldStep chartStep areaStep transportStep clockStep
    readStep revStep fills reverses K w hK hw U x y f hb hf

end IGBlueprint.Lib.N33_1Fin
