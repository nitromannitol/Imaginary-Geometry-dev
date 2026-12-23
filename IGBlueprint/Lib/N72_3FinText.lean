import IGBlueprint.S72CollisionData
import IGBlueprint.Lib.N64_8FinBnd

/-!
# Node 72.3: names and statement
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib

/-! ### Names

The texts are those of `S72ConeData` and `S72CollisionData`. -/

export IGBlueprint (ConeCollision)
export IGBlueprint.ConeProfile (markedWord markedLaw fusionTime occupied shape banks)
export IGBlueprint.ConeCollision (collisionTime reflected reverseDriver oriented)

/-- **72.3** in the wording of the shared main. -/
def Statement : Prop := ∀ (p : ConeProfile) (_hp : p.good) (_hr : p.a₀ ≤ p.r)
    (_hc : p.c < avoid p.K),
    ∀ᵐ x ∂markedLaw p, oriented p x fun q y =>
      ∃ d : ConeCollision, d.record q y

end IGBlueprint.Lib.N72_3Fin
