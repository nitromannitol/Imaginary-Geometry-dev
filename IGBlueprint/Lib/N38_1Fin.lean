import IGBlueprint.Lib.N38_1FinAsm
import IGBlueprint.Lib.N38_1FinLev
import IGBlueprint.Lib.N38_1FinTri
import IGBlueprint.Lib.N38_1FinCo
import IGBlueprint.Lib.N38_1FinDn

/-!
# Node 38.1: multiplicity for an ordinary filling chord
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 38.1.** -/
theorem n38_1 (K : ℝ) (w : Word) (hK : 8 ≤ K) (hw : w.filling K) (hl : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    (∀ z ∈ frontier U, ∀ᵐ c ∂chordIn f K w, c.visits z = 1) ∧
    ∀ᵐ c ∂chordIn f K w, c.chordCounts U f ∧
      x ∉ c.multiple ∧ y ∉ c.multiple :=
  n38_1_of countStep chartStep singleStep cutStep goodStep denseStep tripleStep K w hK hw hl U x y f hf

end IGBlueprint.Lib.N38_1Fin
