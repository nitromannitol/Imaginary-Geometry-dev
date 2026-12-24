import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N72_8FinGo

/-!
# Node 72.8: `GoReal` for the weaker clause

`GoReal'` is the text of `GoReal` with `Held'` in place of `Held`: at a real point only `SeenP` is asked. The carrier `C` of the clause `Rid` over the half-plane is arbitrary,
and neither the tests nor the full set depend on it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

/-- **Two curves which ride over the half-plane and are `SeenP` on the real line go on together** at the common starts which end on the real line, not at the source. -/
def GoReal' : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ∃ S : WalkTests, Full (dual p.K) S ∧ ∃ A : Set DiskPair, (∀ᵐ x ∂markedLaw p, x ∈ A) ∧
  ∀ C : Set Sample, ∀ x ∈ A, ∀ y ∈ A, ∀ (s : Side) (X Y : Curve), Held' C p S x s X → Held' C p S y s Y →
    ∀ U : Window, restrictField (U ⊓ dWin) (p.signed x) = restrictField (U ⊓ dWin) (p.signed y) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v → X.run t ∈ realPt '' {y | y ≠ 0} → coneProjection (X.run t) ∈ onSphere U → Ahead X Y t v

end IGBlueprint.Lib.N72_8Fin
