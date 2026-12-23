import IGBlueprint.Lib.N48_2FinPly

/-!
# Node 48.2: the statement of the projection test in the slices

`PrjStep`: at the mark `m`, for almost every value of the rays, the disk and the field off the disk, the projection test holds under the
law of the signed field, given the piece and the field which it has swept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ)
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- **The projection test in the slices.** -/
def PrjStep : Prop := ∀ (K : ℝ) (G : HGraph) (F : WPField (sd (dual K)).r → PlaneRay) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray),
  Env K G F q L R → (∀ a, q a ∈ dyadicSeeds ⊤) → ∀ b i m, ∀ᵐ h ∂PE K b q L R i m,
    let A := Ap K G (lm K b q i m (bas (dual K) (q b) q L R i h))
    ProjectionTest (JJ K) (readSigma (JJ K) fun g => (A g, (A g).swept g)) id ((criticalPair K).mean K) fun g => (A g).halfCut.exterior 1

end IGBlueprint.Lib.N48_2Fin
