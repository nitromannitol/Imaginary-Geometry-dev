import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1FieldCode

/-!
# The edge line from the force mark as a Borel function of the cut and the code of its field

The statement only. It is proved over group L's tree (`EdgeLineGlue`) and used by `ReaderRoot`.
-/

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint IGBlueprint.AnnularCut MeasureTheory
open IGBlueprint.Lib InteractingSLE
open scoped NNReal ENNReal Real

/-- The separated cuts are Borel; the field of a marked cut has a probability law; almost sure properties of a random cut hold almost surely under its law (no
measurability of the property is asked); and on a Borel set of good cuts, for fixed rational `c`, `ε`, one Borel
function of the cut and the code of its field gives the edge line from the force mark, for almost every field. -/
def EdgeLineBorel (p : PairParameters) : Prop :=
  MeasurableSet {J : AnnularCut | J.separated} ∧
  (∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p)) ∧
  (∀ I : AnnularCut, I.marked → ∀ F : Fld I.window → AnnularCut, AEMeasurable F (I.gaussian p) →
    ∀ P : AnnularCut → Prop, (∀ᵐ h ∂I.gaussian p, P (F h)) → ∀ᵐ J ∂(I.gaussian p).map F, P J) ∧
  ∀ X : Set AnnularCut, MeasurableSet X → (∀ J ∈ X, J.marked ∧ J.separated ∧ J.outer.matched p) →
    ∀ c ε : ℚ, 0 < ε → ∃ R : AnnularCut × IGBlueprint.Lib.N79_1Field.Code → Curve, Measurable R ∧
      ∀ J ∈ X, 2*(ε : ℝ) < min π J.modulus → |J.force - c| < ε →
        ((J.edgeSteps p c ε).word p.q (-J.force) (pathAngle p true)).ready →
        ∀ᵐ h ∂J.gaussian p, R (J, IGBlueprint.Lib.N79_1Field.code J.window h) = J.edgeLine p true c ε J.force h

end IGBlueprint.Root79Line2
