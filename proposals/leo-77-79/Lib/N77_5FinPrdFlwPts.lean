import IGBlueprint.Lib.N77_5FinPrdPts
import IGBlueprint.Lib.N77_1FinMixAsm

/-!
# 77.5, the law given the first path: the geometric parts

No probability here. `X` is a first path which keeps the stubs `A`, `D` and whose middle runs in a disk (`Held`). `Y` is a second path
in ordered lifts which does not come back to the two ends of the big lens inside the lens (`Nice`). The lenses of `X` other than the big
one have their boundary on one of the stubs (`Pocket`), so they are the same for all `X` with these stubs.
The probability is in `N77_5FinPrdFlwFac` and `N77_5FinPrdFlwAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

/-- The lens `l` lies over the chosen lift of `X`. -/
def Inc (X : Curve) (l : Lens) : Prop := l.incident (heldLift X) ((heldLift X).translate 1)

/-- The path of the lift of `Y`. -/
def line (X Y : Curve) : Curve := (relativeLift (heldLift X) Y).packedLine

/-- `X` keeps the stubs, with some second path, and its middle runs in a disk away from them. -/
def Held (A D X : Curve) : Prop := FreeMid A D X ∧ ∃ (j : ℤ) (Y : Curve), keepsStubs A D j (X, Y)

/-- The two lifts are ordered, and inside the lens `l` the path does not visit a place which shows one of the two ends of `l`. -/
def Nice (X Y : Curve) (l : Lens) : Prop :=
  orderedLifts (heldLift X) (relativeLift (heldLift X) Y) (X, Y) ∧
    ∀ z ∈ (l.traversal (line X Y)).trace, lensMap l z = lensMap l (pt 0) ∨ lensMap l z = lensMap l pole → z = pt 0 ∨ z = pole

/-- The boundary of the lens is on one of the stubs. -/
def Pocket (A D : Curve) (l : Lens) : Prop :=
  frontier (pt '' l.physical) ⊆ A.trace ∨ frontier (pt '' l.physical) ⊆ D.trace

/-- **1. Ends.** The big lens has the same two ends for all first paths: the last contact of the inner stub with itself and the first
contact of the outer one. -/
def EndStep : Prop :=
  ∀ (A D X X' : Curve) (l l' : Lens), Disjoint (innerFill A) (outerFill D) → Held A D X → Held A D X' → BigLens A X l → BigLens A X' l' →
    lensMap l (pt 0) = lensMap l' (pt 0) ∧ lensMap l pole = lensMap l' pole

/-- **2. Rest.** The big lens is not a pocket. Every other lens is one. -/
def RestStep : Prop :=
  ∀ (A D X : Curve) (l : Lens), Disjoint (innerFill A) (outerFill D) → Held A D X → BigLens A X l →
    ¬ Pocket A D l ∧ ∀ l', Inc X l' → l'.dom ≠ l.dom → Pocket A D l'

/-- **3. Move.** The pockets are the same for all first paths. -/
def MoveStep : Prop :=
  ∀ (A D X X' : Curve) (l : Lens), Disjoint (innerFill A) (outerFill D) → Held A D X → Held A D X' → Inc X l → Pocket A D l →
    ∃ l', (Inc X' l' ∧ l'.scaled) ∧ l'.physical = l.physical

/-- **4. Cut.** The exterior part of the second path is its piece in the big lens. -/
def CutStep : Prop :=
  ∀ (A D X Y : Curve) (l : Lens), Disjoint (innerFill A) (outerFill D) → Held A D X → BigLens A X l → Nice X Y l →
    Y.outerPart (lensMap l (pt 0)) (lensMap l pole) = (l.traversal (line X Y)).map (lensMap l)

/-- **5. Glue.** The two pockets of the second path are determined by its pieces in the pocket lenses, in the same way for all first
paths. -/
def GlueStep : Prop :=
  ∀ (A D X X' Y Y' : Curve) (l l' : Lens), Disjoint (innerFill A) (outerFill D) → Held A D X → Held A D X' → BigLens A X l →
    BigLens A X' l' → Nice X Y l → Nice X' Y' l' →
      (∀ j, (∃ k, N77_1Fin.Has X j k ∧ Pocket A D k) → N77_1Fin.trav j (X, Y) = N77_1Fin.trav j (X', Y')) →
        Y.pocketPart (lensMap l (pt 0)) (lensMap l pole) = Y'.pocketPart (lensMap l' (pt 0)) (lensMap l' pole)

end IGBlueprint.Lib.N77_5FinPrd.Flw
