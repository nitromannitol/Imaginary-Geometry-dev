import IGBlueprint.Lib.N79_1RulMovPts

/-!
# Step 1b of 79.1, `EnterStep`: the two cases

The line `onward D L` and the chord of the field in the disk `D` begin together at the entrance of `D`.
* `EnterFirst`: the entrance is the start of the moving line. This is the first disk; the inner edge is a boundary interval on both sides of the
  entrance or on one side.
* `EnterPinch`: the entrance is not the start of the moving line. Then it is a common point (a pinch) of the held line and its translate.

`enterStep_of`: both cases give `EnterStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N79_1Pos (Common Further)

/-- `InDisks` for the disks whose entrance has the property `E`, which may use the direction `second`. -/
def InDisksAt (E : AnnularCut → Bool → Chamber → Prop) (Q : AnnularCut → Chamber → Curve → Curve → Prop) : Prop :=
  InAll fun p I second => ∀ K, Version p I second K →
    ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D, D ∈ complete I A second ∨ IsLast I A second D → E I second D → ∀ (a : ℂ → ℝ) (w : Word),
        Lift H (localCoord D.chart) a → rightWord p I A second D w → HasLawOn (K A) (readDisk p I second D a) (w.field p.q) →
          ∀ᵐ h ∂K A, ∀ L, I.lineBefore p h second L → D.enter ∈ L.trace → L.finish ≠ D.enter →
            Q I D (onward D L) (chordIn p I second D a w h)

/-- **Case a.** The disk begins at the start of the moving line. The line and the chord begin together. -/
def EnterFirst : Prop := InDisksAt (fun I second D => D.enter = I.start second) fun _ _ L G => Further L G 0 0

/-- **Case b.** The disk begins at a pinch. The line and the chord begin together. -/
def EnterPinch : Prop := InDisksAt (fun I second D => D.enter ≠ I.start second) fun _ _ L G => Further L G 0 0

/-- The frame splits into two cases of the entrance. -/
theorem inDisks_of_cases {E : AnnularCut → Bool → Chamber → Prop} {Q : AnnularCut → Chamber → Curve → Curve → Prop}
    (h1 : InDisksAt E Q) (h2 : InDisksAt (fun I second D => ¬ E I second D) Q) : InDisks Q := by
  intro p hp hl I hI hs hm second K hK
  filter_upwards [h1 p hp hl I hI hs hm second K hK, h2 p hp hl I hI hs hm second K hK] with A a1 a2 D hD a w g1 g2 g3
  by_cases h : E I second D
  · exact a1 D hD h a w g1 g2 g3
  · exact a2 D hD h a w g1 g2 g3

theorem enterStep_of (hFirst : EnterFirst) (hPinch : EnterPinch) : EnterStep := inDisks_of_cases hFirst hPinch

end IGBlueprint.Lib.N79_1RulMov
