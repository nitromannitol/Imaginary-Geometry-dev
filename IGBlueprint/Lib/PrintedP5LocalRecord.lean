import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N25_1Positive

/-!
# IG IV, Theorem 1.7: a local record and its mean

A record `R` of the field, the window `A` which is left when the recorded set is taken away, and the mean `M` of the
field there. `LocalRecord` collects what one needs to put two such records together: the window is read from the record,
the record is local, and the field splits both given the record with the germ of the field at the set, and given the
record with the mean up to the gauge. `N25_1.germMean_of_local` gives the last two from the first two.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- The record `R` with the window `A` is local, and `M` is the mean of the field in `A`. -/
structure LocalRecord (b : Background) {X : Type} [MeasurableSpace X] (R : Fld b.U → X) (A : Fld b.U → Window)
    (M : Fld b.U → Fld b.U) : Prop where
  /-- The window is read from the record. -/
  reads : Recovers b.law R A
  /-- Whether the set lies in `W`, and the record then, depend on the field in `W` only. -/
  isLocal : ∀ h0 : Fld b.U → Fld b.U, Measurable h0 → id =ᵐ[b.law] h0 → ∀ W ≤ b.U, (points W).Nonempty →
    N25_1.LocalOn b b.law h0 R A W
  /-- The field splits given the record and the germ of the field at the set. -/
  germ : SplitMean b b.law (⨅ m : ℕ, readSigma b.law fun h => (R h, (⟨N25_1.gridWin b.U (b.wall (A h)) m,
    b.gauge.localize (N25_1.gridWin b.U (b.wall (A h)) m) h⟩ : Patch))) id A M
  /-- The field splits given the record and the mean up to the gauge. -/
  mean : SplitMean b b.law (readSigma b.law fun h => (R h, b.gauge.pin (M h))) id A M

end IGBlueprint.PrintedP5
