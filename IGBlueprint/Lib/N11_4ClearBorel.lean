import IGBlueprint.Lib.N11_4FirstQuads

/-!
# Node 11.4: clearness of a gate picture is a Borel condition

A statement in one file: `d` is a measurable family of chords with a jointly measurable chart, `W` a
measurable family of pictures; over a measurable set of parameters on which the chord is good and
the picture continuous, the parameters at which the picture is clear for the chord form a Borel set.
It gives the set of records asked for in `TrimFirstQuads`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set
open IGBlueprint IGBlueprint.Lib

/-- Clearness of a picture is a Borel condition. -/
def ClearPicBorel : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (d : X → ChordData) (W : X → ℂ → Sph) (R : Set X),
    MeasurableSet R → Measurable d → Measurable (fun p : X × Sph => (d p.1).f p.2) →
    Measurable (fun p : X × ℂ => W p.1 p.2) → (∀ x ∈ R, (d x).good) →
    (∀ x ∈ R, ContinuousOn (W x) withRails) → MeasurableSet {x | x ∈ R ∧ ClearPic (d x) (W x)}

end IGBlueprint.Lib.N11_4
