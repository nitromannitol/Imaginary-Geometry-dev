import IGBlueprint.S69CopiesData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def SlitJourney.assemble (J : SlitJourney) (D : HitBook) (K : ℝ)
    (u : ℂ) (g : HField) (W : HitProgram → Curve) (p : HitProgram) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  let A := (W p).through {C.source}
  (List.ofFn (J.piece D K u g W p)).foldl Curve.join A

def lowProgramRange (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) :=
  ∀ᵐ g ∂w.field K,
    ∃ B, lowRead D K w u g B ∧
    let W := fun p => (B p).map (coverDisk u)
    let X := radialPath K w u g
    X.trace = D.ranges W ∧
    (fullLift K w u g).trace =
      closure (⋃ p ∈ HitProgram.dictionary D,
        ⋃ (_ : D.reached (W p) p.tests), (B p).trace)

end IGBlueprint
