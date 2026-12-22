import IGBlueprint.S69CopiesData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def SlitJourney.assemble (J : SlitJourney) (D : HitBook) (K : ℝ)
    (w : Word) (u : ℂ) (g : HField) (p : HitProgram) :=
  let C := J.copies ⟨0,Nat.zero_lt_succ _⟩
  let A := (strictLift D K w u p g).through {C.source}
  (List.ofFn fun i => (J.copies i).out D K u p g).foldl Curve.join A

def lowProgramRange (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) :=
  ∀ᵐ g ∂w.field K,
    let W := fun p => fromCenter D K w u p g
    let X := radialPath K w u g
    X.trace = D.ranges W ∧
    (fullLift K w u g).trace =
      closure (⋃ p ∈ HitProgram.dictionary D,
        ⋃ (_ : D.reached (W p) p.tests), (strictLift D K w u p g).trace)

end IGBlueprint
