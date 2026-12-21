import IGBlueprint.S69Copies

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

/-- 70.1. Preserve both the projected stopped word
and the full directed lift across the junctions. -/
theorem n70_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g ∧
        (∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme,
          J.junctions D K w u p g) ∧
        J.seedSeam D K w u g ∧
        (∀ s, J.assemble D K w u g (HitProgram.extreme s) = geometricBanks K w u g s) ∧
        (∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme,
          let A := J.assemble D K w u g p
          A.Simple ∧ programLift u (fromCenter D K w u p g) A) := by
  sorry

/-- 70.2. The strict rational letters and their own tests
are those of the supplied dictionary. -/
theorem n70_2 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    lowProgramRange D K w u := by
  sorry

end IGBlueprint
