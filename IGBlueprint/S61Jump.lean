import IGBlueprint.S61JumpData
import IGBlueprint.Lib.N61_1After
import IGBlueprint.Lib.N61_4Fin
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N61_2Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 61.1. The assertion about a conditional chart is pointwise
in its conditional law J. The null set can depend on that chart. -/
theorem n61_1 (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.legal) :
    jumpNull w (chordal q w) ∧ ∀ J, IsChordal q w J → jumpNull w J := by
  have h : jumpNull w (chordal q w) := Lib.N61_1.ae_jump_null hq hw
  refine ⟨h, fun J hJ => ?_⟩
  rwa [Lib.N61_1.isChordal_eq hq hw.1 hJ]

/-- 61.2. Work in the prime-end disk at each fixed cut. The
measure class is unchanged by the choice of the surviving pole.
The test is made inside the disintegration over the history. -/
theorem n61_2 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    let P := w.field K
    let D := fun g => fusedAt K w g u
    (∀ᵐ g ∂P, (D g).past.finish ∈ half ∧ ∃ q : ℚ, (D g).lastChart (q : ℝ).toNNReal) ∧
    ∀ q : ℚ, let t := (q : ℝ).toNNReal
             Conditional P (fun g => (D g).r.past t) id (fun _ J =>
               ∀ N, circleNull N → ∀ᵐ g ∂J,
                 (D g).lastChart t → ((D g).closingSegment t).finish ∉ N) := by
  exact (Lib.N61_2Fin.n61_2_of n35_3) K w u hK hw hu

/-- 61.4. Either ordinary bank and either access. -/
theorem n61_4 (K : ℝ) (w : Word) (L : Set Candidate) (hK : narrow K)
    (hw : w.branching K) (hc : L.Countable) (hl : ∀ c ∈ L, c.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ c ∈ L, c.available K w g →
      nullPinches (c.originalArm K w g) := by
  exact Lib.N61_4Fin.n61_4 K w L hK hw hc hl

end IGBlueprint
