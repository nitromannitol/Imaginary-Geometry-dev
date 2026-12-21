import IGBlueprint.HydroCuts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def lowerLabels (K : ℝ) (z : SeedList) :=
  let P := (criticalPair K).field K
  inHalf z ∧ (∀ᵐ g ∂P, (pairedFill K g).denseVisits z) ∧
    ∀ i, markedLower K z (z i)

/-- 48.2. A single dense list works for every cut. On the
event being tested there is still a closing access. -/
theorem n48_2 (K : ℝ) (hK : narrow K) : ∃ z, lowerLabels K z := by
  sorry

def Curve.offCell (A : Curve) (w : ℂ) :=
  connectedComponentIn (half \ A.trace) (pt w)

def Curve.detachedAt (A : Curve) (w : ℂ) :=
  pt w ∈ half \ A.trace ∧ pole ∉ closure (A.offCell w)

/-- Resolve an entire non-target component. The inverse chart
can have distinct boundary accesses at a single physical point.
Its chart field has the unweighted signed law even with the
exterior retained. -/
def upperAtCut (K : ℝ) (q w : ℂ) :=
  let G := pairedFill K
  let A := fun g => (G g).byLabel q
  let P := markedAt G ((criticalPair K).field K) q
  let Q := P.restrict {g | (A g).detachedAt w}
  let U := fun g => (A g).offCell w
  let E := fun g => win (H \ closure (pt ⁻¹' U g))
  let B := fun g => (A g,(⟨E g,restrictField (E g) g⟩ : Patch))
  ∃ (f : Curve → SphereMap) (α : Curve → ℂ → ℝ),
    let X := fun g => coordField hWin (localCoord (f (A g))) (α (A g)) (chi K) g
    Recovers Q A (fun g => (f (A g),α (A g))) ∧
    Given Q B X (fun _ => Word.bare.field K) ∧
    ∀ᵐ g ∂Q, let T := f (A g)
              let c := (G g).inBlock (U g)
              ChordChart T (U g) c.start c.finish ∧
              Lift H (localCoord T) (α (A g)) ∧
              (∃ t ∈ H, ‖t‖ = 1 ∧ T (pt t) = pt w) ∧
              (G g).singleBlock (U g) ∧
              c = (plainFill K (X g)).map T

def lowerClosing (K : ℝ) :=
  let v := criticalPair K
  let J := v.field K
  let G := pairedFill K
  (∀ᵐ g ∂J,
      let a := G g
      a.projectsTo half pole (graphPath K v g) ∧
      a.times pole = {1} ∧ a.blocks half ∧ a.fillsBefore half pole) ∧
    FieldGraph K v (graphPath K v) ∧
    ∃ z, lowerLabels K z ∧ ∀ i w, w ∈ H → upperAtCut K (z i) w

/-- 48.3. Off-target completions are required at all times.
Identification with an entire upper cell is at the marked cuts. -/
theorem n48_3 (K : ℝ) (hK : narrow K) : lowerClosing K := by
  sorry

end IGBlueprint
