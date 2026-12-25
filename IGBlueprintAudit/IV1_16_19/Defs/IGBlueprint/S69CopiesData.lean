import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S68OrderData

/-! Copies from `IGBlueprint/S69CopiesData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def programLift (u : ℂ) (A X : Curve) :=
  X.start = pt 0 ∧ X.finish = pole ∧ pt 0 ∉ X.openTrace ∧ X.trace ⊆ closure half ∧
  ContinuousOn (coverDisk u) X.trace ∧ X.map (coverDisk u) = A

/-- Consume the tests in order on a physical prefix, including zero-time
successors. The first unavailable test remains pending. -/
def pendingTests (D : HitBook) : List (ℝ × HitName) → Curve → List (ℝ × HitName)
  | [], _ => []
  | a::l, B =>
    let E := pt '' D.tests a.2
    let t := B.firstTime E
    if B.run t ∈ E then pendingTests D l (B.part t 1) else a::l

def HitProgram.pending (p : HitProgram) (D : HitBook) (u : ℂ) (B : Curve) : HitProgram :=
  ⟨pendingTests D p.tests (B.map (coverDisk u)),p.last⟩

def lowList (D : HitBook) := HitProgram.dictionary D ∪ range HitProgram.extreme

/-- An ordinary source reading in the occupied cover. Each actual
gap uses the same normalized inward graph for all programs. -/
def lowRead (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (W : HitProgram → Curve) :=
  let Z := geometricBanks K w u g
  let X := fullLift K w u g
  let k := dual K
  (∀ s, W (.extreme s) = Z s) ∧
  (∀ p ∈ lowList D, let B := W p
    let A := B.map (coverDisk u)
    B.Simple ∧ programLift u A B ∧ A.initialAgreement (p.origin K w u g) ∧
    B.trace ⊆ Z.closed ∧
    ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y → B.precedes x y) ∧
  ∀ C ∈ Z.disks, ∃ d : RoundCell, d.coverValid K w u Z C ∧ d.tracesGap K u C X g ∧
    ∀ p ∈ HitProgram.dictionary D,
      let B := W p
      let q := p.pending D u (B.through {C.leave})
      let c := Outward.initial k d.b (centeredOut k (d.coverField K u g))
      let v := q.result D (coverDisk u ∘ d.f) k c
      v.state.done = true ∧ B.between C.leave C.enter = v.state.past.map d.f

end IGBlueprint

end

end
