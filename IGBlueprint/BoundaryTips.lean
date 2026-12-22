import IGBlueprint.S42Continuation
import IGBlueprint.S35TargetsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Signed inward coordinate versus the centered outward field.
Both changes use M(z) = -1/z, with the continued branches in
InteractingSLE.IsCenteredCounterflowDriver. -/

def signedIn (k : ℝ) (h : HField) :=
  pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (π-2*z.arg)) (-h)

def centeredOut (k : ℝ) (g : HField) :=
  pullAdd hWin (fun z => -z⁻¹) (fun z => chi k * (2*z.arg-π)) (-g)

def Word.wallData (w : Word) (K : ℝ) : Steps := ⟨w.heights K,w.breaks⟩

def Steps.exchangeBanks (b : Steps) (c : ℝ) : Steps :=
  ⟨fun x => -b.value (-x⁻¹) + (if x < 0 then -c else c),
    insert 0 (b.changes.image fun x => -x⁻¹)⟩

def Word.outerSteps (w : Word) (K : ℝ) :=
  (w.wallData K).exchangeBanks (-π*chi (dual K))

def Steps.innerWord (b : Steps) (K : ℝ) :=
  (b.exchangeBanks (π*chi (dual K))).word K 0 0

def centeredChord (K : ℝ) (b : Steps) (h : HField) :=
  (graphPath K (b.innerWord K) (signedIn (dual K) h)).map exchange

def Steps.moved (b : Steps) (x : ℝ) : Steps :=
  ⟨fun t => b.value (t+x), b.changes.image (fun t => t-x)⟩

def ordinaryAngles := Ioo (-(π/2)) (π/2)

def BoundaryPlan.strict (u : BoundaryPlan) :=
  u.valid ∧ ∀ i ∈ u, i.θ ∈ ordinaryAngles

def Steps.connectorTo (b : Steps) (k x : ℝ) :=
  x = 0 ∨ ∃ s : Side, x ∈ s.ray ∧ ∀ t ∈ Ioo (0 : ℝ) |x|,
    s.sign*t ∉ b.changes → b.reading k (-s.sign*π/2) s (s.sign*t) ≤ -2

namespace Outward

def stepMean (c : Outward) (k : ℝ) :=
  (c.state.w.wallData k).withHeight (-c.state.last*chi k)

def tipWord (c : Outward) (K : ℝ) := (c.stepMean (dual K)).innerWord K
def tipField (c : Outward) (K : ℝ) := signedIn (dual K) c.state.h
def tipChord (c : Outward) (K : ℝ) :=
  jointGraph ((K,c.tipWord K),c.tipField K)

def firstAt (c : Outward) (K : ℝ) (f : SphereMap) (q : Curve) :=
  let a := c.state.past.map f
  let t := q.firstTime {a.finish}
  (c.tipWord K).legal ∧ (c.tipChord K).finish = pole ∧ a.finish ∈ q.trace ∧
  q.part 0 t = (c.tipChord K).map (f ∘ c.state.chart ∘ exchange) ∧
  ∀ s ∈ Ico 0 t, Disjoint (q.part 0 s).trace a.trace

end Outward

/-- In the original signed chart a = 0. The old target is infinity.
A finite e uses the balanced retargeted word in its very own chart. -/
def tipComparison (K : ℝ) (w : Word) (e : Sph) (x : ℝ) (u : BoundaryPlan)
    (f : SphereMap) :=
  let k := dual K
  let y := (value e).re
  let a := if e = pole then w else w.retarget K y
  let T := if e = pole then id else targetMap y
  let B := a.outerSteps K
  let b := B.moved x
  let F := f ∘ T ∘ exchange ∘ translate x
  let H := fun h => centeredOut k (if e = pole then h else targetField K y h)
  let R := fun h => Outward.result k b u (moveField hWin x 0 (H h))
  let q := fun h => (targetBranch K w e h).map f
  let P := (w.field K).restrict {h | (R h).insideTip}
  B.connectorTo k x →
    b.permits k u ∧ (∀ᵐ h ∂P, (R h).firstAt K F (q h)) ∧
      Given P (fun h => ((R h).info,(R h).tipWord K))
        (fun h => ((R h).tipChord K,(R h).tipField K))
        (fun z => paired K z.2)

end IGBlueprint
