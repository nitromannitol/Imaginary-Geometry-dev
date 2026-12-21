import IGBlueprint.Switches

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §42. Ordinary boundary continuations in the field with the
angle shift removed. Hold a letter through successive thresholds
and advances unless its test fires. A completed instruction can
equally well be the final stop of the program. -/

structure WordEvent where
  θ : ℝ
  active : Option Stage
  direction : Option Side
  duration : ℝ≥0∞
  naturalEnd : Bool
  used : Bool

instance : MeasurableSpace WordEvent :=
  observed fun e : WordEvent => (e.θ,e.active,e.direction,e.duration,e.naturalEnd,e.used)

abbrev WordLog := List WordEvent

structure BoundaryTurn where
  θ : ℝ
  atTie : Side
  test : WordLog → Stage → ℝ≥0∞
  walk : WordLog → Side → ℝ≥0∞

namespace BoundaryTurn

def valid (i : BoundaryTurn) :=
  Measurable (Function.uncurry i.test) ∧ Measurable (Function.uncurry i.walk) ∧
    ∀ r a b (t : ℝ≥0), Stage.readAt a t = b.readAt t →
      (i.test r a ≤ (t : ℝ≥0∞) ↔ i.test r b ≤ (t : ℝ≥0∞))

def through (i : BoundaryTurn) :=
  (∀ r a, i.test r a = ⊤) ∧ (∀ r s, i.walk r s = ⊤)

end BoundaryTurn

abbrev BoundaryPlan := List BoundaryTurn

def BoundaryPlan.valid (u : BoundaryPlan) :=
  u ≠ [] ∧ (∀ i ∈ u, BoundaryTurn.valid i) ∧ ∀ i ∈ u, ∀ j ∈ u, |i.θ-j.θ| ≤ π

def BoundaryPlan.complete (u : BoundaryPlan) :=
  ∃ i, u.getLast? = some i ∧ i.through

def Steps.reading (b : Steps) (k θ : ℝ) (s : Side) (x : ℝ) :=
  -1+s.sign*(b.value x+θ*chi k)/lam k

def Steps.permits (b : Steps) (k : ℝ) (u : BoundaryPlan) :=
  ∀ i ∈ u, ∀ s : Side, ∀ x ∈ s.ray, x ∉ b.changes →
    avoid k - 2 < b.reading k i.θ s x

structure Outward where
  state : SwitchState
  log : WordLog
  index : ℕ

namespace Outward

def initial (k : ℝ) (b : Steps) (h : HField) : Outward :=
  ⟨SwitchState.start k b 0 h,[],0⟩

def info (c : Outward) :=
  (c.log,c.index,c.state.last,c.state.toCursor.record)

def push (c : Outward) (d : SwitchState) (i : BoundaryTurn) (a : Option Stage)
    (side : Option Side) (τ L : ℝ≥0∞) : Outward :=
  let t := min τ L
  let r := c.log ++ [⟨i.θ,a,side,t,decide (L ≤ τ),decide (τ ≤ L)⟩]
  ⟨{d with done := decide (t = ⊤)},r,if τ ≤ L then c.index+1 else c.index⟩

def flow (c : Outward) (k : ℝ) (i : BoundaryTurn) : Outward :=
  let x := c.state
  let a := x.strand k i.θ
  let τ := i.test c.log a
  let t := min τ a.life
  let b := if t = ⊤ then a else RootData.stopped a t.toNNReal
  let d := x.advance k (i.θ,fun _ _ => τ) a
  c.push d i (some b) none τ a.life

def forward (w : Word) (tie : Side) :=
  if w.cum tie 0 ≤ -2 then tie else tie.opp

def lengthToVertex (w : Word) (s : Side) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal ∘ abs '' (w.sites s ∩ s.ray))

/-- During an advance the real coordinates are translated. The
traversed interval is now on the rear side with reading -2-v. -/
def goAlong (c : Outward) (k : ℝ) (i : BoundaryTurn) : Outward :=
  let x := c.state
  let w := x.turn k i.θ
  let s := forward w i.atTie
  let L := lengthToVertex w s
  let τ := i.walk c.log s
  let t := min τ L
  let y := s.sign * t.toReal
  let d : Cursor := if t = ⊤ then x.complete (alongRay s) else
    ⟨x.chart ∘ translate y, w.atNewRoot k y,
       pullAdd hWin (fun z => z+y) (fun _ => 0) x.h,
       x.past.join ((linePiece 0 y).map x.chart),false⟩
  c.push ⟨d,i.θ,x.record⟩ i none (some s) τ L

def ended (c : Outward) (u : BoundaryPlan) :=
  c.state.done = true ∨ u.length ≤ c.index

def step (k : ℝ) (u : BoundaryPlan) (c : Outward) :=
  if c.ended u then c else
    match u[c.index]? with
    | none => c
    | some i => if c.state.runs k i.θ then c.flow k i else c.goAlong k i

def atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (n : ℕ) :=
  (step k u)^[n] (initial k b h)

def count (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) :=
  sInf {n | (atStage k b u h n).ended u}

def result (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) :=
  atStage k b u h (count k b u h)

def insideTip (c : Outward) :=
  c.state.past.finish ∈ half ∧ ∃ e, c.log.getLast? = some e ∧ 0 < e.duration ∧
    e.active.isSome ∧ e.naturalEnd = false

end Outward

end IGBlueprint
