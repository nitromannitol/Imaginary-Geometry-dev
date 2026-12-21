import IGBlueprint.Profiles
import IGBlueprint.Restart
import IGBlueprint.Boundary

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §7. One pass along a wall. The orientation of the pass is represented
as upward. The entire original side disk has already been uniformized.
All active pieces use the *actual* current field, including after relaunch.
The continuous connectors merely move the origin of the half-plane. -/

def Sampler (S : ℝ × Word × HField → Stage) : Prop :=
  Measurable S ∧ ∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
    ∀ᵐ p ∂coupled k w, S (k,w,p.2) = p.1

def sampleStage := Classical.epsilon Sampler

def alongRay (s : Side) : Curve :=
  Curve.ofFun fun t => if t < 1 then realPt (s.sign * t/(1-t)) else pole

def linePiece (x y : ℝ) : Curve := Curve.ofFun fun t => realPt (x + t*(y-x))

def Word.breaks (w : Word) : Finset ℝ :=
  insert 0 ((w.left ++ w.right).map Prod.fst).toFinset

def Word.atNewRoot (w : Word) (k x : ℝ) :=
  Steps.word ⟨w.heights k,w.breaks⟩ k x 0

def passWord (k : ℝ) (s : Side) (u : Wall) : Word :=
  let l := (u.change fun x => -2 + x).marks s
  let j := [(0,avoid k)]
  s.select ⟨l,j⟩ ⟨j,l⟩

/-- Active chart, current word, field and trace already traversed. -/
structure Cursor where
  chart : SphereMap
  w : Word
  h : HField
  past : Curve
  done : Bool

namespace Cursor

def beginPass (k : ℝ) (s : Side) (u : Wall) (h : HField) : Cursor :=
  ⟨id,passWord k s u,h,.const (pt 0),false⟩

def complete (c : Cursor) (d : Curve) : Cursor :=
  {c with past := c.past.join (d.map c.chart), done := true}

/-- Cross one inactive interval, repeating as necessary. Recomputing from
the same heights gives the cumulative -2-r on the traversed connector. -/
def connect (c : Cursor) (k : ℝ) (s : Side) : Cursor :=
  let E := c.w.sites s ∩ s.ray
  if E = ∅ then c.complete (alongRay s)
  else
    let x := s.sign * sInf (abs '' E)
    ⟨c.chart ∘ translate x, c.w.atNewRoot k x,
      pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => 0) c.h,
      c.past.join ((linePiece 0 x).map c.chart), false⟩

def activeStep (c : Cursor) (k : ℝ) : Cursor :=
  let a := sampleStage (k,c.w,c.h)
  if a.life = ⊤ then c.complete a.path
  else
    let t := a.life.toNNReal
    ⟨c.chart ∘ a.zipChart t, a.reword c.w t, a.active k c.h t,
      c.past.join (a.path.map c.chart), false⟩

def step (c : Cursor) (k : ℝ) (s : Side) : Cursor :=
  if c.done then c else if c.w.ready then c.activeStep k else c.connect k s

def record (c : Cursor) :=
  (c.past,c.w,c.done,fun z => if z ∈ closure half then c.chart z else pole)

end Cursor

structure Pass where
  k : ℝ
  side : Side
  data : Wall
  field : HField

namespace Pass

def cursor (p : Pass) (n : ℕ) :=
  (fun c : Cursor => c.step p.k p.side)^[n] (Cursor.beginPass p.k p.side p.data p.field)

def terminates (p : Pass) : Prop := ∃ n, (p.cursor n).done = true

def length (p : Pass) := sInf {n | (p.cursor n).done = true}

def arc (p : Pass) := (p.cursor p.length).past

def retained (p : Pass) := incident p.arc p.side.opp.sign

def original (p : Pass) (r : ℝ) : Prop :=
  ∀ᶠ a in 𝓝 r, p.retained.chart (realPt (p.side.sign*a)) ∈ p.side.physicalRay

def exposed (p : Pass) (r : ℝ) : ℝ :=
  if p.original r then p.data.val |p.retained.atReal (p.side.sign*r)| else 0

def describes (p : Pass) (u : Wall) : Prop :=
  u.valid ∧ (∀ i, u.diff i ≠ 0) ∧
  (∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), u.val r = p.exposed r)

def remaining (p : Pass) : Wall := Classical.epsilon p.describes

def noise (p : Pass) := p.retained.inPocket p.k p.field

def good (p : Pass) : Prop :=
  p.terminates ∧ halfChord p.arc ∧ p.arc.Simple ∧ Disjoint p.arc.trace p.side.opp.physicalRay ∧
  p.retained.ofChord p.arc ∧ p.retained.base = p.side.opp.physicalRay ∧
  p.describes p.remaining ∧ ∀ x, 0 ≤ x → p.remaining.val x ≤ 0

/-- Pull back under J with the turn π − 2 arg, then change the angular
addition by ±2λ'. For the left upward pass this adds 2χ arg z − 2λ. -/
def turnedField (p : Pass) : HField :=
  pullAdd hWin (fun z => -z⁻¹)
    (fun z => chi p.k * (2 * z.arg - π) + p.side.sign * 2 * lp p.k) p.noise

def down (p : Pass) : Pass := ⟨p.k,p.side.opp,p.remaining.flip,p.turnedField⟩

def downArc (p : Pass) := p.down.arc.map (p.retained.chart ∘ exchange)

def history (p : Pass) (n : ℕ) := fun i : ℕ => (p.cursor (min i n)).record

def endHistory (p : Pass) := fun i => (p.cursor i).record

/-- Fresh Dirichlet field at each new launch or connector, given the
entire pass so far and any earlier observations carried into the pass. -/
def fresh {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (k : ℝ)
    (prior : Ω → X) (F : Ω → Pass) : Prop :=
  (∀ n, Given (P.restrict {ω | ((F ω).cursor n).done = false})
    (fun ω => (prior ω, (F ω).history n, ((F ω).cursor n).w))
    (fun ω => ((F ω).cursor n).h) (fun z => z.2.2.field k)) ∧
  Given P (fun ω => (prior ω,(F ω).endHistory,(F ω).side,(F ω).remaining))
    (fun ω => (F ω).noise) (fun z => (passWord k z.2.2.1 z.2.2.2).field k)

end Pass

end IGBlueprint
