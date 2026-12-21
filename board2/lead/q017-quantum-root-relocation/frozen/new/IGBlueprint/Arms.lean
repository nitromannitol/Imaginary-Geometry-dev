import IGBlueprint.CounterBands
import IGBlueprint.Bridges

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Two kinds of frontier pairs. In a half-plane both coordinates
point out. In a strip the first arm A goes to its landing and the
second B returns to the seed. -/

abbrev Arms := Curve × Curve

def PlaneArms (k r : ℝ) (μ : Measure Arms) :=
  IsProbabilityMeasure μ ∧ HasLawOn μ Prod.snd (adjLaw k (-2-r) r) ∧
  Given μ Prod.snd Prod.fst (fun c =>
    let f := (incident c (-1)).chart ∘ exchange
    (inChart f (adjLaw k (k-4) r)).map Curve.rev)

def exchangeArms (z : Arms) : Arms := (z.2.map mirror,z.1.map mirror)

def overOne (A : Curve) :=
  let J := incident A 1
  J.ofChord A ∧ J.side = .right ∧ J.entry ∈ realPt '' Ioo 0 1 ∧ J.exit ∈ realPt '' Ioi 1

def freeArc (z : Arms) :=
  let J := incident z.2 1
  ∃ C : Chamber, C.gap z.1 z.2 ∧
    (J.arc z.2).trace ⊆ (z.2.between C.leave C.enter).openTrace ∧
    Disjoint (J.arc z.2).trace z.1.trace

/-- For each lower point z use ξ = exp(π(ζ-z)) - 1.
The finite lower side is (-1,∞), the upper side (-∞,-1).
Strip translation changes only the choice of chart. -/
def stripFrom (z : ℝ) (ζ : ℂ) := Complex.exp (π * (ζ-z)) - 1

def UnitHeight : Window := win {z : ℂ | z.im ∈ Ioo 0 1}

def outgoing (k : ℝ) : Word :=
  ⟨[(0,avoid k),(-1,-k/2)],[(0,-k/2)]⟩

def stripFlow (k z : ℝ) (h : Fld UnitHeight) :=
  let f := fun x : ℂ => (z : ℂ) + Complex.log (1+x)/π
  let g := fun x : ℂ => chi k * (π/2 + (1+x).arg)
  graphPath k (outgoing k) (pullAdd hWin f g h)

def stripGff (k : ℝ) :=
  gffLaw UnitHeight (fun z => -lp k + z.im*(2*lp k - π*chi k))

def landed (c : Curve) :=
  c.Simple ∧ c.start = pt 0 ∧ c.finish ∈ realPt '' Iio (-1) ∧
  c.run '' Ico 0 1 ⊆ half ∪ (realPt '' Ici 0) ∧
  (incident c (-1)).ofChord c ∧ (incident c (-1)).last = 1

def incomingChart (c : Curve) := (incident c (-1)).chart ∘ exchange

def oldEnd (c : Curve) := preMark (incomingChart c) .right (realPt (-1))

def incoming (k : ℝ) (c : Curve) : Word :=
  ⟨[(0,k-4)],[(0,0),(oldEnd c,-k/2)]⟩

def stripArms (k : ℝ) :=
  joint (chordal k (outgoing k)) fun c => chordIn (incomingChart c) k (incoming k c)

def stripMirror : SphereMap := translate (-1) ∘ antiExchange ∘ translate 1

def reflectArms (z : Arms) : Arms := (z.2.rev.map stripMirror,z.1.rev.map stripMirror)

def escaping (c : Curve) : Curve :=
  c.join (Curve.ofFun fun t => if t < 1 then realPt ((value c.finish).re - t/(1-t)) else pole)

def futureLeft (z : Arms) :=
  (linePiece (oldEnd z.1) 0).join (z.2.map (InverseOn (incomingChart z.1) (closure half)))

def toFuture (z : Arms) := translate (-(oldEnd z.1 : ℂ)) ∘ InverseOn (incomingChart z.1) (closure half)

def pastGaps (z : Arms) := {C : Chamber | C.gap (escaping z.1) (alongRay .right)}

def futureGaps (z : Arms) :=
  {C : Chamber | C.gap ((futureLeft z).map (translate (-(oldEnd z.1 : ℂ)))) (alongRay .right)}

def unroll (z : Arms) : SphereMap := incomingChart z.1 ∘ translate (oldEnd z.1)

def Chamber.image (C : Chamber) (f : SphereMap) : Chamber :=
  ⟨f '' C.U,f C.enter,f C.leave⟩

def Chamber.flip (C : Chamber) : Chamber := ⟨C.U,C.leave,C.enter⟩

def actualFuture (z : Arms) := (fun C : Chamber => C.image (unroll z)) '' futureGaps z

def reflectionPockets (z : Arms) :=
  let F := fun C : Chamber => C.flip.image stripMirror
  F '' pastGaps z = actualFuture (reflectArms z) ∧
    F '' actualFuture z = pastGaps (reflectArms z)

end IGBlueprint
