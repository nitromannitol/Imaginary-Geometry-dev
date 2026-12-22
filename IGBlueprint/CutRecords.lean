import IGBlueprint.BoxData
import IGBlueprint.S10EndData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §§11.4–12. Records are in actual physical coordinates, including
the unobserved ends. Dilation is used only to evaluate a label. -/

def End.wallValue (e : End) (u : Wall) := if e = .bottom then u.bottom else u.top

abbrev Ends := End → Curve
abbrev PairOfCuts := End → Region

def Curve.cutTo (c : Curve) (e : End) (Z : Region) :=
  let a := e.outward c
  (a.rev.after (a.rev.through Z)).rev

def Curve.ends (c : Curve) (g : PairOfCuts) : Ends := fun e => c.cutTo e (g e)

def Curve.betweenCuts (c : Curve) (g : PairOfCuts) :=
  c.between (c.ends g .bottom).finish (c.ends g .top).finish

/-- Both ends are stored pointing into the record. -/
def restoreCurve (c : Curve) (a : Ends) :=
  ((a .bottom).join c).join (a .top).rev

def End.activePart (e : End) (u : Wall) (first : Bool) :=
  if first then 0 < e.wallValue u else e.wallValue u ≠ 0

def walkArc (w : Walks) (s : Side) (first : Bool) :=
  let x := WalkSide s w
  if first then x.1 else shield x

def allWalks (f : Side → Bool → Curve) : Walks :=
  ((f .left true,(f .left false).rev),(f .right true,(f .right false).rev))

abbrev WalkCuts := Side → Bool → PairOfCuts
abbrev WalkEnds := Side → Bool → Ends

def Walks.record (w : Walks) (g : WalkCuts) :=
  allWalks fun s i => (walkArc w s i).betweenCuts (g s i)

def Walks.ends (w : Walks) (g : WalkCuts) : WalkEnds :=
  fun s i => (walkArc w s i).ends (g s i)

def restoreWalks (w : Walks) (a : WalkEnds) :=
  allWalks fun s i => restoreCurve (walkArc w s i) (a s i)

def Walks.map (w : Walks) (F : Curve → Curve) : Walks :=
  ((F w.1.1,F w.1.2),(F w.2.1,F w.2.2))

def Walks.agree (Z : Region) (w v : Walks) :=
  ∀ s i, OrderedMatch Z (walkArc w s i) (walkArc v s i)

/-- Keep all visits up to the last return, including the parts in
between. Stochastic runs contain no genuine wall interval. The copies
and wall runs are determined by the original signed end value. -/
def Walks.uninterrupted (w : Walks) (p : Profile) (e : End) (R : ℝ) :=
  ∀ s, let a := e.outward (walkArc w s true)
       let b := e.outward (walkArc w s false)
       let u := e.wallValue (p.wall s)
       let Z := e.near R
       ((0 < u → SameEndVisits Z a b) ∧
        (u ≤ 0 → a.trace ∩ Z ⊆ closure s.physicalRay ∧
          ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧ Disjoint (a.after d).trace Z) ∧
        (u = 0 → SameEndVisits Z a b) ∧
        (u ≠ 0 → ∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace Z))

/-- Center of a translated band, specified by its outward distance. -/
def zoomEnd (e : End) (d : ℝ) := moveHeight (e.sign*d)

def extendedLevel (e : End) (d : ℝ) := atLevel (e.sign*d)

/-- An active label. Besides the short observed test at the gate, the
only restriction is an ordered tube outgoing from the last v. -/
structure ArcLabel where
  B : EndBox
  checkArc : Set Curve
  broad : Tube
  longer : Tube

namespace ArcLabel

def gate (A : ArcLabel) (e : End) (d : ℝ) :=
  dilation (Real.exp (e.sign*d)) '' A.B.v

def uses (A : ArcLabel) (e : End) (extra : Bool) (c : Curve) :=
  let a := e.outward c
  let T := if extra then A.longer else A.broad
  A.B.passes a ∧ A.B.fromV a ∈ A.checkArc ∧ T.follows (A.B.toV a).rev

/-- The tests on c are local in translation coordinates. A deterministic
wall interval has no such label and is cut at the band center. -/
def fits (A : ArcLabel) (e : End) (d : ℝ) (extra : Bool) (c : Curve) :=
  A.uses e extra (zoomEnd e d c)

def margins (A : ArcLabel) (e : End) (L n : ℝ) (extra : Bool) :=
  ∀ c, halfChord c → c.Simple → A.uses e extra c →
    let a := e.outward c
    let y := A.B.toV a
    y.trace ⊆ e.near (-L) ∧
    Disjoint (A.B.fromV a).trace (e.near (n*L)) ∧
    ∃ t ∈ unitInterval, y.rev.run t ∈ extendedLevel e (n*L) ∧
      y.rev.run '' Icc t 1 ⊆ e.near ((n-1)*L)

def localTest (A : ArcLabel) (e : End) (L : ℝ) (extra : Bool) :=
  MeasurableSet {c | A.uses e extra c} ∧
  ∀ c d, halfChord c → halfChord d → c.Simple → d.Simple →
    OrderedMatch (e.near (-40*L)) c d → (A.uses e extra c ↔ A.uses e extra d)

def valid (A : ArcLabel) (e : End) (L n : ℝ) (middle : Bool) :=
  A.B.valid ∧ A.B.area ⊆ band 0 (L/2) ∧ MeasurableSet A.checkArc ∧
  A.broad.valid ∧ A.localTest e L false ∧ A.margins e L n false ∧
  (middle = true → A.longer.valid ∧ A.localTest e L true ∧ A.margins e L 16 true ∧
    ∀ c, A.uses e true c → A.uses e false c)

end ArcLabel

end IGBlueprint
