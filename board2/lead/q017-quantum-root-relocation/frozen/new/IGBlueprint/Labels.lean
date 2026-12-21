import IGBlueprint.CutRecords

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A finite collection at each end. Middle labels are individual,
so a vertex makes the same choice for both incident transitions. A
shield label includes the deterministic and repeated pieces. -/

def usable (s : Shields) : Prop :=
  halfChord s.1 ∧ halfChord s.2 ∧ s.1.Simple ∧ s.2.Simple ∧
    ∃ U ⊆ half, ∃ f, IsBetween s.1 s.2 U f

def Walks.proper (w : Walks) :=
  usable (shields w) ∧ ∀ s i, (walkArc w s i).Simple ∧ halfChord (walkArc w s i)

def central (c : Curve) (s : Shields) :=
  Middle c ∧ c.openTrace ⊆ betweenChart s.1 s.2 '' half

structure Labels where
  m : ℕ
  w : ℕ
  mid : Fin m → ArcLabel
  edge : Fin w → Side → ArcLabel
  fits : Fin m → Fin w → Fin m → ℕ → ℕ → Prop

namespace Labels

def valid (A : Labels) (p : Profile) (e : End) (L : ℝ) :=
  (∀ i, (A.mid i).valid e L 8 true) ∧
  (∀ j s, e.wallValue (p.wall s) ≠ 0 → (A.edge j s).valid e L 12 false) ∧
  (∀ i j h a b, A.fits i h j a b ↔ A.fits j h i b a)

def shieldOK (A : Labels) (p : Profile) (e : End) (L : ℝ) (j : Fin A.w) (d : ℝ) (w : Walks) :=
  w.uninterrupted p e (d-40*L) ∧
  ∀ s, e.wallValue (p.wall s) ≠ 0 → (A.edge j s).fits e d false (walkArc w s false)

def good (T : BandTests) (e : End) (d : ℝ) (v : Visible) :=
  v.localView (e.sign*d) T.view ∈ T.accept

/-- All pairs of longer labels fitting the two middles must have at
least one compatible shield label, in either time order. -/
def covers (A : Labels) (p : Profile) (e : End) (L : ℝ) (T : BandTests) :=
  ∀ (D : ℝ) (a b : ℕ), a ≤ 1 → b ≤ 1 → min a b = 0 →
    let x := D+a*L
    let y := D+b*L
    ∀ (u : Curve) (w : Walks) (v : Curve), w.proper →
      central u (shields w) → central v (shields w) →
      w.uninterrupted p e (D-40*L) →
      good T e x (u,shields w,v) → good T e y (u,shields w,v) →
      (∃ i, (A.mid i).fits e x true u) ∧
      (∃ j, (A.mid j).fits e y true v) ∧
      ∀ i j, (A.mid i).fits e x true u → (A.mid j).fits e y true v →
        ∃ h, A.fits i h j a b ∧ A.shieldOK p e L h (max x y) w

end Labels

abbrev Scheme := End → Labels

structure Copy (A : Scheme) where
  i : (e : End) → Fin (A e).m
  h : (e : End) → Fin (A e).w
  j : (e : End) → Fin (A e).m
  x : End → ℕ
  y : End → ℕ

def Profile.clearEnds (p : Profile) (D : ℝ) :=
  0 < D ∧ ∀ s, ∀ i, |Real.log ((p.wall s).pos i)| < D

namespace Copy

variable {A : Scheme}

def compatible (C : Copy A) :=
  ∀ e, let a := C.x e
       let b := C.y e
       a ≤ b+1 ∧ b ≤ a+1 ∧
       (A e).fits (C.i e) (C.h e) (C.j e) (a - min a b) (b - min a b)

def height (C : Copy A) (L D : ℝ) (out : Bool) (e : End) :=
  D + (if out then C.y e else C.x e)*L

def shieldHeight (C : Copy A) (L D : ℝ) (e : End) :=
  max (C.height L D false e) (C.height L D true e)

def label (C : Copy A) (out : Bool) (e : End) :=
  (A e).mid (if out then C.j e else C.i e)

def edges (C : Copy A) (e : End) (s : Side) := (A e).edge (C.h e) s

def mTest (C : Copy A) (L D : ℝ) (out extra : Bool) : Set Curve :=
  {x | Middle x ∧ ∀ e, (C.label out e).fits e (C.height L D out e) extra x}

def wTest (C : Copy A) (p : Profile) (L D : ℝ) : Set Walks :=
  {w | w.proper ∧ ∀ e, (A e).shieldOK p e L (C.h e) (C.shieldHeight L D e) w}

def mCut (C : Copy A) (L D : ℝ) (out : Bool) : PairOfCuts :=
  fun e => (C.label out e).gate e (C.height L D out e)

def wCut (C : Copy A) (p : Profile) (L D : ℝ) : WalkCuts :=
  fun s first e =>
    let d := C.shieldHeight L D e
    if e.activePart (p.wall s) first then (C.edges e s).gate e d else extendedLevel e d

def middle (C : Copy A) (L D : ℝ) (out : Bool) (x : Curve) :=
  x.betweenCuts (C.mCut L D out)

def missing (C : Copy A) (L D : ℝ) (out : Bool) (x : Curve) :=
  x.ends (C.mCut L D out)

def measurable (C : Copy A) (p : Profile) (L D : ℝ) :=
  (∀ out extra, MeasurableSet (C.mTest L D out extra)) ∧ MeasurableSet (C.wTest p L D) ∧
  (∀ out, ∀ x ∈ C.mTest L D out false,
    restoreCurve (C.middle L D out x) (C.missing L D out x) = x) ∧
  ∀ w ∈ C.wTest p L D, restoreWalks (w.record (C.wCut p L D)) (w.ends (C.wCut p L D)) = w

end Copy

end IGBlueprint
