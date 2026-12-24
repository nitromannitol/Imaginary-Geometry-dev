import IGBlueprint.Tubes

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Geometry of the end replacements, IG.tex 5378–5464. The units are
translated so the box is near height zero. The comparisons in this file
are *geometric* cuts, with no assumptions on probabilities or densities. -/

def joint {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (K : X → Measure Y) := μ.bind fun x => (K x).map (Prod.mk x)

def ChordData.reverse (d : ChordData) : ChordData := ⟨d.w.check,d.f ∘ exchange⟩

def ChordData.after (d : ChordData) (a : Stage) (t : ℝ≥0) : ChordData :=
  let g (s : Side) := (d.w.atSide s).map fun p => (a.imageOf s p.1 t - a.W t,p.2)
  ⟨⟨g .left,g .right⟩,d.f ∘ a.zipChart t⟩

/-- Room in the true survivor of a prescribed cut. Marks on the slit
are transported in the original half-plane, independently of clock. -/
def Tube.beyond (T : Tube) (d : ChordData) (r : Side → ℝ) (δ : ℝ) (c : Curve) :=
  ∀ (a : Stage) (t : ℝ≥0), SlitMap a t → (a.segment t).map d.f = c →
    T.room (d.after a t) r δ

def Comparison.shieldsAll {n : ℕ} (A : Comparison n) (useArc : Curve → Prop) :=
  ∀ t, let p := A.A t
       ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        useArc (c.map p.d.f) → c.trace ⊆ closure p.common ∧ Disjoint c.trace p.excluded

def Comparison.bands {n : ℕ} (A : Comparison n) (H : ℝ) :=
  ∀ i, |level (A.before.place i rCenter)| ≤ H

/-- A fixed end neighborhood, including the prescribed corridor to
the auxiliary point. K records the allowed crossings in the box.
The direction of the exterior tube is v to the end. -/
structure BoxData where
  box : EndBox
  endAt : End
  outer : Tube
  small : Tube
  K : Set Curve
  fixed : ChordData

namespace BoxData

def point (F : BoxData) := F.endAt.turn (pt 0)

def valid (F : BoxData) (N : ℕ) (H : ℝ) :=
  F.box.valid ∧ F.box.area ⊆ band 0 H ∧ F.outer.valid ∧ F.outer.n ≤ N ∧
  F.small.valid ∧ F.small.n ≤ N ∧ compactCurves F.K ∧
  (∀ c ∈ F.K, c.Simple ∧ c.start ∈ F.box.v ∧ c.finish ∈ F.box.w ∧
    c.trace ⊆ F.box.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2}) ∧
  F.fixed.good ∧ F.fixed.w = Word.bare ∧ F.fixed.launch ∈ F.box.area ∧
  (∀ c, F.outer.follows c → Disjoint c.trace F.box.w) ∧
  (∀ c, F.outer.follows c → c.start ∈ F.box.v → F.box.exterior c.rev) ∧
  (∀ c, F.small.follows c → Disjoint c.trace F.box.v)

/-- The observed part of a departure at first w. -/
def front (F : BoxData) (c : Curve) :=
  c = F.box.toW c ∧ c.finish ∈ F.box.w ∧ F.box.crossing c ∈ F.K ∧
    F.outer.follows (F.box.toV c).rev ∧ F.box.exterior (F.box.toV c)

def startEvent (F : BoxData) := {c : Curve | F.front (F.box.toW c)}

def rear (F : BoxData) (c : Curve) : Prop :=
  let u := c.rev.through F.box.w
  c = c.through F.box.v ∧ c.finish ∈ F.box.v ∧ u ∈ F.K ∧
    F.small.follows (c.rev.after u)

def segment (F : BoxData) (c : Curve) := c.rev.through F.box.w

/-- Crossing measure from the fixed unforced experiment. The last w
on the reversed prefix gives the first w in original order. -/
def base (F : BoxData) (k : ℝ) :=
  let μ := (F.fixed.law k).map fun c => c.through F.box.v
  (μ.restrict {c | F.rear c}).map F.segment

def arrivalArc (F : BoxData) (c : Curve) :=
  c.finish = F.point ∧ F.outer.follows c

def arrival (F : BoxData) (A : Comparison 2) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :=
  A.valid N B δ ∧ A.bands H ∧ A.shieldsAll F.arrivalArc ∧
  A.before.d.goal = F.point ∧ A.alt.d.goal = F.point ∧ A.before.d.launch ∈ F.box.v ∧
  (∀ t, ∀ u ∈ closure half, (A.A t).d.f u = F.point → u = pole) ∧
  A.alt.d.w.legal ∧ A.alt.d.w.atMostOne ∧
  ∀ s, A.alt.d.w.cum s 0 = 0 ∧ A.alt.d.w.total s = r s

/-- p is a true pole for this auxiliary chord. Its artificial marks
in a free normalization are separated and the completed tube misses
their relative collars. -/
def changes (F : BoxData) (a : ChordData) (r : Side → ℝ) (δ : ℝ) :=
  a.goal = F.fixed.launch ∧ ∃ b : Side → ℝ, (∀ s, b s ∈ Icc δ δ⁻¹ ∧
    a.w.atSide s = [(0,r s),(s.sign*b s,-r s)]) ∧
    ∀ c, halfChord c → c.Simple → let z := c.map a.f
      z ∈ F.startEvent → F.small.follows (F.box.fromW z) →
      ∀ s, Disjoint c.trace (sBall (realPt (s.sign*b s)) δ)

def departure (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :=
  A.valid N B δ ∧ A.bands H ∧ A.shieldsAll F.front ∧
  A.before.d.launch = F.point ∧ F.changes A.alt.d r δ ∧
  (∀ c, F.front c → A.alt.d.launch = c.start →
    F.small.beyond A.alt.d (fun _ => 0) δ c) ∧
  ∃ E : Comparison 1, E.valid N B δ ∧ E.bands H ∧
    E.before.d = A.alt.d.reverse ∧ E.alt.d = F.fixed ∧ E.shieldsAll F.rear

def openRoute (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (δ : ℝ) (c : Curve) :=
  ∀ u, F.rear u → F.segment u = c →
    F.outer.beyond A.alt.d.reverse (r ∘ Side.opp) δ u

end BoxData

end IGBlueprint
