import IGBlueprint.Rectangles

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Tubes consist of a finite ordered list of open sets. The final
open set includes the terminal cap with its return margin. A chart
collar quantifies room without requiring regularity of the end beyond
the last gate. All completions are tested in prime ends. -/

structure Tube where
  n : ℕ
  patch : ℕ → Region
deriving Inhabited

namespace Tube

def valid (T : Tube) := 0 < T.n ∧ ∀ i, i < T.n → IsOpen (T.patch i)

def division (T : Tube) (a : ℕ → ℝ) :=
  a 0 = 0 ∧ a T.n = 1 ∧ ∀ i, i < T.n → a i ≤ a (i+1)

def follows (T : Tube) (c : Curve) : Prop :=
  ∃ a, T.division a ∧ ∀ i, i < T.n → (c.part (a i) (a (i+1))).trace ⊆ T.patch i

def ends (T : Tube) (e : End) (h r : ℝ) : Prop :=
  T.valid ∧ e.near h ⊆ T.patch (T.n-1) ∧
  T.patch (T.n-1) ∩ closure half ⊆ e.near r ∧
  ∀ c, T.follows c → ∃ t ∈ unitInterval, c.run t ∈ atLevel (e.sign*h) ∧
    c.run '' Icc t 1 ⊆ e.near r

/-- Read distances in one half-plane chart from tip to goal, with free
scale. An interior trail has a positive buffer in each successive open
set, in particular at all the joins. The two end collars have the required
constant readings on the appropriate sides. -/
def room (T : Tube) (d : ChordData) (r : Side → ℝ) (δ : ℝ) :=
  ∃ b : ℝ, 0 < b ∧
    (∀ s x, 0 ≤ x → (x < δ*b → d.w.cum s x = 0) ∧
      (b < δ*x → d.w.cum s x = r s)) ∧
    ∃ (c : Curve) (a : ℕ → ℝ), Middle c ∧ T.division a ∧
      ∀ i, i < T.n → ∀ z ∈ (c.part (a i) (a (i+1))).trace,
        MapsTo (d.f ∘ dilation b) (sBall z δ ∩ closure half) (T.patch i)

/-- The mass here includes completion, so an early threshold cannot count
as arrival at another access of the same physical vertex. -/
def complete (T : Tube) (d : ChordData) (k : ℝ) :=
  inChart d.f ((chordal k d.w).restrict {c | c.finish = pole ∧ T.follows (c.map d.f)})

end Tube

/-- The topological box with coordinates pointing from the outside
to the center. v and w are closed transverse intervals. -/
structure EndBox where
  F : ℂ → Sph
deriving Inhabited

namespace EndBox

def frame := {z : ℂ | z.re ∈ Icc (-4) 5 ∧ |z.im| ≤ 4}
def strip := {z ∈ frame | |z.im| < 1}
def area (B : EndBox) := B.F '' frame
def valid (B : EndBox) :=
  ContinuousOn B.F frame ∧ InjOn B.F frame ∧ B.area ⊆ half

def line (B : EndBox) (x : ℝ) := B.F '' {z ∈ frame | z.re = x}

def v (B : EndBox) := B.line 0
def w (B : EndBox) := B.line 2

def across (B : EndBox) (c : Curve) :=
  c.Simple ∧ c.start ∈ B.v ∧ c.finish ∈ B.w ∧
  c.trace ⊆ B.F '' {z ∈ strip | z.re ∈ Icc 0 2} ∧
  Disjoint c.openTrace (B.v ∪ B.w)

def exterior (B : EndBox) (c : Curve) :=
  c.finish ∈ B.v ∧
    Disjoint c.trace (B.F '' {z ∈ frame | 1/2 ≤ z.re ∧ |z.im| ≤ 2})

def center (B : EndBox) (c : Curve) :=
  c.start ∈ B.w ∧
    Disjoint c.trace (B.F '' {z ∈ frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})

/-- v is read for the last time BEFORE first w. -/
def toW (B : EndBox) (c : Curve) := c.through B.w
def fromW (B : EndBox) (c : Curve) := c.after (B.toW c)
def crossing (B : EndBox) (c : Curve) := ((B.toW c).rev.through B.v).rev
def toV (B : EndBox) (c : Curve) := ((B.toW c).rev.after (B.crossing c).rev).rev
def fromV (B : EndBox) (c : Curve) := c.after (B.toV c)

def passes (B : EndBox) (c : Curve) :=
  B.exterior (B.toV c) ∧ B.across (B.crossing c) ∧ B.center (B.fromW c) ∧
  Disjoint (B.fromW c).trace B.v

end EndBox

end IGBlueprint
