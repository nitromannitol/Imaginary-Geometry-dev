import IGBlueprint.S29LiftsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Logarithmic components. Compress the two vertical ends to the
left and right vertices of a diamond. This is only a topological
compactification. The chart is conformal in the original log plane. -/

def squeeze (x : ℝ) := 2 * Real.arctan x / π

def packed (z : ℂ) :=
  let x := squeeze z.re
  pt (x + ((1-|x|)*squeeze z.im : ℝ)*Complex.I)

def unpack (x : Sph) : ℂ := Classical.epsilon fun z => packed z = x

def expPacked (x : Sph) :=
  if x = pt (-1) then pt 0 else if x = pt 1 then pole else pt (Complex.exp (unpack x))

namespace Passage

def packedLine (a : Passage) :=
  Curve.ofFun fun t => if t ≤ 0 then pt (-1) else if 1 ≤ t then pt 1 else
    packed (a.pos (Real.log (t/(1-t))))

def packedTo (a : Passage) (T : ℝ) :=
  Curve.ofFun fun t => if t ≤ 0 then pt (-1) else packed (a.pos (T+Real.log t))

def gapRegion (a c : Passage) := a.above ∩ c.below
def slitRegion (a : Passage) := (insert 0 (Complex.exp '' range a.pos))ᶜ

end Passage

/-- chart takes values in compactified coordinates. turn acts on
finite pairs in the uncompressed chart, away from the two vertices. -/
structure Lens where
  dom : Window
  chart : SphereMap
  turn : ℂ → ℂ → ℝ
deriving Inhabited

namespace Lens

def physical (l : Lens) := Complex.exp '' points l.dom
def room (l : Lens) := packed '' points l.dom
def entry (l : Lens) := l.chart (pt 0)
def exit (l : Lens) := l.chart pole
def liftMap (l : Lens) : ℂ → ℂ := unpack ∘ l.chart ∘ pt
def project (l : Lens) := Complex.exp ∘ l.liftMap

def valid (l : Lens) :=
  IsUniformization (pt ∘ unpack ∘ l.chart) half (onSphere l.dom) ∧
  MapsTo l.chart half (packed '' points l.dom) ∧
  ContinuousOn l.chart (closure half) ∧ BijOn l.chart (closure half) (closure l.room) ∧
  PairLift (closure H \ {0}) l.liftMap l.turn

def walls (l : Lens) (p r : Curve) :=
  p.precedes l.entry l.exit ∧ r.precedes l.entry l.exit ∧
  (p.between l.entry l.exit).openTrace = bank l.chart .right ∧
  (r.between l.entry l.exit).openTrace = bank l.chart .left

def incident (l : Lens) (a c : Passage) :=
  l.valid ∧ IsComp (a.gapRegion c) (points l.dom) ∧ l.walls a.packedLine c.packedLine

def crosses (l : Lens) (q : Curve) :=
  q.precedes l.entry l.exit ∧
  (q.between l.entry l.exit).trace = q.trace ∩ closure l.room ∧
  ((q.between l.entry l.exit).openTrace ∩ l.room).Nonempty

def traversal (l : Lens) (q : Curve) :=
  (q.between l.entry l.exit).map (InverseOn l.chart (closure half))

def completeIn (l : Lens) (U : Window) (a c : Passage) :=
  l.valid ∧ IsCompact (closure (points l.dom)) ∧ closure l.physical ⊆ points U ∧
  InjOn Complex.exp (points l.dom) ∧
  ∃ T ∈ a.I ∩ c.I, l.walls (a.packedTo T) (c.packedTo T) ∧
    Disjoint l.physical (Complex.exp '' (a.pos '' Iic T))

end Lens

def logPartition (a b c : Passage) :=
  a.packedLine.Simple ∧ b.packedLine.Simple ∧ c.packedLine.Simple ∧
  BijOn Complex.exp (a.gapRegion c) a.slitRegion ∧
  (∀ U, IsComp (a.gapRegion c) U →
    IsComp a.slitRegion (Complex.exp '' U) ∧
    ∃ l : Lens, l.incident a c ∧ points l.dom = U) ∧
  (∀ l : Lens, l.incident a c → l.crosses b.packedLine) ∧
  ∀ l j : Lens, l.incident a c → j.incident a c →
    a.packedLine.precedes l.exit j.entry →
    c.packedLine.precedes l.exit j.entry ∧ b.packedLine.precedes l.exit j.entry

end IGBlueprint
