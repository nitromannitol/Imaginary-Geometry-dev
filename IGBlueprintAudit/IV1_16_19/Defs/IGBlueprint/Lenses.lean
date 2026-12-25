import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S29LiftsData

/-! Copies from `IGBlueprint/Lenses.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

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

def gapRegion (a c : Passage) := a.above ∩ c.below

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

end Lens

end IGBlueprint

end

end
