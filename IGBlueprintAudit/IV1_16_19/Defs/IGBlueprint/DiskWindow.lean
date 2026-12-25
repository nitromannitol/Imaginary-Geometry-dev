import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S21Entrance

/-! Copies from `IGBlueprint/DiskWindow.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def CircleWord.legal (a : CircleWord) :=
  a.ordered ∧ ∀ x ∈ Icc (0 : ℝ) fullTurn,
    -2 < (∑ i : a.Idx, if a.gap i ≤ x then a.ρ i else 0) ∧
    -2 < (∑ i : a.Idx, if x ≤ a.gap i then a.ρ i else 0)

def halfDisk (r : ℝ) := H ∩ Metric.ball (0 : ℂ) r
def hCap (r : ℝ) := win (halfDisk r)

/-- Opening and chart data. a is the lifted disk word, z the image
of the target in H, and x the chosen anchoring point. -/
structure Opening where
  a : CircleWord
  z : ℂ
  R : ℝ
  x : ℝ
deriving Inhabited

namespace Opening

def poleImage (o : Opening) := cis o.a.w * star o.z / o.z

def f (o : Opening) (w : ℂ) := o.poleImage * (w-o.z) / (w-star o.z)
def inv (o : Opening) (v : ℂ) := (v*star o.z - o.poleImage*o.z) / (v-o.poleImage)

def pivot (o : Opening) :=
  Classical.epsilon fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w+y) = o.poleImage

def location (o : Opening) (i : o.a.Idx) := (o.inv (cis (o.a.v i))).re

def word (o : Opening) : Word :=
  let l := List.ofFn (fun i : o.a.Idx => i)
  let mark := fun i => (o.location i,o.a.ρ i)
  ⟨(l.reverse.filter fun i => o.pivot < o.a.gap i).map mark,
   (l.filter fun i => o.a.gap i < o.pivot).map mark⟩

def valid (o : Opening) :=
  o.a.legal ∧ 0 < o.R ∧ 8*o.R < o.z.im ∧
  (∀ i, cis (o.a.v i) ≠ o.poleImage) ∧
  |o.x| ∈ Ioo (3*o.R/2) (2*o.R) ∧ o.x ∉ o.word.marks

def unforced (o : Opening) :=
  ∀ i, (o.a.gap i < o.pivot → o.x < 0) ∧ (o.pivot < o.a.gap i → 0 < o.x)

/-- The two argument lifts are based at the tip. -/
def lift (o : Opening) :=
  logAt (Metric.ball (0 : ℂ) (3*o.R)) o.f 0 (o.a.w * Complex.I)

def dlift (o : Opening) :=
  logAt (Metric.ball (0 : ℂ) (3*o.R)) (deriv o.f) 0
    (Real.log ‖deriv o.f 0‖ + (o.a.w + π/2)*Complex.I)

def correction (o : Opening) (q b : ℝ) (w : ℂ) :=
  o.a.strength q * (o.lift w).im + b * (o.lift w).re - chi q * (o.dlift w).im

end Opening

end IGBlueprint

end

end
