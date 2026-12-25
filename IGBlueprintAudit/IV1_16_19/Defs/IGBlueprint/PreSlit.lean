import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.BoundaryTips
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HalfRays

/-! Copies from `IGBlueprint/PreSlit.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def roundIn (u : ℂ) := InverseOn (diskToHalf u) (closure disc)
def roundOut (u : ℂ) := roundIn u ∘ exchange
def toOut (u : ℂ) := exchange ∘ diskToHalf u

def planarFill (A : Region) := (connectedComponentIn Aᶜ pole)ᶜ

namespace Radial

def allFused (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  r.fullFusion a t ∨ ∀ i : a.Idx, r.gap a i t = fullTurn

def beforeFusion (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  ∀ s ≤ t, ¬ r.allFused a s

def arc (r : Radial) (t : ℝ≥0) :=
  Curve.ofFun fun v => pt (r.tip ((t:ℝ)*v).toNNReal)

end Radial

end IGBlueprint

end

end
