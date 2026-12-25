import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S29LiftsData

/-! Copies from `IGBlueprint/RegularStarts.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def ratPoint (z : ℂ) := ∃ x y : ℚ, z = (x : ℂ) + (y : ℂ)*Complex.I

structure TravelDisk where
  z : ℂ
  r : ℝ

namespace TravelDisk

def inside (d : TravelDisk) := ballWin d.z d.r
def collar (d : TravelDisk) := ballWin d.z (2*d.r)
def outer (d : TravelDisk) := ballWin d.z (3*d.r)

def allowed (d : TravelDisk) (U : Window) :=
  0 < d.r ∧ ratPoint d.z ∧ (∃ q : ℚ, d.r = q) ∧
    closure (points d.outer) ⊆ points U \ {0}

/-- A fixed Borel version, in centered coordinates, of the ordinary
graph from w to first exit of the travel disk. -/
def graph (d : TravelDisk) (k : ℝ) (w : ℂ) :=
  let p := Seed.flow k 0 0
  let V := around d.inside w
  let O := around d.collar w
  let U := around d.outer w
  Classical.epsilon fun G : ModField O p.r → Curve =>
    Measurable G ∧ ∀ᵐ x ∂exitJoint p (fun _ => 0) V U,
      G (reduceField p.r (restrictField O x.2)) = x.1.exitPath V

end TravelDisk

end IGBlueprint

end

end
