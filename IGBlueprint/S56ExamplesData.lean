import IGBlueprint.S56OrdinaryData
import IGBlueprint.S05

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def twoDistance (θ : ℝ) :=
  sInf (range fun n : ℤ => |θ * chi 2 - n * period 2|)

def twoAngle (θ : ℝ) :=
  let z := twoDistance θ
  if z < lam 2 then contactDimension 2 z else 1

def Radial.openGap (a : Radial) := ∀ t > 0, a.oneGap t ∈ Ioo 0 fullTurn

def diskFlow (k a β : ℝ) := Seed.flow k (a-2*chi k) β

end IGBlueprint
