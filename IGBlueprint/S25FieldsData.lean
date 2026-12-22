import IGBlueprint.Gauges

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ballWin (z : ℂ) (R : ℝ) := win (Metric.ball z R)
def remote (R : ℝ) := win {z : ℂ | R < ‖z‖}

variable {Ω : Type} [MeasurableSpace Ω]

def singleWall (b : Background) (K : Window) :=
  b.allowed K ∧ IsConnected (b.wall K) ∧ (b.wall K).Nontrivial

end IGBlueprint
