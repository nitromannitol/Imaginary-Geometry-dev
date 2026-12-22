import IGBlueprint.Lib.N27_4_JointMap
import IGBlueprint.Lib.N27_4_HistRead

/-! The joint chart of two slits: definitions (Node 27.4, card 149). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def jointLo (a b : Stage) (s t : ℝ≥0) := hullTip (jointSet a b s t) (a.η s)

def jointHi (a b : Stage) (s t : ℝ≥0) := hullTip (jointSet a b s t) (b.η t)

def jointScale (x y : ℝ) (a b : Stage) (s t : ℝ≥0) :=
  (jointHi a b s t - jointLo a b s t) / (y - x)

def jointF (x y : ℝ) (a b : Stage) (s t : ℝ≥0) :=
  let c := jointScale x y a b s t
  jointMap (jointSet a b s t) c (jointLo a b s t - c * x)

def jointAngle (x y : ℝ) (a b : Stage) (s t : ℝ≥0) :=
  let c := jointScale x y a b s t
  jointArg (jointSet a b s t) c (jointLo a b s t - c * x)

end IGBlueprint.Lib.N27_4
