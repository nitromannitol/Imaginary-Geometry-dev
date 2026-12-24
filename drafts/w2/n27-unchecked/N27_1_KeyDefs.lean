import IGBlueprint.Lib.N25_6CompactReader
import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N27_1ChartRead
import IGBlueprint.Lib.N27_1_WallLevels
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! 27.1: definitions shared by the certificate cards: the measured key of a cut (346), the mean
sample condition (336), the path condition (355) and the trace distance (319). Definitions only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6 N21_2

def traceDist (v : ℚ → ℂ) : C(ℂ, ℝ) :=
  ⟨fun z => infDist z (range v), continuous_infDist_pt (range v)⟩

def readsMean (b : PlaneRay) (p : Seed) (s : ℝ) (d : ℕ → ℂ × ℝ) : Prop :=
  (∀ j, (d j).1 ∈ b.exterior s ∧ (d j).2 = b.mean p s (d j).1) ∧
  b.exterior s ⊆ closure (range fun j => (d j).1)

abbrev BankKey := C(ℂ, ℝ) × ℂ × (ℕ → ℂ × ℝ)

def keyReads (k : ℝ) (r : ℝ × PlaneRay) (u : BankKey) : Prop :=
  {z | u.1 z = 0} = r.2.trace r.1 ∧ u.2.1 = r.2.η r.1 ∧
    readsMean r.2 (Seed.flow k 0 0) r.1 u.2.2

def bankPath (f : ℂ → ℂ) (y : ℝ) (w : C(ℝ, ℂ)) : Prop :=
  w 0 = 0 ∧ w 1 = (y : ℂ) ∧
  ∀ t ∈ Ioo (0 : ℝ) 1, w t ∈ IGBlueprint.H ∧ ‖f (w t) + Complex.I‖ < 2

end IGBlueprint.Lib.N27_1
