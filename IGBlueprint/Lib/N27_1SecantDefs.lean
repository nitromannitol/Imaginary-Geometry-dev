import IGBlueprint.Lib.N24_3ActualPair
import IGBlueprint.Lib.N27_1LiveSecants

/-! Definitions of item 11 of node 27.1: the old line of an exit record, the kept clock and the
gap between the two lifted secants. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric N20_0 N21_3 N22_1 N24_3

def oldLine (b : PlaneRay) (t : ℝ) : Passage :=
  Passage.project ⟨Iic t, b.tipLog, logSecants (Iic t) b.tipLog, 0⟩ 0

def clockOf (c : InteriorChart) (B : Window) (x y : PlaneRay) (σ : ℝ ≃o ℝ) : Prop :=
  σ (x.exitTime B) = y.exitTime (c.image B) ∧
    ∀ v ≤ x.exitTime B, c.f ((oldLine x (x.exitTime B)).pos v) =
      (oldLine y (y.exitTime (c.image B))).pos (σ v)

def secantGap (c : InteriorChart) (B : Window) (L : ℂ → ℂ → ℝ) (x y : PlaneRay)
    (σ : ℝ ≃o ℝ) (v w : ℝ) : ℝ :=
  let X := oldLine x (x.exitTime B)
  let Y := oldLine y (y.exitTime (c.image B))
  X.arg v w - (Y.arg (σ v) (σ w) + L (Y.pos (σ v)) (Y.pos (σ w)))

end IGBlueprint.Lib.N27_1.Q025
