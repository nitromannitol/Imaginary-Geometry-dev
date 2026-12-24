import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N24_3Fin

/-! Change of chart for the exit law of a line from `0`, with the singularity of the seed at `0`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint

/-- `ℓ` is the argument of `g w / w` which has the value of the chart's argument at `0`. -/
def ChartTurn (c : InteriorChart) (ℓ : ℂ → ℝ) : Prop :=
  ContinuousOn ℓ (points c.V) ∧ ℓ 0 = c.a 0 ∧
    ∀ w ∈ points c.V, ArgOf (ℓ w) (dslope c.g 0 w)

/-- What the change of chart adds to the regular part of the field. -/
def chartAdd (g : ℂ → ℂ) (a ℓ : ℂ → ℝ) (p : Seed) (w : ℂ) : ℝ :=
  -(chi p.q * a w) - p.A * ℓ w - p.b * Real.log ‖dslope g 0 w‖

/-- The image of the exit law is the exit law of the image, for every good seed. -/
def ChartExitLaw : Prop :=
  ∀ (p : Seed), p.good → Lib.N24_3Fin.OneExit p →
  ∀ (U V : Window) (f g : ℂ → ℂ) (a ℓ : ℂ → ℝ) (C O : Set ℂ) (h : ℝ) (C' O' : Set ℂ) (h' : ℝ) (B : Window)
    (X : Lib.N24_3Fin.Ctx U V f g a C O h C' O' h' B)
    (m : ℂ → ℝ), properData U m → ChartTurn (InteriorChart.mk U V f g a) ℓ →
    exitJoint p (fun w => m (g w) + chartAdd g a ℓ p w) (win (f '' points B)) V
      = (exitJoint p m B U).map
          (fun x => (Lib.N24_3Fin.imgM X x.1, pullAdd V g (chartAdd g a ℓ p) x.2))

end IGBlueprint.PrintedIV
