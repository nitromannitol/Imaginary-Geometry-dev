import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.CurveBorel

/-! 27.1: a measurable version of the level cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem RecordVersion (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) (i : ℕ) (s : ℝ) :
    ∃ F : WallSample → ℝ × PlaneRay, Measurable F ∧ F =ᵐ[wallLaw k e] wallCut i s := by

  have hc : ∀ᵐ x ∂wallLaw k e, ∀ n, x.1 n ∈ N20_0.planeCont :=
    (WallLevels h22 hk e).mono fun x hx n => (hx n).1
  have ha := aemeasurable_levelCut hc i s
  exact ⟨ha.mk _, ha.measurable_mk, ha.ae_eq_mk.symm⟩

end IGBlueprint.Lib.N27_1
