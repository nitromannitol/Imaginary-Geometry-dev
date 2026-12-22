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

/-! 27.1: one kernel for the whole sample given the cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem WholeKernel (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    {i : ℕ} {s : ℝ} {F : WallSample → ℝ × PlaneRay}
    (hF : Measurable F) (he : F =ᵐ[wallLaw k e] wallCut i s) :
    ∃ Q : Kernel (ℝ × PlaneRay) WallSample, ∃ _ : IsMarkovKernel Q,
      Given (wallLaw k e) F id Q ∧ Given (wallLaw k e) (wallCut i s) id Q := by

  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have : IsProbabilityMeasure (wallLaw k e) := isProb_maximal h22 hp hU
  have hc : ∀ᵐ x ∂wallLaw k e, ∀ n, x.1 n ∈ N20_0.planeCont :=
    (WallLevels h22 hk e).mono fun x hx n => (hx n).1
  obtain ⟨Q, hQ, hG⟩ := maxPair_given (U := WallU) (P := wallLaw k e) hc hF.aemeasurable
  exact ⟨Q, hQ, hG, RMk.given_congr hG he (EventuallyEq.refl _ _)⟩

end IGBlueprint.Lib.N27_1
