import IGBlueprint.Lib.N27_1_WholeKernel
import IGBlueprint.Lib.N27_1_FullGround
import IGBlueprint.Lib.N27_1_ReadKernel
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.CurveBorel

/-! 27.1: grounding and reading under one kernel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem SliceGround (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    {i : ℕ} {s : ℝ} {F : WallSample → ℝ × PlaneRay}
    (hF : Measurable F) (he : F =ᵐ[wallLaw k e] wallCut i s)
    {X : WallSample → ℕ → Curve} {K : Kernel (ℝ × PlaneRay) WallRead}
    [IsMarkovKernel K] (hK : Given (wallLaw k e) F (fun x => (x.2, X x)) K) :
    ∃ Q : Kernel (ℝ × PlaneRay) WallSample, ∃ _ : IsMarkovKernel Q,
      Given (wallLaw k e) F id Q ∧
      ∀ᵐ x ∂wallLaw k e, let r := F x
        (Q r).map (fun z => (z.2, X z)) = K r ∧ wallGround k e r ((K r).map Prod.fst) := by

  obtain ⟨Q, hQm, hQF, hQc⟩ := WholeKernel h22 hk e hF he
  refine ⟨Q, hQm, hQF, ?_⟩
  refine ae_of_ae_map hF.aemeasurable (p := fun r => (Q r).map (fun z => (z.2, X z)) = K r ∧
    wallGround k e r ((K r).map Prod.fst)) ?_
  filter_upwards [FullGround h22 hk e hF he hQc, ReadKernel h22 hk e hF he hQF hK] with r h1 h2
  refine ⟨h2.2.1, ?_⟩
  rw [h2.2.2]
  exact h1

end IGBlueprint.Lib.N27_1
