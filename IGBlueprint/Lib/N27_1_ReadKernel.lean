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

/-! 27.1: the read kernel is the image of the sample kernel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem ReadKernel (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    {i : ℕ} {s : ℝ} {F : WallSample → ℝ × PlaneRay}
    (hF : Measurable F) (he : F =ᵐ[wallLaw k e] wallCut i s)
    {Q : Kernel (ℝ × PlaneRay) WallSample} [IsMarkovKernel Q] (hQ : Given (wallLaw k e) F id Q)
    {X : WallSample → ℕ → Curve} {K : Kernel (ℝ × PlaneRay) WallRead}
    [IsMarkovKernel K] (hK : Given (wallLaw k e) F (fun x => (x.2, X x)) K) :
    ∀ᵐ r ∂(wallLaw k e).map F, AEMeasurable (fun x : WallSample => (x.2, X x)) (Q r) ∧
      (Q r).map (fun x => (x.2, X x)) = K r ∧ (K r).map Prod.fst = (Q r).map Prod.snd := by

  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have : IsProbabilityMeasure (wallLaw k e) := isProb_maximal h22 hp hU
  have : Nonempty WallSample := nonempty_of_isProbabilityMeasure (wallLaw k e)
  obtain ⟨x0⟩ := this
  have : Nonempty WallRead := ⟨(x0.2, X x0)⟩
  filter_upwards [conditional_read_eq (P := wallLaw k e) (A := F) (K := Q) (L := K) hQ hK] with r h
  refine ⟨h.1, h.2, ?_⟩
  rw [← h.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
  rfl

end IGBlueprint.Lib.N27_1
