import IGBlueprint.Lib.N76_1TargetSmooth
import IGBlueprint.Lib.N76_1TestContinuity

/-! The actual target-smoothed test lies in any open window containing the
closed smoothing neighborhood of the original compact image. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1TargetBuffer

open N76_1TargetSmooth N76_1MollifierMass N76_1CircleRead

/-- The whole support is confined to the Minkowski sum of the compact
image support and the closed mollification ball. -/
theorem support_buffer {ε : ℝ} (hε : 0<ε) {μ : Measure ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hμ : ∀ᵐ v∂μ,v∈K) :
    tsupport (targetKernel ε μ)⊆(fun (p : ℂ × ℂ) => p.1 + p.2) '' (K ×ˢ closedBall 0 ε) := by
  have hc : IsCompact ((fun (p : ℂ × ℂ) => p.1 + p.2) '' (K ×ˢ closedBall 0 ε)) :=
    (hK.prod (isCompact_closedBall (0:ℂ) ε)).image (continuous_fst.add continuous_snd)
  apply closure_minimal _ hc.isClosed
  intro w hw
  by_contra hn
  apply hw
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with v hv
  apply scaledBump_zero hε
  by_contra h
  have hball : w-v∈closedBall (0:ℂ) ε := by simpa [mem_closedBall,dist_zero_right] using le_of_not_gt h
  exact hn ⟨(v,w-v),⟨hv,hball⟩,by change v+(w-v)=w; rw [add_comm,sub_add_cancel]⟩

/-- The concrete smooth probability test obtained from a compact image
and a positive smoothing width. -/
def targetTest {U : Window} {ε : ℝ} (hε : 0<ε) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : ∀ᵐ v∂μ,v∈K)
    (hU : (fun (p : ℂ × ℂ) => p.1 + p.2) '' (K ×ˢ closedBall 0 ε)⊆points U) : Test U :=
  ⟨targetKernel ε μ,targetKernel_smooth hε μ,
    ((hK.prod (isCompact_closedBall (0:ℂ) ε)).image (continuous_fst.add continuous_snd)).of_isClosed_subset
       (isClosed_tsupport (targetKernel ε μ)) (support_buffer hε hK hμ),
    (support_buffer hε hK hμ).trans hU⟩

theorem targetTest_mass {U : Window} {ε : ℝ} (hε : 0<ε) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : ∀ᵐ v∂μ,v∈K)
    (hU : (fun (p : ℂ × ℂ) => p.1 + p.2) '' (K ×ˢ closedBall 0 ε)⊆points U) :
    ∫ z,targetTest hε μ hK hμ hU z=1 := targetKernel_integral hε μ

end IGBlueprint.Lib.N76_1TargetBuffer

#print axioms IGBlueprint.Lib.N76_1TargetBuffer.support_buffer
#print axioms IGBlueprint.Lib.N76_1TargetBuffer.targetTest
#print axioms IGBlueprint.Lib.N76_1TargetBuffer.targetTest_mass
