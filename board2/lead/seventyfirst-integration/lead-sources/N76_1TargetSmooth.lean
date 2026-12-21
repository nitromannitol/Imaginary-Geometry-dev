import IGBlueprint.Lib.N76_1MollifierMass
import QuantumZipper.Proofs.GFF.K3.GreenLower1

/-! The target-smoothed probability test for arbitrary image-circle
measures. It is a genuine smooth compactly supported test, with exact
probability mass, for every positive width and buffered support. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N76_1TargetSmooth

open N76_1CircleRead N76_1MollifierMass

def targetKernel (ε : ℝ) (μ : Measure ℂ) (w : ℂ) : ℝ :=
  ∫ v,scaledBump ε (w-v)∂μ

theorem targetKernel_smooth {ε : ℝ} (hε : 0<ε) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (targetKernel ε μ) := by
  rw [contDiff_infty]
  intro n
  exact QuantumZipper.K3.contDiff_integral_comp_sub μ continuous_id n
    (scaledBump_smooth ε) (scaledBump_compact hε)

theorem targetKernel_support {ε R : ℝ} (hε : 0<ε) {μ : Measure ℂ} (hμ : ∀ᵐ v∂μ,v∈closedBall (0:ℂ) R) :
    tsupport (targetKernel ε μ)⊆closedBall (0:ℂ) (R+ε) := by
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  by_contra hn
  apply hw
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with v hv
  have h1 : ‖v‖≤R := by simpa [mem_closedBall,dist_zero_right] using hv
  have h2 : R+ε<‖w‖ := lt_of_not_ge (fun h=>hn (by simpa [mem_closedBall,dist_zero_right] using h))
  apply scaledBump_zero hε
  have ht : ‖w‖≤‖w-v‖+‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w-v) v
  linarith

theorem targetKernel_integral {ε : ℝ} (hε : 0<ε) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∫ w,targetKernel ε μ w=1 := by
  let F (p : ℂ × ℂ) := scaledBump ε (p.2-p.1)
  have hFc : Continuous F := (scaledBump_smooth ε).continuous.comp (continuous_snd.sub continuous_fst)
  have hb : Integrable (scaledBump ε) := (scaledBump_smooth ε).continuous.integrable_of_hasCompactSupport (scaledBump_compact hε)
  have hFi : Integrable F (μ.prod volume) := by
    rw [integrable_prod_iff hFc.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun v=>by
        change Integrable (fun w : ℂ=>scaledBump ε (w-v))
        simpa only [sub_eq_add_neg] using hb.comp_add_right (-v)
    · have he : (fun v : ℂ=>∫ w : ℂ,‖F (v,w)‖)=fun _=>∫ w : ℂ,‖scaledBump ε w‖ := by
        funext v
        simp only [F,sub_eq_add_neg]
        exact integral_add_right_eq_self (fun w : ℂ=>‖scaledBump ε w‖) (-v)
      rw [he]
      exact integrable_const _
  change (∫ w,∫ v,F (v,w)∂μ)=1
  rw [←integral_integral_swap (f:=fun v w=>F (v,w)) hFi]
  have he : (fun v : ℂ=>∫ w : ℂ,F (v,w))=fun _=>1 := by
    funext v
    simp only [F,sub_eq_add_neg,integral_add_right_eq_self,scaledBump_integral hε]
  rw [he,integral_const]
  simp

theorem targetKernel_nonneg {ε : ℝ} (hε : 0<ε) (μ : Measure ℂ) (w : ℂ) : 0≤targetKernel ε μ w :=
  integral_nonneg fun _=>scaledBump_nonneg hε _

end IGBlueprint.Lib.N76_1TargetSmooth

#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_smooth
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_support
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_integral
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_nonneg
