import IGBlueprint.Lib.N27_1CollarRef
import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_JointNear
import IGBlueprint.Lib.N27_1_CapFits
import IGBlueprint.Lib.N27_1_ReadCollar

/-! 27.1: a near-field version of the collar success probability is the reference one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)
open CollarRoute CollarLaw CollarScaled RefSucc

theorem NearVersion {D₁ : Set ℂ} (h22 : H22) {k : ℝ} (hk : flowing k) (e' : Side) (δ : ℝ) (u : Fld hWin → ℝ≥0∞)
    (hu : Measurable[nearFld D₁] u)
    (hm : ∀ B, MeasurableSet[nearFld D₁] B →
      ∫⁻ T in B, u T ∂gffLaw hWin (fun _ => e'.sign * lam k) =
        wallLaw k e' ((moveI ∘ Prod.snd) ⁻¹' B ∩ wallSet k e' (Ioo (-δ) δ))) :
    u =ᵐ[gffLaw hWin (fun _ => e'.sign * lam k)] refSucc k e' (wallSet k e' (Ioo (-δ) δ)) D₁ := by

  set μ := gffLaw hWin (fun _ => e'.sign * lam k)
  have hD : nearFld D₁ ≤ (inferInstance : MeasurableSpace (Fld hWin)) := nearFld_le D₁
  have : IsProbabilityMeasure μ :=
    N25_2.isProbabilityMeasure_gffLaw RefTail.hWin_adm (locallyIntegrableOn_const _)
  have hr := refSucc_spec h22 hk e' (wallSet k e' (Ioo (-δ) δ)) D₁
  refine ae_of_ae_trim hD ?_
  have : IsFiniteMeasure (μ.trim hD) := isFiniteMeasure_trim hD
  refine @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite _ (nearFld D₁) (μ.trim hD) _ u _
    hu hr.1 (fun B hB _ => ?_)
  rw [setLIntegral_trim hD hu hB, setLIntegral_trim hD hr.1 hB, hm B hB]
  exact (hr.2.2 B hB).symm

end IGBlueprint.Lib.N27_1
