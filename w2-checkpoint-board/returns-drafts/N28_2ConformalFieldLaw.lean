import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N22_1ProperFieldMarginal

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N25_2

/-- Exact field law under a conformal bijection of the entire
surviving component, with the actual real lift correction added to
its mean. No absolute continuity loss is incurred by the chart. -/
theorem conformal_field_law {V W : Window} {f : ℂ→ℂ}
    (hf : IsConformalBijection f V W) (hV : ZBAdmissible V) (hW : ZBAdmissible W)
    {m g : ℂ→ℝ} (hm : LocallyIntegrableOn m (points W))
    (hmf : LocallyIntegrableOn (fun z=>m (f z)) (points V))
    (hg : LocallyIntegrableOn g (points V)) :
    (gffLaw W m).map (fun T=>distPullback hf T+regular V g)=
      gffLaw V (fun z=>m (f z)+g z) := by
  let P := gffLaw W m
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_gffLaw hW hm
  let F : Fld W→Fld V := fun T=>distPullback hf T+regular V g
  have hFm : Measurable F := (measurable_add_fld _).comp (measurable_distPullback hf)
  have hZ := isZeroBoundaryGFF_distPullback hf (isZeroBoundaryGFF_gffLaw hW hm)
  have hmean : LocallyIntegrableOn (fun z=>m (f z)+g z) (points V) := hmf.add hg
  have he : (fun T=>F T-regular V (fun z=>m (f z)+g z))=
      fun T=>distPullback hf (T-regular W m) := by
    funext T
    apply fld_ext
    intro φ
    change distPullback hf T φ+regular V g φ-regular V (fun z=>m (f z)+g z) φ=
      distPullback hf (T-regular W m) φ
    rw [distPullback_apply,distPullback_apply,regular_apply hg,regular_apply hmean]
    change T (confPushTest hf φ)+∫ z,g z*φ z-∫ z,(m (f z)+g z)*φ z=
      T (confPushTest hf φ)-regular W m (confPushTest hf φ)
    rw [regular_apply hm,integral_mul_confPushTest]
    have hmφ := N4_1.integrable_mul_test_locW hmf φ
    have hgφ := N4_1.integrable_mul_test_locW hg φ
    simp only [add_mul]
    rw [integral_add hmφ hgφ]
    ring
  apply N22_1.proper_field_marginal hmean hV
  apply (gff_iff hmean).2
  exact ⟨inferInstance,hFm,he.symm ▸ hZ⟩

end IGBlueprint.Lib.N28_2
