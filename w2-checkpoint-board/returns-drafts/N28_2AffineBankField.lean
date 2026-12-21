import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6FieldCompose
import SupercriticalConformalCovariance.ZBConformal.GFFLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open LQGMetric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint QuantumZipper

/-- Positive affine zoom about a real bank coordinate is a genuine
conformal bijection of the entire half-plane. -/
theorem bank_zoom_bij (a y : ℝ) (hy : 0<y) :
    IsConformalBijection (fun z : ℂ=>(a:ℂ)+(y:ℂ)*z) hWin hWin := by
  refine ⟨(differentiable_const.add (differentiable_id.const_mul (y:ℂ))).differentiableOn,?_,?_,?_⟩
  · intro z hz
    change 0<z.im at hz
    change 0<((a:ℂ)+(y:ℂ)*z).im
    simpa [Complex.add_im,Complex.mul_im] using mul_pos hy hz
  · intro z hz w hw he
    have hn : (y:ℂ)≠0 := Complex.ofReal_ne_zero.2 hy.ne'
    exact mul_left_cancel₀ hn (add_left_cancel he)
  · intro z hz
    let u : ℂ := (y⁻¹:ℝ)*(z-(a:ℂ))
    refine ⟨u,?_,?_⟩
    · change 0<u.im
      change 0<z.im at hz
      simpa [u,Complex.mul_im,Complex.sub_im] using mul_pos (inv_pos.2 hy) hz
    · dsimp [u]
      rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hy.ne',Complex.ofReal_one,one_mul,add_sub_cancel]

/-- Conformal pullback of the whole half-plane reference field
preserves the exact regular harmonic mean after the positive
reparametrization. This uses the zero-boundary conformal covariance
and the literal distributional test substitution. -/
theorem conformal_gffLaw_to_half {U : Window} {F : ℂ→ℂ}
    (B : IsConformalBijection F hWin U) (hU : ZBAdmissible U) {m : ℂ→ℝ}
    (hm : ContinuousOn m (points U)) :
    (gffLaw U m).map (distPullback B)=gffLaw hWin (m∘F) := by
  have hm₀ := hm.locallyIntegrableOn U.isOpen.measurableSet
  have hmF := (hm.comp B.1.continuousOn B.2.mapsTo).locallyIntegrableOn hWin.isOpen.measurableSet
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw hU hm₀
  haveI : IsProbabilityMeasure (gffLaw U m) := N25_2.isProbabilityMeasure_gffLaw hU hm₀
  have hP := isZeroBoundaryGFF_distPullback B hZ
  have he (g : Fld U) : distPullback B g-regular hWin (m∘F)=distPullback B (g-regular U m) := by
    apply DFunLike.ext
    intro φ
    change distPullback B g φ-regular hWin (m∘F) φ=distPullback B (g-regular U m) φ
    simp only [distPullback_apply,N25_2.regular_apply hmF]
    change g (confPushTest B φ)-(∫ z,m (F z)*φ z)=g (confPushTest B φ)-regular U m (confPushTest B φ)
    rw [N25_2.regular_apply hm₀,integral_mul_confPushTest B φ m]
  apply N4_1.map_eq_gffLaw' hmF
  refine (N25_2.gff_iff hmF).2 ⟨inferInstance,measurable_distPullback B,?_⟩
  simpa only [he] using hP

/-- Positive affine wall zoom as a special case of conformal transport. -/
theorem bank_zoom_gffLaw (a y : ℝ) (hy : 0<y) {m : ℂ→ℝ}
    (hm : ContinuousOn m (points hWin)) :
    let F := fun z : ℂ=>(a:ℂ)+(y:ℂ)*z
    (gffLaw hWin m).map (distPullback (bank_zoom_bij a y hy))=gffLaw hWin (m∘F) := by
  exact conformal_gffLaw_to_half (bank_zoom_bij a y hy) N4_1.hWin_adm' hm

end IGBlueprint.Lib.N28_2
