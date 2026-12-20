import IGBlueprint.Lib.N59_2SobolevFourier
import IGBlueprint.Lib.N4_7Reg

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped SchwartzMap FourierTransform ContDiff Real
namespace IGBlueprint.Lib.N59_2
open InteractingSLE.Sobolev

/-- The Fourier convention used by the literal reading and the normalized
Schwartz Fourier convention control one another at order three. -/
theorem sobolev_normalization_three {ψ : ℂ→ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    let f := schwartzCplx hψ hψc
    let W := ∫ η : ℂ, (1+‖η‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) η‖^2
    W≤N4_7.sobIG 3 ψ ∧ N4_7.sobIG 3 ψ≤(2*Real.pi)^8*W := by
  let f := schwartzCplx hψ hψc
  let w (η : ℂ) := (1+‖η‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) η‖^2
  let G (η : ℂ) := (1+‖(2*Real.pi) • η‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) η‖^2
  have hπ : 0<2*Real.pi := by positivity
  have hπ1 : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
  have hw : Integrable w := by
    have h := N4_7Reg.integrable_weight hψ hψc (s:=3) (by norm_num)
    simpa only [w,f,fourier_cplx_eq hψ hψc,Real.rpow_natCast,show (3:ℝ)=((3:ℕ):ℝ) by norm_num] using h
  have hpoint (η : ℂ) : w η≤G η ∧ G η≤(2*Real.pi)^6*w η := by
    have hA : 1+‖η‖^2≤1+‖(2*Real.pi) • η‖^2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hπ,mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right (show 1≤(2*Real.pi)^2 by nlinarith) (sq_nonneg ‖η‖)]
    have hB : 1+‖(2*Real.pi) • η‖^2≤(2*Real.pi)^2*(1+‖η‖^2) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hπ,mul_pow]
      nlinarith
    constructor
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA 3) (sq_nonneg _)
    · have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB 3) (sq_nonneg ‖(𝓕 f : 𝓢(ℂ,ℂ)) η‖)
      dsimp [G,w]
      exact h.trans_eq (by ring)
  have hG : Integrable G := (hw.const_mul ((2*Real.pi)^6)).mono'
    (((continuous_const.add ((continuous_const_smul _).norm.pow 2)).pow 3).mul ((SchwartzMap.continuous (𝓕 f : 𝓢(ℂ,ℂ))).norm.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun η => by rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [G]; positivity)]; exact (hpoint η).2)
  have he : N4_7.sobIG 3 ψ = (2*Real.pi)^2*∫ η : ℂ,G η := by
    have he' : N4_7.sobIG 3 ψ = ∫ ξ : ℂ,G ((2*Real.pi)⁻¹ • ξ) := by
      unfold N4_7.sobIG
      apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
      simp only [G,N4_7.inner_eq_fourier,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [smul_inv_smul₀ hπ.ne']
      rw [fourier_cplx_eq hψ hψc]
    rw [he',Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=inv_nonneg.2 hπ.le),Complex.finrank_real_complex]
    rw [smul_eq_mul,inv_pow,inv_inv]
  change (∫ η,w η)≤N4_7.sobIG 3 ψ ∧ N4_7.sobIG 3 ψ≤(2*Real.pi)^8*(∫ η,w η)
  rw [he]
  have hGw := integral_mono_of_nonneg (ae_of_all _ fun η => by dsimp [w]; positivity) hG
    (ae_of_all _ fun η => (hpoint η).1)
  have hGi := integral_mono_of_nonneg (ae_of_all _ fun η => by dsimp [G]; positivity) (hw.const_mul _)
    (ae_of_all _ fun η => (hpoint η).2)
  rw [integral_const_mul] at hGi
  refine ⟨hGw.trans (le_mul_of_one_le_left (integral_nonneg fun η => by dsimp [G]; positivity) (by nlinarith)),?_⟩
  calc
    _ ≤ (2*Real.pi)^2*((2*Real.pi)^6*∫ η,w η) := mul_le_mul_of_nonneg_left hGi (by positivity)
    _ = _ := by ring

end IGBlueprint.Lib.N59_2
