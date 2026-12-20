import IGBlueprint.Lib.N59_2SobolevNormalization
import IGBlueprint.RealReadings

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped SchwartzMap FourierTransform ContDiff
namespace IGBlueprint.Lib.N59_2
open InteractingSLE.Sobolev

/-- Compactly supported real test families of uniformly bounded H³ norm
have uniformly bounded absolute mass. -/
theorem test_abs_mass_le {ψ : PlaneTest} {K : Set ℂ} (hK : IsCompact K)
    (hS : tsupport ψ⊆K) :
    (∫ z : ℂ,|ψ z|)≤(volume K).toReal+IGBlueprint.sobolevSq 3 ψ := by
  let f := schwartzCplx ψ.contDiff ψ.hasCompactSupport
  have hI : Integrable (fun ξ : ℂ => (1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2) := by
    have h := N4_7Reg.integrable_weight ψ.contDiff ψ.hasCompactSupport (s:=3) (by norm_num)
    simpa only [f,fourier_cplx_eq ψ.contDiff ψ.hasCompactSupport,Real.rpow_natCast,show (3:ℝ)=((3:ℕ):ℝ) by norm_num] using h
  have hL2 : (∫ z : ℂ,(ψ z)^2)≤IGBlueprint.sobolevSq 3 ψ := by
    calc
      _ = ∫ z : ℂ,‖f z‖^2 := by
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        change (ψ z)^2=‖(ψ z:ℂ)‖^2
        rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      _ = ∫ ξ : ℂ,‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := (SchwartzMap.integral_norm_sq_fourier f).symm
      _ ≤ ∫ ξ : ℂ,(1+‖ξ‖^2)^3*‖(𝓕 f : 𝓢(ℂ,ℂ)) ξ‖^2 := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI
        exact ae_of_all _ fun ξ => le_mul_of_one_le_left (sq_nonneg _) (by
          apply one_le_pow₀
          linarith [sq_nonneg ‖ξ‖])
      _ ≤ _ := (sobolev_normalization_three ψ.contDiff ψ.hasCompactSupport).1
  have hψ : Integrable (fun z : ℂ => (ψ z)^2) := (ψ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two,Pi.mul_apply] using (ψ.hasCompactSupport.mul_right (f':=(ψ:ℂ→ℝ))))
  have hI' : Integrable (K.indicator (fun _ => (1:ℝ))) := (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  have hpoint (z : ℂ) : |ψ z|≤K.indicator (fun _ => (1:ℝ)) z+(ψ z)^2 := by
    by_cases hz : z∈K
    · rw [indicator_of_mem hz]
      nlinarith [sq_nonneg (|ψ z|-1/2),sq_abs (ψ z)]
    · rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport (fun h => hz (hS h))]
      norm_num
  have h := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hI'.add hψ) (ae_of_all _ hpoint)
  change (∫ z : ℂ,|ψ z|)≤∫ z : ℂ,K.indicator (fun _ => (1:ℝ)) z+(ψ z)^2 at h
  rw [integral_add hI' hψ,integral_indicator hK.measurableSet,integral_const,smul_eq_mul,mul_one] at h
  simp only [Measure.real,Measure.restrict_apply_univ] at h
  linarith

end IGBlueprint.Lib.N59_2
