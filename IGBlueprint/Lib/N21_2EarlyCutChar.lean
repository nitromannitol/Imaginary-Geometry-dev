import IGBlueprint.Lib.N21_2CutChar
import IGBlueprint.Lib.N21_2EarlyPhysical

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3

/-- As the initial hull shrinks, the variance of a compactly supported
test has the plane Green covariance plus its constant-mode divergence. -/
theorem cutCov_asymptotic {e : PlaneRay} (he : e.generated) {W : Window}
    (φ : Test W) (h0 : (0:ℂ)∉tsupport φ) :
    Tendsto (fun s=>cutCov e s φ-(-s*(mass φ)^2+planeCov (asTest ⊤ φ) (asTest ⊤ φ)+
      2*mass φ*(∫ z,φ z*Real.log ‖z‖))) atBot (𝓝 0) := by
  have hh := earlyCov_error_integrable he φ h0
  refine hh.1.congr' ?_
  filter_upwards [hh.2,early_jCoord_uniform he φ.hasCompactSupport.isCompact h0 1 one_pos] with s hI hs
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have heq (z : ℂ) (hz : z∈tsupport φ) := jCoord_eq_cInv hf (hs z hz).1
  have hprod (x y : ℂ) :
      φ x*φ y*green2 (cInv e s x⁻¹) (cInv e s y⁻¹)=φ x*φ y*green2 (e.jCoord s x) (e.jCoord s y) := by
    by_cases hx : x∈tsupport φ
    · by_cases hy : y∈tsupport φ
      · rw [heq x hx,heq y hy]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hcov : (∫ p : ℂ × ℂ,φ p.1*φ p.2*green2 (cInv e s p.1⁻¹) (cInv e s p.2⁻¹)∂((volume:Measure ℂ).prod volume))=cutCov e s φ := by
    rw [integral_prod _ hI]
    unfold cutCov
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      simp_rw [hprod,mul_assoc,integral_const_mul]
  rw [hcov]

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖=Real.exp (-v/2) := by
  unfold charGaussian
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.div_re,neg_div]

/-- The mass-zero characteristic tends to the whole-plane Gaussian,
and a nonzero allowed mass is randomized by its increasing variance. -/
theorem cutChar_tendsto {e : PlaneRay} (he : e.generated) (p : Seed) {W : Window}
    (φ : Test W) (h0 : (0:ℂ)∉tsupport φ) :
    Tendsto (fun s=>charGaussian (cutMean p e s φ) (cutCov e s φ)) atBot
      (𝓝 (if mass φ=0 then charGaussian 0 (planeCov (asTest ⊤ φ) (asTest ⊤ φ)) else 0)) := by
  have hcov := cutCov_asymptotic he φ h0
  by_cases hz : mass φ=0
  · rw [if_pos hz]
    simp [hz] at hcov
    have hcov' : Tendsto (fun s=>cutCov e s φ) atBot (𝓝 (planeCov (asTest ⊤ φ) (asTest ⊤ φ))) := by
      have h := hcov.add_const (planeCov (asTest ⊤ φ) (asTest ⊤ φ))
      simpa only [sub_add_cancel,zero_add] using h
    have hmean : Tendsto (fun s=>cutMean p e s φ) atBot (𝓝 0) := by
      simpa [cutMean,hz] using earlyPhysical_mean he p φ h0
    unfold charGaussian
    exact (Complex.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hmean)).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hcov').div_const 2))
  · rw [if_neg hz]
    let C := planeCov (asTest ⊤ φ) (asTest ⊤ φ)+2*mass φ*(∫ z,φ z*Real.log ‖z‖)
    have hRef : Tendsto (fun s : ℝ=>-s*(mass φ)^2) atBot atTop :=
      tendsto_neg_atBot_atTop.atTop_mul_const (by positivity : 0<(mass φ)^2)
    have hCov : Tendsto (fun s=>cutCov e s φ) atBot atTop := by
      refine tendsto_atTop.2 fun B=>?_ 
      filter_upwards [hRef.eventually_ge_atTop (B-C+1),hcov.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with s hs h
      dsimp [C] at hs
      linarith
    have hneg : Tendsto (fun s=>-(cutCov e s φ)/2) atBot atBot :=
      (tendsto_neg_atTop_atBot.comp hCov).atBot_div_const (by norm_num)
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simp_rw [norm_charGaussian]
    exact Real.tendsto_exp_atBot.comp hneg

end IGBlueprint.Lib.N21_2
