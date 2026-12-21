import IGBlueprint.Lib.N30_2AnnulusEnergy
import IGBlueprint.Lib.N30_2AmbientCov
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Annular duality estimate for ambient compact tests. The test may
cross the missing continuum. Cauchy--Schwarz with squared radial
weights and the angular energy inequality gives vanishing covariance
when the radial weighted norm tends to zero. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2AnnulusPairing

open N30_2AnnulusEnergy N30_2AmbientCov

/-- Cauchy--Schwarz in squared nonnegative integral form. -/
theorem lintegral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ≥0∞}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ) :
    (∫⁻ w, p w*q w ∂μ)^2 ≤ (∫⁻ w, p w^2 ∂μ)*(∫⁻ w, q w^2 ∂μ) := by
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hp hq
  simp only [Pi.mul_apply,ENNReal.rpow_two] at hCS
  have he {x : ℝ≥0∞} : (x^(1/(2:ℝ)))^2 = x := by rw [← ENNReal.rpow_mul_natCast]; norm_num
  calc
    _ ≤ ((∫⁻ w, p w^2 ∂μ)^(1/(2:ℝ))*(∫⁻ w, q w^2 ∂μ)^(1/(2:ℝ)))^2 := by gcongr
    _ = _ := by rw [mul_pow,he,he]

/-- Angular Poincaré and squared Hölder give a weighted nonnegative
integral bound for the ordinary product on an annulus. -/
theorem annulus_lintegral_pair_bound (φ : ℂ → ℝ) (hφc : Continuous φ) {f : ℂ → ℝ}
    (hf : ContDiff ℝ 1 f) {z : ℂ} {a b : ℝ} (ha : 0 < a)
    (hzero : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, f w = 0) :
    (∫⁻ w in {w : ℂ | ‖w-z‖ ∈ Ioo a b}, ENNReal.ofReal |f w*φ w|)^2 ≤
      ENNReal.ofReal ((2*Real.pi)^2)*(∫⁻ w, ENNReal.ofReal (‖fderiv ℝ f w‖^2)) *
        ∫⁻ w, ENNReal.ofReal ((φ w*‖w-z‖)^2) := by
  let D : Set ℂ := {w : ℂ | ‖w-z‖ ∈ Ioo a b}
  let ν : Measure ℂ := volume.restrict D
  let p (w : ℂ) := ENNReal.ofReal (|f w| / ‖w-z‖)
  let q (w : ℂ) := ENNReal.ofReal (|φ w| * ‖w-z‖)
  have hnorm : Continuous (fun w : ℂ => ‖w-z‖) := (continuous_id.sub continuous_const).norm
  have hD : MeasurableSet D := hnorm.measurable measurableSet_Ioo
  have hp : Measurable p := ENNReal.measurable_ofReal.comp (hf.continuous.abs.measurable.div hnorm.measurable)
  have hq : Measurable q := ENNReal.measurable_ofReal.comp (hφc.abs.measurable.mul hnorm.measurable)
  have heP (w : ℂ) : p w^2 = ENNReal.ofReal (f w^2/‖w-z‖^2) := by
    dsimp [p]
    rw [← ENNReal.ofReal_pow (div_nonneg (abs_nonneg _) (norm_nonneg _)),div_pow,sq_abs]
  have heQ (w : ℂ) : q w^2 = ENNReal.ofReal ((φ w*‖w-z‖)^2) := by
    dsimp [q]
    rw [← ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) (norm_nonneg _)),mul_pow,mul_pow,sq_abs]
  have hpbound : (∫⁻ w, p w^2 ∂ν) ≤ ENNReal.ofReal ((2*Real.pi)^2) * ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ f w‖^2) := by
    simp only [heP,ν,D]
    exact annulus_lintegral_le hf ha hzero
  have hqbound : (∫⁻ w, q w^2 ∂ν) ≤ ∫⁻ w, ENNReal.ofReal ((φ w*‖w-z‖)^2) := by
    simp only [heQ,ν]
    exact (lintegral_mono_set (μ := volume) (f := fun w : ℂ => ENNReal.ofReal ((φ w*‖w-z‖)^2))
      (subset_univ D)).trans_eq (by rw [Measure.restrict_univ])
  have hePQ : (∫⁻ w, p w*q w ∂ν) = ∫⁻ w in D, ENNReal.ofReal |f w*φ w| := by
    apply setLIntegral_congr_fun hD
    intro w hw
    have hpos : 0 < ‖w-z‖ := ha.trans hw.1
    dsimp [p,q]
    rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) (norm_nonneg _)),abs_mul]
    congr 1
    field_simp [hpos.ne']
  change (∫⁻ w in D, ENNReal.ofReal |f w*φ w|)^2 ≤ _
  rw [← hePQ]
  exact (lintegral_mul_sq_le (μ := ν) hp.aemeasurable hq.aemeasurable).trans
    ((mul_le_mul_of_nonneg_right hpbound zero_le).trans (mul_le_mul_of_nonneg_left hqbound zero_le))

/-- The real absolute integral of a product supported in the annulus
is bounded by the corresponding nonnegative integral. -/
theorem ofReal_pair_sq_le {f φ : ℂ → ℝ} (hInt : Integrable (fun w => f w*φ w))
    {D : Set ℂ} (hD : MeasurableSet D) (hφ : tsupport φ ⊆ D) :
    ENNReal.ofReal ((∫ w, f w*φ w)^2) ≤ (∫⁻ w in D, ENNReal.ofReal |f w*φ w|)^2 := by
  have hEq : (∫ w, f w*φ w) = ∫ w in D, f w*φ w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := fun w : ℂ => f w*φ w) (fun w hw => by
      rw [show φ w = 0 from image_eq_zero_of_notMem_tsupport (fun hs => hw (hφ hs)),mul_zero])).symm
  have hn : |∫ w, f w*φ w| ≤ ∫ w in D, |f w*φ w| := by
    rw [hEq,← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := volume.restrict D) (fun w => f w*φ w))
  have hAbsI : IntegrableOn (fun w => |f w*φ w|) D := hInt.abs.restrict
  have hAbsEq : ENNReal.ofReal (∫ w in D, |f w*φ w|) = ∫⁻ w in D, ENNReal.ofReal |f w*φ w| :=
    ofReal_integral_eq_lintegral_ofReal hAbsI (ae_of_all _ fun _ => abs_nonneg _)
  rw [← hAbsEq,← ENNReal.ofReal_pow (integral_nonneg fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (sq_abs (∫ w, f w*φ w)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hn 2)

/-- Convert a product of two nonnegative Lebesgue integrals to its
ordinary real-integral bound when both factors are integrable. -/
theorem real_bound_of_lintegral_product {X C : ℝ} (hC : 0 ≤ C) {f g : ℂ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (h : ENNReal.ofReal X ≤ ENNReal.ofReal C * (∫⁻ z, ENNReal.ofReal (f z)) * ∫⁻ z, ENNReal.ofReal (g z)) :
    X ≤ C*(∫ z, f z)*(∫ z, g z) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0),
    ← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hg0),
    ← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (mul_nonneg hC (integral_nonneg hf0))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC (integral_nonneg hf0)) (integral_nonneg hg0))).1 h

/-- Integration of the squared norm of a compactly supported derivative. -/
theorem integrable_deriv_sq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f) :
    Integrable (fun w => ‖fderiv ℝ f w‖^2) := by
  have hDK : HasCompactSupport (fun w => ‖fderiv ℝ f w‖^2) :=
    (hK.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t^2) (by simp)
  exact ((hf.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hDK

/-- Radial weighting of the square of a continuous compact function
preserves integrability. -/
theorem integrable_radial_sq {φ : ℂ → ℝ} (hφc : Continuous φ) (hφK : HasCompactSupport φ) (z : ℂ) :
    Integrable (fun w => (φ w*‖w-z‖)^2) := by
  let r (w : ℂ) := ‖w-z‖
  have hnorm : Continuous r := (continuous_id.sub continuous_const).norm
  have hQK : HasCompactSupport (φ * r) := hφK.mul_right
  have hcont : Continuous (fun w : ℂ => (φ w*r w)^2) := (hφc.mul hnorm).pow 2
  have hsqK : HasCompactSupport (fun w : ℂ => (φ w*r w)^2) :=
    hQK.comp_left (g := fun t : ℝ => t^2) (by simp)
  exact hcont.integrable_of_hasCompactSupport hsqK

/-- Weighted ordinary integral bound for an ambient compact smooth
test supported in the annulus. -/
theorem annulus_pairing_sq (φ : ℂ → ℝ) (hφc : Continuous φ) (hφK : HasCompactSupport φ) {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfK : HasCompactSupport f) {z : ℂ} {a b : ℝ} (ha : 0 < a)
    (hφ : tsupport φ ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo a b})
    (hzero : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, f w = 0) :
    (∫ w, f w*φ w)^2 ≤ (2*Real.pi)^2 * (∫ w, ‖fderiv ℝ f w‖^2) * ∫ w, (φ w*‖w-z‖)^2 := by
  have hnorm : Continuous (fun w : ℂ => ‖w-z‖) := (continuous_id.sub continuous_const).norm
  have hD : MeasurableSet {w : ℂ | ‖w-z‖ ∈ Ioo a b} := hnorm.measurable measurableSet_Ioo
  have hfφK : HasCompactSupport (fun w : ℂ => f w*φ w) := hφK.mul_left
  have hfφi : Integrable (fun w => f w*φ w) := (hf.continuous.mul hφc).integrable_of_hasCompactSupport hfφK
  have h1 : ENNReal.ofReal ((∫ w, f w*φ w)^2) ≤ (∫⁻ w in {w : ℂ | ‖w-z‖ ∈ Ioo a b}, ENNReal.ofReal |f w*φ w|)^2 :=
    ofReal_pair_sq_le (f := f) (φ := φ) hfφi hD hφ
  have h2 := annulus_lintegral_pair_bound (z := z) (a := a) (b := b) φ hφc hf ha hzero
  have hfull := h1.trans h2
  exact real_bound_of_lintegral_product (sq_nonneg (2*Real.pi)) (integrable_deriv_sq hf hfK)
    (integrable_radial_sq hφc hφK z) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hfull

/-- The actual ambient Green covariance on any surviving admissible
subdomain obeys the weighted annulus bound. -/
theorem ambient_cov_le_annulus {U A : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U) (hAU : (A : Set ℂ) ⊆ U)
    (φ : TestOn U) {z : ℂ} {a b : ℝ} (ha : 0 < a)
    (hφ : tsupport φ ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo a b})
    (hcross : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, w ∉ (A : Set ℂ)) :
    zeroGFFTestCov A φ φ ≤ (2*Real.pi)^3 * ∫ w, (φ w*‖w-z‖)^2 := by
  let C := (2*Real.pi)^3 * ∫ w, (φ w*‖w-z‖)^2
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  rw [ambient_cov_eq_inner hU hAU,real_inner_self_eq_norm_sq]
  by_cases hp : ∃ f ∈ zeroSpace A, 0 < dirichletEnergyOn A f
  · have hbound (f : ℂ → ℝ) (hf : f ∈ zeroSpace A) :
        ⟪ambientRiesz A φ,gradFeat A f⟫ ≤ Real.sqrt C * ‖gradFeat A f‖ := by
      rw [inner_ambientRiesz_gradFeat hU hAU hp φ hf]
      have h0 (r : ℝ) (hr : r ∈ Ioo a b) : ∃ w ∈ sphere z r, f w = 0 := by
        obtain ⟨w,hw,hwA⟩ := hcross r hr
        exact ⟨w,hw,image_eq_zero_of_notMem_tsupport (fun hs => hwA (hf.2.2 hs))⟩
      have hsq := annulus_pairing_sq φ φ.continuous φ.hasCompactSupport (hf.1.of_le (by simp)) hf.2.1 ha hφ h0
      have hnorm : ‖gradFeat A f‖^2 = dirichletEnergyOn A f := norm_gradFeat_sq ((isDNSpace_zeroSpace A).smooth f hf) ((isDNSpace_zeroSpace A).energy f hf)
      have he : ∫ w, ‖fderiv ℝ f w‖^2 = 2*Real.pi*dirichletEnergyOn A f := by
        rw [energy_eq_of_tsupport_subset hf.2.2,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
      rw [he] at hsq
      have hsq' : (∫ w, f w*φ w)^2 ≤ (Real.sqrt C * ‖gradFeat A f‖)^2 := by
        rw [mul_pow,Real.sq_sqrt hC,hnorm]
        convert hsq using 1 <;> ring
      exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs]))
    have hself : ⟪ambientRiesz A φ,ambientRiesz A φ⟫ ≤ Real.sqrt C * ‖ambientRiesz A φ‖ := by
      have hv : ambientRiesz A φ ∈ closure (Submodule.span ℝ (gradFeat A '' zeroSpace A) : Set (GradSpace A)) := by
        rw [← Submodule.topologicalClosure_coe]; exact ambientRiesz_mem A φ
      refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) hv
      intro w hw
      obtain ⟨f,hf,rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace A) hw
      exact hbound f hf
    rw [real_inner_self_eq_norm_sq] at hself
    have hn : ‖ambientRiesz A φ‖ ≤ Real.sqrt C := by
      by_contra h
      have hp' : 0 < ‖ambientRiesz A φ‖ := (Real.sqrt_nonneg C).trans_lt (lt_of_not_ge h)
      nlinarith [mul_pos (sub_pos.2 (lt_of_not_ge h)) hp']
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hC)
  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (ambientRiesz_mem A φ),norm_zero,zero_pow two_ne_zero]
    exact hC

end IGBlueprint.Lib.N30_2AnnulusPairing
