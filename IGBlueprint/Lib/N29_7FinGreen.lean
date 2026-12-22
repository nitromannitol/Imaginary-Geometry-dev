import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N30_2AnnulusPairing
import LQGMetric.Field.MarkovGermVer3A

/-! The Green form of a domain outside a long arc is close to the Green form of the same domain cut
at a large circle. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper LQGMetric.MarkovZB LQGMetric.MarkovGermVer
  QuantumZipper.K3

theorem cutq_zero {r R : ℝ} (hr : 0 < r) (hR : 2 * r < R) {w : ℂ} (hw : ¬ (2 * r < ‖w‖ ∧ ‖w‖ < R)) :
    ‖fderiv ℝ (logInf r R) w‖ ^ 2 = 0 := by
  rw [fderiv_logInf_eq_zero hr hR (x := w) (by simpa using hw)]; norm_num

theorem cutq_bound {r R δ : ℝ} (hr : 0 < r) (hR : 2 * r < R)
    (hCL : logCutoffConst / Real.log (R / (2 * r)) ≤ δ) (w : ℂ) :
    ‖fderiv ℝ (logInf r R) w‖ ^ 2 * ‖w‖ ^ 2 ≤ δ ^ 2 := by
  have hL : 0 < Real.log (R / (2 * r)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  by_cases hw : 2 * r < ‖w‖ ∧ ‖w‖ < R
  · have hw0 : 0 < ‖w‖ := by linarith [hw.1]
    have h1 := norm_fderiv_logInf_le hr hR w
    rw [sub_zero] at h1
    have h2 : ‖fderiv ℝ (logInf r R) w‖ * ‖w‖ ≤ δ := by
      refine le_trans ?_ hCL
      calc _ ≤ logCutoffConst / (Real.log (R / (2 * r)) * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right h1 hw0.le
        _ = _ := by field_simp
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2 2
  · rw [cutq_zero hr hR hw, zero_mul]; positivity

theorem annulus_support {f q : ℂ → ℝ} {r R : ℝ} (hr : 0 < r) (hR : 2 * r < R)
    (hqz : ∀ w : ℂ, ¬ (2 * r < ‖w‖ ∧ ‖w‖ < R) → q w = 0) :
    tsupport (fun w => f w * q w) ⊆ {w : ℂ | ‖w - 0‖ ∈ Ioo r (2 * R)} := by
  have h1 : tsupport (fun w => f w * q w) ⊆ {w : ℂ | 2 * r ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
    refine closure_minimal (fun w hw => ?_) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    by_contra hcon
    refine hw ?_
    have : ¬ (2 * r < ‖w‖ ∧ ‖w‖ < R) := fun h => hcon ⟨h.1.le, h.2.le⟩
    show f w * q w = 0
    rw [hqz w this, mul_zero]
  refine h1.trans fun w hw => ?_
  show ‖w - 0‖ ∈ Ioo r (2 * R)
  rw [sub_zero]
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

theorem int_sq {f q : ℂ → ℝ} (hf : Continuous f) (hfK : HasCompactSupport f) (hqc : Continuous q) :
    Integrable fun w => (f w) ^ 2 * q w := by
  have h1 : HasCompactSupport fun w => (f w) ^ 2 := hfK.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h2 : HasCompactSupport fun w => (f w) ^ 2 * q w := h1.mul_right
  exact ((hf.pow 2).mul hqc).integrable_of_hasCompactSupport h2

theorem int_mono {F G : ℂ → ℝ} (h0 : ∀ w, 0 ≤ F w) (hG : Integrable G) (h : ∀ w, F w ≤ G w) :
    ∫ w, F w ≤ ∫ w, G w :=
  integral_mono_of_nonneg (Eventually.of_forall h0) hG (Eventually.of_forall h)

theorem self_bound {I E : ℝ} (hI : 0 ≤ I) (hE : 0 ≤ E) (h : I ^ 2 ≤ E * I) : I ≤ E := by
  rcases hI.lt_or_eq with hp | h4
  · exact le_of_mul_le_mul_right (by rwa [sq] at h) hp
  · rwa [← h4]

/-- **A weight at infinity against a function which vanishes somewhere on every circle.** -/
theorem cut_poincare {f q : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f) (hqc : Continuous q)
    (hq0 : ∀ w, 0 ≤ q w) {r R δ : ℝ} (hr : 0 < r) (hR : 2 * r < R)
    (hqz : ∀ w : ℂ, ¬ (2 * r < ‖w‖ ∧ ‖w‖ < R) → q w = 0) (hqw : ∀ w : ℂ, q w * ‖w‖ ^ 2 ≤ δ ^ 2)
    (h0 : ∀ s ∈ Ioo r (2 * R), ∃ w ∈ sphere (0 : ℂ) s, f w = 0) :
    ∫ w, (f w) ^ 2 * q w ≤ (2 * π) ^ 2 * (∫ w, ‖fderiv ℝ f w‖ ^ 2) * δ ^ 2 := by
  have hsq := N30_2AnnulusPairing.annulus_pairing_sq (fun w => f w * q w) (hf.continuous.mul hqc)
    hfK.mul_right hf hfK hr (annulus_support hr hR hqz) h0
  have hI0 : 0 ≤ ∫ w, (f w) ^ 2 * q w := integral_nonneg fun w => mul_nonneg (sq_nonneg _) (hq0 w)
  have hD0 : 0 ≤ ∫ w, ‖fderiv ℝ f w‖ ^ 2 := integral_nonneg fun w => sq_nonneg _
  have e1 : ∫ w, f w * (f w * q w) = ∫ w, (f w) ^ 2 * q w := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show f w * (f w * q w) = _
    ring
  have i1 := int_sq hf.continuous hfK hqc
  have e2 : ∫ w, (f w * q w * ‖w - 0‖) ^ 2 ≤ δ ^ 2 * ∫ w, (f w) ^ 2 * q w := by
    rw [← integral_const_mul]
    have hpt : ∀ w, (f w * q w * ‖w - 0‖) ^ 2 ≤ δ ^ 2 * ((f w) ^ 2 * q w) := fun w => by
      rw [sub_zero]
      calc _ = (f w) ^ 2 * q w * (q w * ‖w‖ ^ 2) := by ring
        _ ≤ (f w) ^ 2 * q w * δ ^ 2 := mul_le_mul_of_nonneg_left (hqw w) (mul_nonneg (sq_nonneg _) (hq0 w))
        _ = _ := by ring
    exact int_mono (fun w => sq_nonneg _) (i1.const_mul (δ ^ 2)) hpt
  rw [e1] at hsq
  refine self_bound hI0 (by positivity) (hsq.trans ((mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq ?_)))
  ring

theorem sq_split {a b δ : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * b ^ 2 := by
  have h5 : 0 ≤ (δ * a - b) ^ 2 / δ := by positivity
  have h6 : (δ * a - b) ^ 2 / δ = δ * a ^ 2 + 1 / δ * b ^ 2 - 2 * a * b := by field_simp; ring
  nlinarith

theorem fderiv_cut {χ f : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1) (hf : ContDiff ℝ 1 f)
    {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : ‖fderiv ℝ (fun w => χ w * f w) w‖ ^ 2 ≤
      (1 + δ) * ‖fderiv ℝ f w‖ ^ 2 + (1 + 1 / δ) * ((f w) ^ 2 * ‖fderiv ℝ χ w‖ ^ 2) := by
  have e : fderiv ℝ (fun w => χ w * f w) w = χ w • fderiv ℝ f w + f w • fderiv ℝ χ w :=
    fderiv_fun_mul (hχ.contDiffAt.differentiableAt (by simp)) (hf.contDiffAt.differentiableAt (by simp))
  have h2 : ‖χ w • fderiv ℝ f w + f w • fderiv ℝ χ w‖ ≤ ‖fderiv ℝ f w‖ + |f w| * ‖fderiv ℝ χ w‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs]))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 w).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 w).2
  have h3 : (f w) ^ 2 * ‖fderiv ℝ χ w‖ ^ 2 = (|f w| * ‖fderiv ℝ χ w‖) ^ 2 := by rw [mul_pow, sq_abs]
  rw [h3, e]
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (sq_split hδ)

theorem energy_arith {δ D E F : ℝ} (hδ : 0 < δ) (h1 : F ≤ (2 * π) ^ 2 * D * δ ^ 2)
    (h2 : E ≤ (1 + δ) * D + (1 + 1 / δ) * F) :
    (2 * π)⁻¹ * E ≤ (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * ((2 * π)⁻¹ * D) := by
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 1 / δ by positivity)
  have h6 : (1 + 1 / δ) * ((2 * π) ^ 2 * D * δ ^ 2) = (2 * π) ^ 2 * (δ ^ 2 + δ) * D := by field_simp
  have h7 : E ≤ (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * D := by
    refine h2.trans ?_
    rw [h6] at h5
    linarith
  calc _ ≤ (2 * π)⁻¹ * ((1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * D) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

/-- The energy of the cut function. -/
theorem cut_energy {χ f : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ01 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f) {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∫ w, (f w) ^ 2 * ‖fderiv ℝ χ w‖ ^ 2 ≤ (2 * π) ^ 2 * (∫ w, ‖fderiv ℝ f w‖ ^ 2) * δ ^ 2) :
    gradEnergy (fun w => χ w * f w) ≤ (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * gradEnergy f := by
  have hfc := hf.continuous_fderiv (by simp)
  have hχc := hχ.continuous_fderiv (by simp)
  have hfK' : HasCompactSupport (fderiv ℝ f) := hfK.fderiv (𝕜 := ℝ)
  have hK2 : HasCompactSupport fun w => ‖fderiv ℝ f w‖ ^ 2 := by
    refine HasCompactSupport.intro hfK' fun w hw => ?_
    rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; norm_num
  have i1 : Integrable fun w => ‖fderiv ℝ f w‖ ^ 2 := (hfc.norm.pow 2).integrable_of_hasCompactSupport hK2
  have i2 : Integrable fun w => (f w) ^ 2 * ‖fderiv ℝ χ w‖ ^ 2 := int_sq hf.continuous hfK (hχc.norm.pow 2)
  have h2 : ∫ w, ‖fderiv ℝ (fun w => χ w * f w) w‖ ^ 2 ≤ (1 + δ) * (∫ w, ‖fderiv ℝ f w‖ ^ 2) +
      (1 + 1 / δ) * ∫ w, (f w) ^ 2 * ‖fderiv ℝ χ w‖ ^ 2 := by
    have i3 := i1.const_mul (1 + δ)
    have i4 := i2.const_mul (1 + 1 / δ)
    have h8 := int_mono (fun w => sq_nonneg _) (i3.add i4) (fderiv_cut hχ hχ01 hf hδ)
    refine h8.trans (le_of_eq ?_)
    rw [integral_add' i3 i4, integral_const_mul, integral_const_mul]
  exact energy_arith hδ h1 h2

/-- **Comparison of the Green forms.** -/
theorem green_cut {A S : Opens ℂ} (hA : Anch A) (hAne : (A : Set ℂ).Nonempty) (hS : Anch S)
    (hSne : (S : Set ℂ).Nonempty) {r R δ : ℝ} (hr : 0 < r) (hR : 2 * r < R) (hδ : 0 < δ)
    (hCL : logCutoffConst / Real.log (R / (2 * r)) ≤ δ)
    (hcross : ∀ s ∈ Ioo r (2 * R), ∃ w ∈ sphere (0 : ℂ) s, w ∉ (A : Set ℂ))
    (hAS : (A : Set ℂ) ∩ closedBall 0 R ⊆ S) (φ : TestC) (hφ : tsupport (φ : ℂ → ℝ) ⊆ closedBall 0 (2 * r)) :
    greenCov A φ φ ≤ (1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * greenCov S φ φ := by
  have hG := gc_nonneg hS hSne φ
  refine gc_le hA hAne (mul_nonneg (by positivity) hG) fun f => ?_
  have hf := f.2
  have hf1 : ContDiff ℝ 1 f.1 := hf.1.of_le (by simp)
  have hsub : tsupport (fun w => logInf r R w * f.1 w) ⊆ (A : Set ℂ) ∩ closedBall 0 R := by
    refine subset_inter ((tsupport_mul_subset_right (f := logInf r R) (g := f.1)).trans hf.2.2) ?_
    refine (tsupport_mul_subset_left (f := logInf r R) (g := f.1)).trans ?_
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    by_contra hcon
    exact hw (logInf_eq_zero hr hR (by simpa using (not_le.1 fun h => hcon (by simpa using h)).le))
  have hg : (fun w => logInf r R w * f.1 w) ∈ zeroSpace (S : Set ℂ) :=
    ⟨(contDiff_logInf hr hR).mul hf.1, hf.2.1.mul_left, hsub.trans hAS⟩
  have h1 := sq_int_le hS hSne φ ⟨_, hg⟩
  have e1 : ∫ z, logInf r R z * f.1 z * φ z = ∫ z, f.1 z * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show logInf r R z * f.1 z * φ z = f.1 z * φ z
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [logInf_eq_one hr hR (by simpa using hφ hz), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have hχ1 : ContDiff ℝ 1 (logInf r R) := (contDiff_logInf hr hR).of_le (by simp)
  have h2 := cut_energy hχ1 (logInf_mem_Icc r R) hf1 hf.2.1 hδ (cut_poincare hf1 hf.2.1
    ((hχ1.continuous_fderiv (by simp)).norm.pow 2) (fun w => sq_nonneg _) hr hR (fun w hw => cutq_zero hr hR hw)
    (cutq_bound hr hR hCL) fun s hs => by
      obtain ⟨w, hw, hwA⟩ := hcross s hs
      exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun h => hwA (hf.2.2 h)⟩)
  have e2 : En S (fun w => logInf r R w * f.1 w) = gradEnergy fun w => logInf r R w * f.1 w := en_eq_grad hg
  rw [show (∫ z, (fun w => logInf r R w * f.1 w) z * φ z) = _ from e1] at h1
  rw [show En S _ = _ from e2] at h1
  rw [en_eq_grad hf]
  calc _ ≤ _ := h1
    _ ≤ greenCov S φ φ * ((1 + δ + (2 * π) ^ 2 * (δ ^ 2 + δ)) * gradEnergy f.1) :=
        mul_le_mul_of_nonneg_left h2 hG
    _ = _ := by ring

end IGBlueprint.Lib.N29_7Fin
