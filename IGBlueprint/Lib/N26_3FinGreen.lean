import IGBlueprint.Lib.N22_1FinGreenB
import IGBlueprint.Lib.N22_1FinIdx
import IGBlueprint.Lib.N30_2AnnulusTests
import IGBlueprint.Lib.N30_2AnnulusPairing
import QuantumZipper.Proofs.Thm12.Generator

/-!
# Node 26.3: variances of annulus tests and of small tests

* `exists_profile`, `exists_far_profile`: smooth radial-weight probability profiles in a small
  annulus about zero, or in an annulus outside a prescribed disk, with small weighted square.
* `green_annulus`: the Green variance of a test in an annulus all of whose circles leave the
  domain is at most the weighted square.
* `green_small`, `planeCov_small`: variances of uniformly small tests in a fixed disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric QuantumZipper LQGMetric.MarkovZB

/-- the weighted square of a profile -/
def wsq (p : ℂ → ℝ) (z : ℂ) : ℝ := ∫ w, (p w * ‖w - z‖) ^ 2

theorem wsq_nonneg (p : ℂ → ℝ) (z : ℂ) : 0 ≤ wsq p z := integral_nonneg fun _ => sq_nonneg _

theorem wsq_translate (p : ℂ → ℝ) (z : ℂ) : wsq (fun w => p (w - z)) z = wsq p 0 := by
  unfold wsq
  rw [← integral_sub_right_eq_self (fun w => (p w * ‖w - 0‖) ^ 2) z]
  simp only [sub_zero]

/-- **Small annuli about zero.** -/
theorem exists_profile {η r : ℝ} (hη : 0 < η) (hr : 0 < r) : ∃ a : ℝ, 0 < a ∧ a < r ∧ ∃ p : TestC,
    tsupport (p : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a r} ∧ (∀ w, 0 ≤ p w) ∧ ∫ w, p w = 1 ∧ wsq p 0 ≤ η := by
  obtain ⟨n, hn⟩ := exists_nat_gt (64 * expNegInvGlue 1 / InteractingSLE.GFF.bumpMass / η)
  obtain ⟨a, ha, har, p, h1, h2, h3, h4⟩ := N30_2AnnulusTests.exists_normalized_annulus_test
    (U := ⊤) 0 n.succ_pos hr (subset_univ _)
  refine ⟨a, ha, har, p, by simpa only [sub_zero] using h1, h2, h3, h4.trans ?_⟩
  have : (0 : ℝ) < (n.succ : ℕ) := by positivity
  rw [div_le_iff₀ this]
  rw [div_lt_iff₀ hη] at hn
  push_cast
  nlinarith

/-- **Annuli outside a disk.** -/
theorem exists_far_profile {η R : ℝ} (hη : 0 < η) (hR : 0 < R) : ∃ R' : ℝ, R < R' ∧ ∃ p : TestC,
    tsupport (p : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo R R'} ∧ (∀ w, 0 ≤ p w) ∧ ∫ w, p w = 1 ∧ wsq p 0 ≤ η := by
  obtain ⟨a, ha, ha1, p, h1, h2, h3, h4⟩ := exists_profile hη one_pos
  set l : ℝ := a / R with hl
  have hl0 : 0 < l := by positivity
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : ℂ => l ^ 2 * p (l • w) :=
    contDiff_const.mul (p.contDiff.comp (contDiff_const_smul l))
  have hhom : HasCompactSupport fun w : ℂ => p (l • w) :=
    p.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero l hl0.ne')
  have hcs : HasCompactSupport fun w : ℂ => l ^ 2 * p (l • w) := hhom.mul_left
  let q : TestC := ⟨fun w => l ^ 2 * p (l • w), hsm, hcs, subset_univ _⟩
  have hq : ∀ w, q w = l ^ 2 * p (l • w) := fun _ => rfl
  have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  refine ⟨R / a, by rw [lt_div_iff₀ ha]; nlinarith, q, ?_, fun w => ?_, ?_, ?_⟩
  · have hsub : tsupport (q : ℂ → ℝ) ⊆ (fun w : ℂ => l • w) ⁻¹' tsupport (p : ℂ → ℝ) := by
      refine closure_minimal (fun w hw => ?_) ((isClosed_tsupport _).preimage (continuous_const_smul l))
      refine subset_tsupport _ fun h0 => hw ?_
      show l ^ 2 * p (l • w) = 0
      rw [show p (l • w) = 0 from h0, mul_zero]
    refine hsub.trans fun w hw => ?_
    have hw' := h1 hw
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hl0, mem_Ioo] at hw' ⊢
    rw [hl, div_mul_eq_mul_div, lt_div_iff₀ hR, div_lt_iff₀ hR, one_mul] at hw'
    refine ⟨lt_of_mul_lt_mul_left hw'.1 ha.le, ?_⟩
    rw [lt_div_iff₀ ha]; linarith [hw'.2]
  · rw [hq]; exact mul_nonneg (sq_nonneg _) (h2 _)
  · simp only [hq]
    rw [integral_const_mul, Measure.integral_comp_smul volume (p : ℂ → ℝ) l, hfr, h3,
      abs_of_pos (by positivity), smul_eq_mul, mul_one, mul_inv_cancel₀ (by positivity)]
  · refine le_trans (le_of_eq ?_) h4
    unfold wsq
    have e : (fun w : ℂ => (q w * ‖w - 0‖) ^ 2) = fun w => l ^ 2 *
        (fun u : ℂ => (p u * ‖u - 0‖) ^ 2) (l • w) := by
      funext w
      simp only [hq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
      ring
    rw [e, integral_const_mul,
      Measure.integral_comp_smul volume (fun u : ℂ => (p u * ‖u - 0‖) ^ 2) l, hfr,
      abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

variable {A : Opens ℂ}

/-- **The variance of an annulus test.** -/
theorem green_annulus (hA : Anch A) (hne : (A : Set ℂ).Nonempty) (φ : TestC) {z : ℂ} {a b : ℝ}
    (ha : 0 < a) (hφ : tsupport (φ : ℂ → ℝ) ⊆ {w | ‖w - z‖ ∈ Ioo a b})
    (hcross : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, w ∉ (A : Set ℂ)) :
    greenCov A φ φ ≤ (2 * π) ^ 3 * wsq φ z := by
  refine gc_le hA hne (mul_nonneg (by positivity) (wsq_nonneg _ _)) fun f => ?_
  have hf := f.2
  have h0 (r : ℝ) (hr : r ∈ Ioo a b) : ∃ w ∈ sphere z r, f.1 w = 0 := by
    obtain ⟨w, hw, hwA⟩ := hcross r hr
    exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun hs => hwA (hf.2.2 hs)⟩
  have hsq := N30_2AnnulusPairing.annulus_pairing_sq φ φ.continuous φ.hasCompactSupport
    (hf.1.of_le (by simp)) hf.2.1 ha hφ h0
  have he : ∫ w, ‖fderiv ℝ f.1 w‖ ^ 2 = 2 * π * En A f.1 := by
    rw [en_eq_grad hf]
    unfold gradEnergy
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [he] at hsq
  refine hsq.trans_eq ?_
  unfold wsq
  ring

/-- **Small tests in a disk.** -/
theorem green_small (hA : Anch A) (hne : (A : Set ℂ).Nonempty) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : TestC, tsupport (φ : ℂ → ℝ) ⊆ closedBall 0 R → ∀ s : ℝ, 0 ≤ s → (∀ z, |φ z| ≤ s) →
      greenCov A φ φ ≤ C * s ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hA.local_bound R
  set v := (volume (closedBall (0 : ℂ) R)).toReal with hv
  refine ⟨C * v, by positivity, fun φ hφ s hs hφs => ?_⟩
  refine gc_le hA hne (by positivity) fun f => ?_
  have hc : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  have hfc : Continuous f.1 := f.2.1.continuous
  have e1 : ∫ z, f.1 z * φ z = ∫ z in closedBall (0 : ℂ) R, f.1 z * φ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport fun h => hz (hφ h), mul_zero]).symm
  have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict (closedBall (0 : ℂ) R))
    ((hfc.pow 2).continuousOn.integrableOn_compact hc)
    ((φ.continuous.pow 2).continuousOn.integrableOn_compact hc)
    ((hfc.mul φ.continuous).continuousOn.integrableOn_compact hc)
  have h3 : ∫ z in closedBall (0 : ℂ) R, φ z ^ 2 ≤ v * s ^ 2 := by
    refine (setIntegral_mono_on ((φ.continuous.pow 2).continuousOn.integrableOn_compact hc)
      (integrableOn_const (C := s ^ 2) hc.measure_lt_top.ne) isClosed_closedBall.measurableSet
      fun z _ => ?_).trans_eq ?_
    · show φ z ^ 2 ≤ s ^ 2
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφs z) 2
    · rw [setIntegral_const, smul_eq_mul]; rfl
  rw [e1]
  refine h2.trans ?_
  calc _ ≤ (C * En A f.1) * (v * s ^ 2) :=
        mul_le_mul (hb f.1 f.2) h3 (integral_nonneg fun _ => sq_nonneg _)
          (mul_nonneg hC (en_nonneg _ _))
    _ = _ := by ring

/-- **Small tests in the plane.** -/
theorem planeCov_small {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ : PlaneTest, tsupport (φ : ℂ → ℝ) ⊆ closedBall 0 R → ∀ s : ℝ, 0 ≤ s → (∀ z, |φ z| ≤ s) →
      |planeCov φ φ| ≤ C * s ^ 2 := by
  have hN := QuantumZipper.Generator.integrable_logNeg
  set N : ℂ → ℝ := fun y => max (-Real.log ‖y‖) 0 with hNdef
  set B := closedBall (0 : ℂ) R with hB
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBf : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  set v := (volume B).toReal with hv
  set L := (∫ y, N y) + Real.log (2 * R + 1) * v with hL
  have hlog : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  have hN0 : 0 ≤ ∫ y, N y := integral_nonneg fun _ => le_max_right _ _
  have hL0 : 0 ≤ L := by positivity
  have hind : Integrable (B.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hBm).2 (integrableOn_const hBf)
  have hindv : ∫ w, B.indicator (fun _ => (1 : ℝ)) w = v := by
    rw [integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one]; rfl
  refine ⟨L * v, by positivity, fun φ hφ s hs hφs => ?_⟩
  have hφ0 : ∀ z ∉ B, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
  have inner : ∀ z ∈ B, |∫ w, -Real.log ‖z - w‖ * φ z * φ w| ≤ s ^ 2 * L := fun z hz => by
    have hbd : Integrable fun w => s ^ 2 * (N (z - w) + Real.log (2 * R + 1) *
        B.indicator (fun _ => (1 : ℝ)) w) :=
      ((hN.comp_sub_left z).add (hind.const_mul _)).const_mul _
    have := norm_integral_le_of_norm_le hbd (f := fun w => -Real.log ‖z - w‖ * φ z * φ w)
      (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs] at this
      refine this.trans_eq ?_
      rw [integral_const_mul, integral_add (hN.comp_sub_left z) (hind.const_mul _),
        integral_const_mul, hindv, integral_sub_left_eq_self N]
    · by_cases hw : w ∈ B
      · rw [indicator_of_mem hw, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
        have h1 : |Real.log ‖z - w‖| ≤ N (z - w) + Real.log (2 * R + 1) := by
          have hd : ‖z - w‖ ≤ 2 * R := by
            have h1 := mem_closedBall_zero_iff.1 hz
            have h2 := mem_closedBall_zero_iff.1 hw
            linarith [norm_sub_le z w]
          have hup : Real.log ‖z - w‖ ≤ Real.log (2 * R + 1) := by
            rcases (norm_nonneg (z - w)).eq_or_lt with h | h
            · rw [← h, Real.log_zero]; exact hlog
            · exact Real.log_le_log h (by linarith)
          have hm := le_max_left (-Real.log ‖z - w‖) 0
          have hm0 := le_max_right (-Real.log ‖z - w‖) 0
          exact abs_le.2 ⟨by show -(max _ _ + _) ≤ _; linarith, by show _ ≤ max _ _ + _; linarith⟩
        have h2 : |φ z| * |φ w| ≤ s ^ 2 := by
          rw [sq]; exact mul_le_mul (hφs z) (hφs w) (abs_nonneg _) hs
        calc _ = (|φ z| * |φ w|) * |Real.log ‖z - w‖| := by ring
          _ ≤ _ := mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg _)
      · rw [hφ0 w hw, mul_zero, norm_zero]
        have := le_max_right (-Real.log ‖z - w‖) 0
        rw [indicator_of_notMem hw, mul_zero, add_zero]
        exact mul_nonneg (sq_nonneg _) this
  unfold planeCov
  have hbd : Integrable fun z => (s ^ 2 * L) * B.indicator (fun _ => (1 : ℝ)) z := hind.const_mul _
  have := norm_integral_le_of_norm_le hbd
    (f := fun z => ∫ w, -Real.log ‖z - w‖ * φ z * φ w) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs] at this
    refine this.trans_eq ?_
    rw [integral_const_mul, hindv]; ring
  · by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, mul_one]; exact inner z hz
    · rw [indicator_of_notMem hz, mul_zero]
      simp [hφ0 z hz]

end IGBlueprint.Lib.N26_3Fin
