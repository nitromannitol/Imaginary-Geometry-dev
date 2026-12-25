import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.S76WeldingData
import LQGMetric.Papers.CONF.S3D112M2
import Mathlib
import MoT.SrfBase

/-!
# 15.O3, part C: tools for the change of variables

Area formula, inverse of a chart on compact sets, division by `|f'|²`, and the splitting of the Gagliardo seminorm in far and near pairs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S15O3

open InteractingSLE.Sobolev (gagSq l2Sq gagJ gagG gagKer)

variable {U V : Window} {f : ℂ → ℂ}

/-- Change of variables on a measurable part of the chart. -/
theorem lint_image (hf : Conf f V U) {O : Set ℂ} (hO : MeasurableSet O) (hOV : O ⊆ points V) {D : ℝ} (hD : ∀ z ∈ O, ‖deriv f z‖ ^ 2 ≤ D)
    (F : ℂ → ℝ≥0∞) : ∫⁻ y in f '' O, F y ≤ ENNReal.ofReal D * ∫⁻ z in O, F (f z) := by
  have hd : ∀ z ∈ O, HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) O z := fun z hz =>
    ((hf.diff.differentiableAt (V.isOpen.mem_nhds (hOV hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO hd (hf.inj.mono hOV), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hO fun z hz => ?_
  gcongr
  have : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ).det = ‖deriv f z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have e : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ).det
        = LinearMap.det (LinearMap.restrictScalars ℝ (LinearMap.mulLeft ℂ (deriv f z))) := by
      unfold ContinuousLinearMap.det
      congr 1
      ext w
      simp [mul_comm]
    rw [e, LinearMap.det_restrictScalars]
    simp [Algebra.norm_complex_apply]
  rw [this, abs_of_nonneg (sq_nonneg _)]
  exact hD z hz

/-- The inverse of a conformal map is Lipschitz on compact sets. -/
theorem inv_lip (hf : Conf f V U) {K : Set ℂ} (hK : K ⊆ points V) (hKc : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ c * ‖f a - f b‖ := by
  set g := Function.invFunOn f (points V)
  have hinv : ∀ z ∈ points V, g (f z) = z := fun z hz => hf.inj.leftInvOn_invFunOn hz
  have hop : IsOpen (f '' points V) := SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hf.diff hf.inj
  have hgd : DifferentiableOn ℂ g (f '' points V) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hf.diff hf.inj hinv hy).differentiableAt.differentiableWithinAt
  have hl : LocallyLipschitzOn (f '' K) g := by
    intro y hy
    have h1 : ContDiffAt ℂ 1 g y := (hgd.contDiffOn hop).contDiffAt (hop.mem_nhds (image_mono hK hy))
    obtain ⟨C, t, ht, hC⟩ := h1.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨C, hC⟩ := hl.exists_lipschitzOnWith_of_compact (hKc.image_of_continuousOn (hf.diff.continuousOn.mono hK))
  refine ⟨C + 1, by positivity, fun a ha b hb => ?_⟩
  have h := hC.dist_le_mul _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb)
  rw [hinv a (hK ha), hinv b (hK hb), dist_eq_norm, dist_eq_norm] at h
  nlinarith [norm_nonneg (f a - f b)]

/-- A smooth multiplier which divides by `|f'|²` on `K`. -/
theorem exists_mult (hf : Conf f V U) {K : Set ℂ} (hK : K ⊆ points V) (hKc : IsCompact K) :
    ∃ M : ℂ → ℝ, ContDiff ℝ ∞ M ∧ HasCompactSupport M ∧ ∀ z ∈ K, M z * ‖deriv f z‖ ^ 2 = 1 := by
  obtain ⟨χ, -, hχ⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn hKc hK
  have hne : ∀ z ∈ points V, ‖deriv f z‖ ^ 2 ≠ 0 := fun z hz => pow_ne_zero _ (norm_ne_zero_iff.2 (hf.deriv_ne hz))
  have hd : ContDiffOn ℝ ∞ (fun z => (‖deriv f z‖ ^ 2)⁻¹) (points V) := by
    have h1 : ContDiffOn ℂ ∞ (deriv f) (points V) := (hf.diff.deriv V.isOpen).contDiffOn V.isOpen
    exact ((h1.restrict_scalars ℝ).norm_sq ℝ).inv hne
  refine ⟨fun z => χ z * (‖deriv f z‖ ^ 2)⁻¹,
    InteractingSLE.Sobolev.contDiff_mul_of_contDiffOn V.isOpen χ.contDiff χ.tsupport_subset hd, χ.hasCompactSupport.mul_right, fun z hz => ?_⟩
  show χ z * (‖deriv f z‖ ^ 2)⁻¹ * ‖deriv f z‖ ^ 2 = 1
  rw [hχ hz, Pi.one_apply, one_mul, inv_mul_cancel₀ (hne z (hK hz))]

theorem add3 {a b : ℂ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) (c : ℂ → ℝ≥0∞) :
    ∫⁻ x, (2 * a x + 2 * b x + c x) = 2 * (∫⁻ x, a x) + 2 * (∫⁻ x, b x) + ∫⁻ x, c x := by
  rw [lintegral_add_left (f := fun x => 2 * a x + 2 * b x) ((ha.const_mul 2).add (hb.const_mul 2)), lintegral_add_left (ha.const_mul 2),
    lintegral_const_mul _ ha, lintegral_const_mul _ hb]

/-- Far pairs and near pairs. -/
theorem split_pairs {ψ : ℂ → ℝ} (hψ : Continuous ψ) {A B : Set ℂ} {δ ε : ℝ} (hδ : 0 < δ) (hB : MeasurableSet B) (hA : ∀ y, ψ y ≠ 0 → y ∈ A)
    (hAB : Metric.thickening δ A ⊆ B) :
    gagSq ε ψ ≤ 4 * gagJ ε δ⁻¹ * l2Sq ψ + ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal ((ψ x - ψ y) ^ 2 * gagKer ε (x - y)) := by
  have hk := InteractingSLE.Sobolev.gagKer_nonneg ε
  have hG := InteractingSLE.Sobolev.gagG_nonneg ε δ⁻¹
  have mG : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (gagG ε δ⁻¹ (p.1 - p.2)) :=
    ((InteractingSLE.Sobolev.measurable_gagG ε δ⁻¹).comp measurable_sub).ennreal_ofReal
  have mψ : Measurable fun x => ENNReal.ofReal (ψ x ^ 2) := (hψ.pow 2).measurable.ennreal_ofReal
  set H : ℂ → ℂ → ℝ≥0∞ := fun x y => ENNReal.ofReal ((ψ x - ψ y) ^ 2 * gagKer ε (x - y))
  set a : ℂ → ℂ → ℝ≥0∞ := fun x y => ENNReal.ofReal (ψ x ^ 2) * ENNReal.ofReal (gagG ε δ⁻¹ (x - y))
  set b : ℂ → ℂ → ℝ≥0∞ := fun x y => ENNReal.ofReal (ψ y ^ 2) * ENNReal.ofReal (gagG ε δ⁻¹ (x - y))
  have ma : Measurable fun p : ℂ × ℂ => a p.1 p.2 := (mψ.comp measurable_fst).mul mG
  have mb : Measurable fun p : ℂ × ℂ => b p.1 p.2 := (mψ.comp measurable_snd).mul mG
  have hpt : ∀ x y, H x y ≤ 2 * a x y + 2 * b x y + B.indicator (fun x => B.indicator (H x) y) x := by
    intro x y
    rcases le_or_gt δ ‖x - y‖ with h | h
    · refine le_trans ?_ le_self_add
      have e : gagG ε δ⁻¹ (x - y) = gagKer ε (x - y) := by
        unfold gagG
        rw [min_eq_left, one_mul]
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [inv_mul_eq_div]; exact (one_le_div hδ).2 h
      simp only [H, a, b, e]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hk _)))
          (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hk _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg (sq_nonneg (ψ x + ψ y)) (hk (x - y))]
    · by_cases h0 : ψ x = 0 ∧ ψ y = 0
      · simp only [H, h0.1, h0.2]; simp
      · have hxy : x ∈ B ∧ y ∈ B := by
          rcases not_and_or.1 h0 with h1 | h1
          · exact ⟨hAB (Metric.self_subset_thickening hδ _ (hA x h1)),
              hAB (Metric.mem_thickening_iff.2 ⟨x, hA x h1, by rwa [dist_comm, dist_eq_norm]⟩)⟩
          · exact ⟨hAB (Metric.mem_thickening_iff.2 ⟨y, hA y h1, by rwa [dist_eq_norm]⟩),
              hAB (Metric.self_subset_thickening hδ _ (hA y h1))⟩
        rw [indicator_of_mem hxy.1, indicator_of_mem hxy.2]
        exact le_add_self
  have e1 : ∫⁻ x, ∫⁻ y, a x y = gagJ ε δ⁻¹ * l2Sq ψ := by
    have : ∀ x, ∫⁻ y, a x y = gagJ ε δ⁻¹ * ENNReal.ofReal (ψ x ^ 2) := fun x => by
      simp only [a]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (gagG ε δ⁻¹ z)) x, mul_comm]; rfl
    simp only [this]
    rw [lintegral_const_mul _ mψ]; rfl
  have e2 : ∫⁻ x, ∫⁻ y, b x y = gagJ ε δ⁻¹ * l2Sq ψ := by
    rw [lintegral_lintegral_swap mb.aemeasurable]
    have : ∀ y, ∫⁻ x, b x y = gagJ ε δ⁻¹ * ENNReal.ofReal (ψ y ^ 2) := fun y => by
      simp only [b]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (gagG ε δ⁻¹ z)) y, mul_comm]; rfl
    simp only [this]
    rw [lintegral_const_mul _ mψ]; rfl
  have e3 : ∫⁻ x, ∫⁻ y, B.indicator (fun x => B.indicator (H x) y) x = ∫⁻ x in B, ∫⁻ y in B, H x y := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx]; exact lintegral_indicator hB _
    · simp only [indicator_of_notMem hx, lintegral_zero]
  calc gagSq ε ψ ≤ ∫⁻ x, ∫⁻ y, (2 * a x y + 2 * b x y + B.indicator (fun x => B.indicator (H x) y) x) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = ∫⁻ x, ((2 * ∫⁻ y, a x y) + (2 * ∫⁻ y, b x y) + ∫⁻ y, B.indicator (fun x => B.indicator (H x) y) x) := by
        refine lintegral_congr fun x => ?_
        have m1 : Measurable (a x) := ma.comp (measurable_const.prodMk measurable_id)
        have m2 : Measurable (b x) := mb.comp (measurable_const.prodMk measurable_id)
        exact add3 m1 m2 _
    _ = 2 * (∫⁻ x, ∫⁻ y, a x y) + 2 * (∫⁻ x, ∫⁻ y, b x y) + ∫⁻ x, ∫⁻ y, B.indicator (fun x => B.indicator (H x) y) x := by
        have m1 : Measurable fun x => ∫⁻ y, a x y := ma.lintegral_prod_right'
        have m2 : Measurable fun x => ∫⁻ y, b x y := mb.lintegral_prod_right'
        exact add3 m1 m2 _
    _ = _ := by rw [e1, e2, e3]; ring

end MoT.S15O3
