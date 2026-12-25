import MoT.S07IA
import MoT.S03F1F
import MoT.S05M6F

/-!
# S07I, file B: tested means and variances in the limit
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real Classical

namespace MoT.S07I

open MoT.S03F1 IGBlueprint.Lib.N21_2Fin

/-! ## Integrals against a test of mass zero -/

/-- Two functions which agree on the support up to a constant and an error `ε` have nearly the same neutral integrals. -/
theorem int_close {φ : Test dWin} (hφ : ∫ z, φ z = 0) {f L : ℂ → ℝ} {c ε : ℝ} (hf : Integrable fun z => f z * φ z)
    (hL : Integrable fun z => L z * φ z) (h : ∀ᵐ z, z ∈ tsupport φ → |f z - L z - c| ≤ ε) :
    |(∫ z, f z * φ z) - ∫ z, L z * φ z| ≤ ε * ∫ z, |φ z| := by
  have hi := S03F1.integrable_test φ
  have e : (∫ z, f z * φ z) - ∫ z, L z * φ z = ∫ z, (f z - L z - c) * φ z := by
    have h1 : ∫ z, (f z * φ z - L z * φ z) - c * φ z = _ := integral_sub (hf.sub hL) (hi.const_mul c)
    rw [integral_sub hf hL, integral_const_mul, hφ, mul_zero, sub_zero] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  rw [e, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul ε) ?_
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  by_cases h1 : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (hz h1) (abs_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport h1]

theorem tendsto_of {F : ℝ → ℝ} {l C : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ T in atTop, |F T - l| ≤ C * ε) :
    Tendsto F atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have hD : 0 < |C| + 1 := by positivity
  set e : ℝ := min (1 / 2) (r / (|C| + 1) / 2)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he2 : e * 2 * (|C| + 1) ≤ r := by
    have : e ≤ r / (|C| + 1) / 2 := min_le_right _ _
    rwa [le_div_iff₀ two_pos, le_div_iff₀ hD] at this
  filter_upwards [h e he (min_le_left _ _)] with T hT
  rw [Real.dist_eq]
  have := mul_le_mul_of_nonneg_right (le_abs_self C) he.le
  nlinarith

/-- A function which is integrable against the push is integrable, read in the chart, against the test. -/
theorem integrable_push {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {φ : Test V} {ψ : Test U} (hψ : IsPush f V φ ψ)
    {u : ℂ → ℝ} (hu : Integrable fun y => u y * ψ y) : Integrable fun z => u (f z) * φ z := by
  have hd : ∀ z ∈ points V, DifferentiableAt ℂ f z := fun z hz => hf.diff.differentiableAt (V.isOpen.mem_nhds hz)
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume V.isOpen.measurableSet
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hf.inj fun y => u y * ψ y).1 hu.integrableOn
  have h3 : IntegrableOn (fun z => u (f z) * φ z) (points V) := by
    refine h2.congr_fun (fun z hz => ?_) V.isOpen.measurableSet
    simp only [smul_eq_mul]
    rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd z hz), ← hψ.val z hz]; ring
  exact h3.integrable_of_forall_notMem_eq_zero fun z hz => by rw [test_off φ hz, mul_zero]

/-- The potential of a test for a pulled-back kernel is integrable against the test. -/
theorem integrable_pull {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) {K : ℂ → ℂ → ℝ} (hK : Ker U K) (φ : Test V) :
    Integrable fun z => (∫ w, K (f z) (f w) * φ w) * φ z := by
  obtain ⟨ψ, hψ, -⟩ := exists_push hf.diff hf.inj hf.maps φ
  have h1 : Integrable fun y => potT K ψ y * ψ y := (integrable_potT hK ψ ψ).congr (Eventually.of_forall fun y => mul_comm _ _)
  refine (integrable_push hf hψ h1).congr (Eventually.of_forall fun z => ?_)
  simp only [potT]
  rw [hψ.integral hf.diff hf.inj hf.maps]

theorem pair_eq (K : ℂ → ℂ → ℝ) (φ : ℂ → ℝ) : pair K φ φ = ∫ z, (∫ w, K z w * φ w) * φ z := by
  unfold pair
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)

theorem locInt_kerC (c : ℂ) (S : Set ℂ) : LocallyIntegrableOn (kerC c) S :=
  (S05M6.locInt_log c S).neg.congr (Eventually.of_forall fun z => by simp [kerC, norm_sub_rev c z])

theorem one_sub_ne {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : 1 - x * star y ≠ 0 := by
  intro h
  have h1 : ‖x * star y‖ < 1 := by
    rw [norm_mul, norm_star]; nlinarith [norm_nonneg x, norm_nonneg y]
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

theorem locInt_kerD {c : ℂ} (hc : ‖c‖ < 1) : LocallyIntegrableOn (kerD c) (points dWin) := by
  have h1 : ContinuousOn (fun y : ℂ => Real.log ‖1 - c * star y‖) (points dWin) := by
    rw [pts]
    refine ContinuousOn.log (by fun_prop) fun y hy => norm_ne_zero_iff.2 (one_sub_ne hc (by simpa using hy))
  exact ((locInt_kerC c _).sub (h1.locallyIntegrableOn dWin.isOpen.measurableSet)).congr
    (Eventually.of_forall fun z => by simp [kerC, kerD])

/-! ## The two limits -/

section Limits

variable {a : PlaneRay} (ha : a.generated)
include ha

theorem tendsto_mean (γ w t : ℝ) {φ : Test dWin} (hφ : ∫ z, φ z = 0) :
    Tendsto (fun T => S07H.meanAt γ w a t T φ) atTop
      (𝓝 (∫ z, (Anc7.planeMean γ w (Anc7.rayChart a t z) + corr γ (Anc7.rayChart a t) z) * φ z)) := by
  have hKD : tsupport φ ⊆ ball 0 1 := pts ▸ φ.tsupport_subset
  have hpl : LocallyIntegrableOn (Anc7.planeMean γ w) (points ⊤) :=
    ((S05M6.locInt_log 0 (points ⊤)).smul (-(Q γ - w / (2 * γ)))).congr
      (Eventually.of_forall fun z => by simp [Anc7.planeMean])
  have hL := S03F4.integrable_mul_test (S05M6.locInt_pull γ (conf_chart ha t) hpl) φ
  set α := Q γ - w / (2 * γ) with hα
  set B := |2 / γ| * 2 + |(w + 2) / γ| * 2 + |α| + |Q γ|
  refine tendsto_of (C := B * ∫ z, |φ z|) fun ε hε hε2 => ?_
  filter_upwards [flow_logs ha t φ.hasCompactSupport.isCompact hKD hε] with T ⟨hT, h1, _⟩
  have hf : Integrable fun z => S07H.pulledMean γ w a t T z * φ z :=
    S03F4.integrable_mul_test (S05M6.locInt_pull γ (conf_flow ha hT)
      (S05M6.locInt_mean' .disk γ (w + 2) (Anc7.rayTip a T) (Anc7.rayForce a T))) φ
  have hc := int_close (c := (α - Q γ) * T) (ε := B * ε) hφ hf hL ?_
  · refine hc.trans (le_of_eq (by ring))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton (0 : ℂ)).measure_zero volume)] with z hz0 hz
  obtain ⟨g1, g2, g3⟩ := h1 z hz
  have g3 := g3 hz0
  have hcirc : ∀ x : ℝ, |Real.log ‖S07H.revFlow a t T z - cis x‖| ≤ 2 * ε := fun x => by
    refine abs_log_le ?_ hε2
    have := abs_norm_sub_norm_le (S07H.revFlow a t T z - cis x) (-cis x)
    rw [norm_neg, S03F1.norm_cis, sub_neg_eq_add, sub_add_cancel] at this
    exact this.trans g1
  have b1 := hcirc (a.w (-T))
  have b2 := hcirc (a.v (-T))
  have e : S07H.pulledMean γ w a t T z - (Anc7.planeMean γ w (Anc7.rayChart a t z) + corr γ (Anc7.rayChart a t) z) - (α - Q γ) * T =
      2 / γ * Real.log ‖S07H.revFlow a t T z - cis (a.w (-T))‖ - (w + 2) / γ * Real.log ‖S07H.revFlow a t T z - cis (a.v (-T))‖
      - α * (Real.log ‖S07H.revFlow a t T z‖ - Real.log ‖Anc7.rayChart a t z‖ + T)
      + Q γ * (Real.log ‖deriv (S07H.revFlow a t T) z‖ - Real.log ‖deriv (Anc7.rayChart a t) z‖ + T) := by
    simp only [S07H.pulledMean, Anc6.Frame.mean, Anc7.planeMean, corr, Anc7.rayTip, Anc7.rayForce, hα]
    ring
  rw [e]
  have m : ∀ {x y c : ℝ}, |y| ≤ c → |x * y| ≤ |x| * c := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have k1 := m (x := 2 / γ) b1
  have k2 := m (x := (w + 2) / γ) b2
  have k3 := m (x := α) g3
  have k4 := m (x := Q γ) g2
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add k1 k2)) k3)) k4).trans (le_of_eq (by simp only [B]; ring))

theorem tendsto_var (t : ℝ) {φ : Test dWin} (hφ : ∫ z, φ z = 0) :
    Tendsto (fun T => S07H.varAt a t T φ) atTop
      (𝓝 (pair (fun z z' => kerC (Anc7.rayChart a t z) (Anc7.rayChart a t z')) φ φ)) := by
  have hKD : tsupport φ ⊆ ball 0 1 := pts ▸ φ.tsupport_subset
  have hΦ := conf_chart ha t
  refine tendsto_of (C := 3 * (∫ z, |φ z|) * (∫ z, |φ z|)) fun ε hε hε2 => ?_
  filter_upwards [flow_logs ha t φ.hasCompactSupport.isCompact hKD hε] with T ⟨hT, h1, h2⟩
  have hG := conf_flow ha hT
  have hm := hG.maps
  rw [pts] at hm
  rw [S07H.varAt, pair_eq, pair_eq]
  have hc := int_close (c := 0) (ε := 3 * ε * ∫ z, |φ z|) hφ (integrable_pull hG ker_kerD φ) (integrable_pull hΦ (ker_kerC ⊤) φ) ?_
  · exact hc.trans (le_of_eq (by ring))
  refine Eventually.of_forall fun z hz => ?_
  rw [sub_zero]
  have hz1 : ‖S07H.revFlow a t T z‖ < 1 := by simpa using hm (hKD hz)
  refine int_close (c := T) hφ (S03F4.integrable_mul_test (S05M6.locInt_comp hG (locInt_kerD hz1)) φ)
    (S03F4.integrable_mul_test (S05M6.locInt_comp hΦ (locInt_kerC (Anc7.rayChart a t z) (points ⊤))) φ) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)] with w hw0 hw
  have g1 := h2 z hz w hw fun h => hw0 h.symm
  have g2 : |Real.log ‖1 - S07H.revFlow a t T z * star (S07H.revFlow a t T w)‖| ≤ 2 * ε := by
    refine abs_log_norm_le ?_ hε2
    rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_star]
    have a1 := (h1 z hz).1
    have a2 := (h1 w hw).1
    nlinarith [norm_nonneg (S07H.revFlow a t T z), norm_nonneg (S07H.revFlow a t T w)]
  rw [show kerD (S07H.revFlow a t T z) (S07H.revFlow a t T w) - kerC (Anc7.rayChart a t z) (Anc7.rayChart a t w) - T =
    -(Real.log ‖S07H.revFlow a t T z - S07H.revFlow a t T w‖ - Real.log ‖Anc7.rayChart a t z - Anc7.rayChart a t w‖ + T) -
      Real.log ‖1 - S07H.revFlow a t T z * star (S07H.revFlow a t T w)‖ by unfold kerD kerC; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]; linarith

end Limits

end MoT.S07I
