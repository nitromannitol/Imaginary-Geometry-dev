import IGBlueprint.Lib.N11_1FinGate
import IGBlueprint.Lib.N4_1CorrA

/-! # Node 11.1: the representative in a rectangle -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open QuantumZipper QuantumZipper.K3
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

variable {A : Set ℝ} {h : ℝ} {F : ℂ → ℂ} {D V : Set ℂ}

theorem ofReal_sq_le (a b : ℝ) :
    ENNReal.ofReal (a ^ 2) ≤ 2 * ENNReal.ofReal (b ^ 2) + 2 * ENNReal.ofReal ((b - a) ^ 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * b - a)])

namespace Gated

variable (H : Gated A h F D)
include H

theorem limit (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hV : IsOpen V) (hVD : V ⊆ D)
    {e : GradSpace D} {g : ℂ → ℝ} (hg : Rep D V e g) {f : ℕ → ℂ → ℝ}
    (hf : ∀ n, f n ∈ zeroSpace D) (hfe : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e))
    {C : Set ℂ} (hC : IsCompact C) (hCA : C ⊆ box A 0 h) (hCV : MapsTo F C V) :
    Tendsto (fun n => ∫⁻ z in C, ENNReal.ofReal ((pull A h F (f n) z - g (F z)) ^ 2)) atTop
      (𝓝 0) := by
  have hFc : ContinuousOn F C := H.diff.continuousOn.mono hCA
  obtain ⟨r, hr⟩ := (hC.image_of_continuousOn hFc).isBounded.subset_ball 0
  have h1 := local_limit hD hDH hV hVD hg hf hfe r
  have hconf := H.conf H.isOpen subset_rfl
  have hdc : ContinuousOn (fun z => ‖deriv F z‖ ^ 2) C :=
    (((H.diff.deriv H.isOpen).continuousOn.mono hCA).norm).pow 2
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ C, c ≤ ‖deriv F z‖ ^ 2 := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => absurd hz (by simp)⟩
    · obtain ⟨z, hz, hzm⟩ := hC.exists_isMinOn hne hdc
      exact ⟨_, by have := hconf.deriv_ne z (hCA hz); positivity, hzm⟩
  have h2 : ∀ n, ∫⁻ z in C, ENNReal.ofReal ((pull A h F (f n) z - g (F z)) ^ 2) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ w in V ∩ Metric.ball 0 r, ENNReal.ofReal ((f n w - g w) ^ 2) := by
    intro n
    have h3 : ∫⁻ w in F '' C, ENNReal.ofReal ((f n w - g w) ^ 2) ≤
        ∫⁻ w in V ∩ Metric.ball 0 r, ENNReal.ofReal ((f n w - g w) ^ 2) :=
      lintegral_mono_set (subset_inter hCV.image_subset hr)
    refine le_trans ?_ (mul_le_mul_right h3 _)
    rw [lintegral_comp_holo H.isOpen H.diff H.inj hconf.deriv_ne hC.measurableSet hCA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hC.measurableSet fun z hz => ?_
    rw [pull_eq (hCA hz), ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le)]
    have h4 : 1 ≤ c⁻¹ * ‖deriv F z‖ ^ 2 := by
      rw [← mul_inv_cancel₀ hc0.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left (hc z hz) (inv_nonneg.2 hc0.le)
    calc _ = 1 * ENNReal.ofReal ((f n (F z) - g (F z)) ^ 2) := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h4
  have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c⁻¹) h1 (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) h2

theorem harm {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g V) :
    InnerProductSpace.HarmonicOnNhd (fun z => g (F z)) {z | z ∈ box A 0 h ∧ F z ∈ V} :=
  fun _ hz => N4_1.harmonicAt_comp (hg _ hz.2) (H.diff.analyticAt (H.isOpen.mem_nhds hz.1))

/-- One value of the representative, from square means of the approximating functions. -/
theorem point {K : ℝ} (hK : ∀ (O : Set ℂ) (g : ℂ → ℝ), IsOpen O →
      InnerProductSpace.HarmonicOnNhd g O → ∀ (x : ℂ) (δ : ℝ), 0 < δ → Metric.closedBall x δ ⊆ O →
      ENNReal.ofReal (g x ^ 2) ≤ ENNReal.ofReal (K / δ ^ 2) *
        ∫⁻ z in Metric.closedBall x δ, ENNReal.ofReal (g z ^ 2))
    (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hV : IsOpen V) (hVD : V ⊆ D)
    {e : GradSpace D} {g : ℂ → ℝ} (hg : Rep D V e g) {f : ℕ → ℂ → ℝ}
    (hf : ∀ n, f n ∈ zeroSpace D) (hfe : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e))
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : Metric.closedBall z δ ⊆ box A 0 h)
    (hBV : MapsTo F (Metric.closedBall z δ) V) {S : ℝ≥0∞}
    (hS : ∀ᶠ n in atTop, ∫⁻ w in Metric.closedBall z δ,
      ENNReal.ofReal (pull A h F (f n) w ^ 2) ≤ S) :
    ENNReal.ofReal (g (F z) ^ 2) ≤ ENNReal.ofReal (K / δ ^ 2) * (2 * S) := by
  have hO : IsOpen {z | z ∈ box A 0 h ∧ F z ∈ V} :=
    H.diff.continuousOn.isOpen_inter_preimage H.isOpen hV
  refine (hK _ _ hO (H.harm hg.1) z δ hδ fun w hw => ⟨hB hw, hBV hw⟩).trans ?_
  refine mul_le_mul_right ?_ _
  have h1 := H.limit hD hDH hV hVD hg hf hfe (isCompact_closedBall z δ) hB hBV
  have h2 : Tendsto (fun n => 2 * S + 2 * ∫⁻ w in Metric.closedBall z δ,
      ENNReal.ofReal ((pull A h F (f n) w - g (F w)) ^ 2)) atTop (𝓝 (2 * S + 2 * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h1 (Or.inr (by simp)))
  rw [mul_zero, add_zero] at h2
  refine ge_of_tendsto h2 (hS.mono fun n hn => ?_)
  have hm : Measurable (pull A h F (f n)) := H.measurable_pull (hf n).1.continuous
  calc ∫⁻ w in Metric.closedBall z δ, ENNReal.ofReal (g (F w) ^ 2)
      ≤ ∫⁻ w in Metric.closedBall z δ, (2 * ENNReal.ofReal (pull A h F (f n) w ^ 2) +
          2 * ENNReal.ofReal ((pull A h F (f n) w - g (F w)) ^ 2)) :=
        lintegral_mono fun w => ofReal_sq_le _ _
    _ = 2 * (∫⁻ w in Metric.closedBall z δ, ENNReal.ofReal (pull A h F (f n) w ^ 2)) +
          2 * ∫⁻ w in Metric.closedBall z δ, ENNReal.ofReal ((pull A h F (f n) w - g (F w)) ^ 2) := by
        rw [lintegral_add_left ((hm.pow_const 2).ennreal_ofReal.const_mul 2),
          lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    _ ≤ _ := by gcongr

theorem mono {B : Set ℝ} (hB : IsOpen B) (hBA : B ⊆ A) : Gated B h F D where
  openA := hB
  pos := H.pos
  diff := H.diff.mono (box_mono hBA 0 h)
  inj := H.inj.mono (box_mono hBA 0 h)
  maps := H.maps.mono_left (box_mono hBA 0 h)
  rail := fun p hp hr K hK hKc =>
    (H.rail p (hBA hp) hr K hK hKc).filter_mono (nhdsWithin_mono _ (box_mono hBA 0 h))

/-- The energy in the box is at most the energy. -/
theorem energy_le {f : ℂ → ℝ} (hf : f ∈ zeroSpace D) {s : Set ℂ} (hsA : s ⊆ box A 0 h) :
    ∫⁻ z in s, ENNReal.ofReal (‖fderiv ℝ (pull A h F f) z‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * energyC f) := by
  refine (lintegral_mono_set hsA).trans ?_
  rw [H.energy_image hf H.isOpen subset_rfl, ← lintegral_energy hf]
  exact setLIntegral_le_lintegral _ _

end Gated

theorem energy_ev {e : GradSpace D} {f : ℕ → ℂ → ℝ} (hf : ∀ n, f n ∈ zeroSpace D)
    (hfe : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, energyC (f n) ≤ ‖e‖ ^ 2 + η := by
  have h1 := (hfe.norm.pow 2).eventually (gt_mem_nhds (lt_add_of_pos_right (‖e‖ ^ 2) hη))
  refine h1.mono fun n hn => ?_
  rw [← norm_gradFeat_sq_eq_energyC (hf n)]
  exact hn.le

/-- The disk around a point which touches the nearer side, up to a factor two. -/
theorem ball_box {z : ℂ} {δ p q : ℝ} (hp : p < z.im - δ) (hq : z.im + δ < q) {B : Set ℝ}
    (hB : Icc (z.re - δ) (z.re + δ) ⊆ B) : Metric.closedBall z δ ⊆ box B p q := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h1 := (Complex.abs_re_le_norm (w - z)).trans hw
  have h2 := (Complex.abs_im_le_norm (w - z)).trans hw
  rw [Complex.sub_re, abs_le] at h1
  rw [Complex.sub_im, abs_le] at h2
  exact ⟨hB ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

/-- **The uniform bound** of the representative in a rectangle of height one. -/
theorem exists_unif : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (A : Set ℝ) (F : ℂ → ℂ) (D V : Set ℂ), Gated A 1 F D →
    IsOpen D → D ⊆ QuantumZipper.H → IsOpen V → V ⊆ D → MapsTo F (box A 0 1) V →
    ∀ e ∈ Perp D V, ∀ g, Rep D V e g → ∀ z ∈ box A 0 1,
      Icc (z.re - 1 / 10) (z.re + 1 / 10) ⊆ A → g (F z) ^ 2 ≤ K₁ * ‖e‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_mean
  refine ⟨K * 200 * (2 * Real.pi), by positivity, fun A F D V H hD hDH hV hVD hFV e he g hg z hz hzA => ?_⟩
  obtain ⟨f, hf, hfe⟩ := exists_seq hD he.1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (K * 200 * (2 * Real.pi)) with hη
  have hη0 : 0 < η := by positivity
  -- one disk
  have key : ∀ (δ s : ℝ), 0 < δ → s ^ 2 / δ ^ 2 ≤ 100 → 0 ≤ s → δ ≤ 1 / 10 → ∀ p q : ℝ, 0 ≤ p →
      q ≤ 1 → q - p = s → (p = 0 ∨ q = 1) → p < z.im - δ → z.im + δ < q →
      g (F z) ^ 2 ≤ K * 200 * (2 * Real.pi) * ‖e‖ ^ 2 + ε := by
    intro δ s hδ hs hs0 hδ1 p q hp hq hpq hpq' h1 h2
    set B : Set ℝ := Icc (z.re - δ) (z.re + δ)
    have hBA : B ⊆ A := (Icc_subset_Icc (by linarith) (by linarith)).trans hzA
    have hbb : Metric.closedBall z δ ⊆ box B p q := ball_box h1 h2 subset_rfl
    have hbA : box B p q ⊆ box A 0 1 := fun w hw =>
      ⟨hBA hw.1, hp.trans_lt hw.2.1, hw.2.2.trans_le hq⟩
    have hS : ∀ᶠ n in atTop, ∫⁻ w in Metric.closedBall z δ,
        ENNReal.ofReal (pull A 1 F (f n) w ^ 2) ≤
          ENNReal.ofReal (s ^ 2 * (2 * Real.pi * (‖e‖ ^ 2 + η))) := by
      refine (energy_ev hf hfe hη0).mono fun n hn => ?_
      refine (lintegral_mono_set hbb).trans ((H.box_sq (hf n) measurableSet_Icc hBA
        (by linarith) hpq').trans ?_)
      rw [hpq, ENNReal.ofReal_mul (sq_nonneg s)]
      refine mul_le_mul_right ((H.energy_le (hf n) hbA).trans (ENNReal.ofReal_le_ofReal ?_)) _
      gcongr
    have h3 := H.point hK hD hDH hV hVD hg hf hfe hδ (hbb.trans hbA)
      (hFV.mono_left (hbb.trans hbA)) hS
    have h30 : ∀ t : ℝ, 2 * ENNReal.ofReal t = ENNReal.ofReal (2 * t) := fun t => by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [h30, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine h3.trans ?_
    have h4 : K / δ ^ 2 * (2 * (s ^ 2 * (2 * Real.pi * (‖e‖ ^ 2 + η)))) =
        s ^ 2 / δ ^ 2 * (K * 2 * (2 * Real.pi) * (‖e‖ ^ 2 + η)) := by ring
    have h5 : K * 200 * (2 * Real.pi) * ‖e‖ ^ 2 + ε =
        100 * (K * 2 * (2 * Real.pi) * (‖e‖ ^ 2 + η)) := by
      rw [hη]; field_simp; norm_num
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  obtain ⟨hz1, hz2, hz3⟩ := hz
  by_cases c1 : z.im / 2 ≤ 1 / 10
  · exact key (z.im / 2) (3 / 2 * z.im + z.im / 4) (by linarith) (by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg z.im]) (by linarith) c1 0
      (3 / 2 * z.im + z.im / 4) le_rfl (by linarith) (by ring) (Or.inl rfl) (by linarith) (by linarith)
  by_cases c2 : (1 - z.im) / 2 ≤ 1 / 10
  · exact key ((1 - z.im) / 2) (7 / 4 * (1 - z.im)) (by linarith) (by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg (1 - z.im)]) (by linarith) c2
      (1 - 7 / 4 * (1 - z.im)) 1 (by linarith) le_rfl (by ring) (Or.inr rfl) (by linarith)
      (by linarith)
  · push Not at c1 c2
    exact key (1 / 10) 1 (by norm_num) (by norm_num) zero_le_one le_rfl 0 1 le_rfl le_rfl
      (by norm_num) (Or.inl rfl) (by linarith) (by linarith)

end IGBlueprint.Lib.N11_1FinCov
