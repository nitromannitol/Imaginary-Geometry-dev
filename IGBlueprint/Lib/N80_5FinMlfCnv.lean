import IGBlueprint.Lib.N80_5FinMlfSrc

/-!
# Node 80.5, `MeanLimitF`: the convergence of the grounded means, in one deterministic statement

`ground_lim`: the outer window `U`, the plateau `ψ` and the harmonic function `m` are fixed. The exteriors `E n` exhaust `W`, and the harmonic functions
`f n` on `E n` converge to `f` uniformly on compact subsets of `W`. Then the grounded means (the cutoff mean and the Green potential of the source) converge on
every test in `W`. No probability, no bank lemma and no ray appear here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib LQGMetric N26_1Fin

variable {U : Window} {m ψ : ℂ → ℝ}

/-- The source on one domain. -/
def src (E : Window) (m ψ h : ℂ → ℝ) : ℂ → ℝ := (points E).indicator fun z => -negLap (ψ * (h - m)) z

/-- The grounded mean: cutoff mean and Green potential of the source, in the domain `U ∩ E`. -/
def groundMean (U E : Window) (m ψ h : ℂ → ℝ) (φ : Test U) : ℝ :=
  against (m + ψ * (h - m)) φ + greenCov (points (U ⊓ E)) (src E m ψ h) φ

theorem cutoff_smooth {E : Window} {h : ℂ → ℝ} (hψ : smooth ψ) (hψU : tsupport ψ ⊆ points U) (hm : Harmonic (points U) m)
    (hh : Harmonic (points E) h) {z : ℂ} (hz : z ∈ points E) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ * (h - m)) z := by
  by_cases hzU : z ∈ points U
  · exact hψ.contDiffAt.mul (((HarmonicAt.analyticAt (hh z hz)).contDiffAt).sub
      ((HarmonicAt.analyticAt (hm z hzU)).contDiffAt))
  · have h0 : ψ * (h - m) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hzU (hψU h)] with w hw
      show ψ w * _ = 0
      rw [hw]; exact zero_mul _
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem src_zero {E W : Window} (hEW : E ≤ W) {h : ℂ → ℝ} (hψU : tsupport ψ ⊆ points U) (hm : Harmonic (points U) m)
    (hh : Harmonic (points E) h) {N : Set ℂ} (hN : IsOpen N) (hN1 : EqOn ψ (fun _ => 1) N)
    {z : ℂ} (hz : z ∉ tsupport ψ ∩ points W ∩ Nᶜ) : src E m ψ h z = 0 := by
  unfold src
  by_cases hzE : z ∈ points E
  swap
  · exact indicator_of_notMem hzE _
  rw [indicator_of_mem hzE, neg_eq_zero]
  by_cases hzψ : z ∈ tsupport ψ
  · have hzN : z ∈ N := by
      by_contra hc
      exact hz ⟨⟨hzψ, hEW hzE⟩, hc⟩
    have h1 : ψ * (h - m) =ᶠ[𝓝 z] h - m := by
      filter_upwards [hN.mem_nhds hzN] with w hw
      show ψ w * _ = _
      rw [hN1 hw, one_mul]
    rw [N22_1Fin.negLap_congr h1]
    exact negLap_harmonic ((hh z hzE).sub (hm z (hψU hzψ)))
  · have h1 : ψ * (h - m) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzψ] with w hw
      show ψ w * _ = 0
      rw [hw]; exact zero_mul _
    rw [N22_1Fin.negLap_congr h1]
    exact negLap_harmonic (InnerProductSpace.harmonicAt_const 0)

/-- The source is a test of `U` once the domain contains the transition region of the plateau. -/
theorem src_test {E W : Window} (hEW : E ≤ W) {h : ℂ → ℝ} (hψ : smooth ψ) (hψU : tsupport ψ ⊆ points U)
    (hm : Harmonic (points U) m) (hh : Harmonic (points E) h) {N : Set ℂ} (hN : IsOpen N) (hN1 : EqOn ψ (fun _ => 1) N)
    (hK : IsCompact (tsupport ψ ∩ points W ∩ Nᶜ)) (hKE : tsupport ψ ∩ points W ∩ Nᶜ ⊆ points E) :
    ∃ S : Test U, (S : ℂ → ℝ) = src E m ψ h ∧ tsupport S ⊆ tsupport ψ ∩ points W ∩ Nᶜ := by
  have h0 : ∀ z ∉ tsupport ψ ∩ points W ∩ Nᶜ, src E m ψ h z = 0 := fun z hz => src_zero hEW hψU hm hh hN hN1 hz
  have hsup : tsupport (src E m ψ h) ⊆ tsupport ψ ∩ points W ∩ Nᶜ :=
    closure_minimal (Function.support_subset_iff'.2 h0) hK.isClosed
  refine ⟨⟨src E m ψ h, contDiff_iff_contDiffAt.2 fun z => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans fun z hz => hψU hz.1.1⟩, rfl, hsup⟩
  by_cases hz : z ∈ points E
  · refine (contDiffAt_negLap (cutoff_smooth hψ hψU hm hh hz)).neg.congr_of_eventuallyEq ?_
    filter_upwards [E.isOpen.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKE h)] with w hw
    exact h0 w hw

theorem cont_mul {O : Set ℂ} (hO : IsOpen O) {h : ℂ → ℝ} (hh : ContinuousOn h O) (φ : Test U) (hφ : tsupport φ ⊆ O) :
    Continuous fun z => h z * φ z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · exact (hh.continuousAt (hO.mem_nhds (hφ hz))).mul φ.continuous.continuousAt
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    rw [show φ w = 0 from hw, mul_zero]

theorem int_mul {O : Set ℂ} (hO : IsOpen O) {h : ℂ → ℝ} (hh : ContinuousOn h O) (φ : Test U) (hφ : tsupport φ ⊆ O) :
    Integrable fun z => h z * φ z :=
  (cont_mul hO hh φ hφ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem harm_cont {O : Set ℂ} {h : ℂ → ℝ} (hh : Harmonic O h) : ContinuousOn h O := fun z hz =>
  (hh z hz).1.continuousAt.continuousWithinAt

/-- Tested integrals of functions which converge uniformly on the support. -/
theorem tested_lim (φ : Test U) {h : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hh : ∀ᶠ n in atTop, Integrable fun z => h n z * φ z)
    (hg : Integrable fun z => g z * φ z) (hl : TendstoUniformlyOn h g atTop (tsupport φ)) :
    Tendsto (fun n => ∫ z, h n z * φ z) atTop (𝓝 (∫ z, g z * φ z)) := by
  have hφi : Integrable fun z => |φ z| := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
  set a := ∫ z, |φ z| with ha
  have ha0 : 0 ≤ a := integral_nonneg fun z => abs_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < ε / (a + 1) := by positivity
  filter_upwards [hh, Metric.tendstoUniformlyOn_iff.1 hl _ hδ] with n h1 h2
  rw [Real.dist_eq, ← integral_sub h1 hg]
  refine (abs_integral_le_integral_abs).trans_lt ?_
  calc ∫ z, |h n z * φ z - g z * φ z| ≤ ∫ z, ε / (a + 1) * |φ z| := by
        refine integral_mono (h1.sub hg).abs (hφi.const_mul _) fun z => ?_
        show |h n z * φ z - g z * φ z| ≤ _
        rw [← sub_mul, abs_mul]
        by_cases hz : z ∈ tsupport φ
        · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := h2 z hz
          rw [dist_comm, Real.dist_eq] at this
          exact this.le
        · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero, mul_zero, mul_zero]
    _ = ε / (a + 1) * a := by rw [integral_const_mul]
    _ < ε / (a + 1) * (a + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- **The convergence of the grounded means.** -/
theorem ground_lim (hU : ZBAdmissible U) (hm : Harmonic (points U) m) (hψ : smooth ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ points U) {N : Set ℂ} (hN : IsOpen N) (hN1 : EqOn ψ (fun _ => 1) N)
    {W : Window} (hK : IsCompact (tsupport ψ ∩ points W ∩ Nᶜ)) (E : ℕ → Window) (hE : ∀ n, E n ≤ W)
    (hex : ∀ C : Set ℂ, IsCompact C → C ⊆ points W → ∀ᶠ n in atTop, C ⊆ points (E n))
    {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hf : ∀ n, Harmonic (points (E n)) (f n)) (hg : Harmonic (points W) g)
    (hl : ∀ C : Set ℂ, IsCompact C → C ⊆ points W → TendstoUniformlyOn f g atTop C)
    (φ : Test U) (hφ : tsupport φ ⊆ points W) :
    Tendsto (fun n => groundMean U (E n) m ψ (f n) φ) atTop (𝓝 (groundMean U W m ψ g φ)) := by
  set K := tsupport ψ ∩ points W ∩ Nᶜ with hKd
  have hKW : K ⊆ points W := fun z hz => hz.1.2
  have hKU : K ⊆ points U := fun z hz => hψU hz.1.1
  have hφc : IsCompact (tsupport φ) := φ.hasCompactSupport
  refine Tendsto.add ?_ ?_
  · obtain ⟨b, hb⟩ := hψc.exists_bound_of_continuous hψ.continuous
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
    have hcut : ∀ {E : Window} {h : ℂ → ℝ}, Harmonic (points E) h → tsupport φ ⊆ points E →
        Integrable fun z => (m + ψ * (h - m)) z * φ z := fun {E h} hh hE =>
      int_mul (O := points U ∩ points E) (U.isOpen.inter E.isOpen)
        (((harm_cont hm).mono inter_subset_left).add (hψ.continuous.continuousOn.mul
          (((harm_cont hh).mono inter_subset_right).sub ((harm_cont hm).mono inter_subset_left)))) φ
        (subset_inter φ.tsupport_subset hE)
    refine tested_lim φ ?_ (hcut hg hφ) (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    · filter_upwards [hex _ hφc hφ] with n hn using hcut (hf n) hn
    · have hδ : 0 < ε / (b + 1) := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hl _ hφc hφ) _ hδ] with n hn z hz
      have h1 := hn z hz
      rw [Real.dist_eq] at h1 ⊢
      have e : (m + ψ * (g - m)) z - (m + ψ * (f n - m)) z = ψ z * (g z - f n z) := by
        show m z + ψ z * (g z - m z) - (m z + ψ z * (f n z - m z)) = _; ring
      rw [e, abs_mul]
      calc |ψ z| * |g z - f n z| ≤ b * (ε / (b + 1)) := mul_le_mul (hb z) h1.le (abs_nonneg _) hb0
        _ < (b + 1) * (ε / (b + 1)) := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε := mul_div_cancel₀ _ (by positivity)
  · obtain ⟨S, hS, -⟩ := src_test le_rfl hψ hψU hm hg hN hN1 hK hKW
    have hev := hex K hK hKW
    have hex1 : ∀ n, ∃ s : Test U, (∀ z ∉ K, s z = 0) ∧ (K ⊆ points (E n) → (s : ℂ → ℝ) = src (E n) m ψ (f n)) := fun n => by
      by_cases h : K ⊆ points (E n)
      · obtain ⟨s, hs, hs'⟩ := src_test (hE n) hψ hψU hm (hf n) hN hN1 hK h
        exact ⟨s, fun z hz => image_eq_zero_of_notMem_tsupport fun hc => hz (hs' hc), fun _ => hs⟩
      · exact ⟨(0 : ℝ) • S, fun z _ => zero_mul _, fun hc => absurd hc h⟩
    choose s hs0 hs using hex1
    have hlim : TendstoUniformlyOn (fun n => (s n : ℂ → ℝ)) S atTop K := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      have h1 := source_small hψ hψc W.isOpen hK hKW (fun n => f n - g)
        (fun C hC hCW => by
          filter_upwards [hex C hC hCW] with n hn z hz
          exact (hf n z (hn hz)).sub (hg z (hCW hz)))
        (fun C hC hCW δ hδ => by
          filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hl C hC hCW) δ hδ] with n hn z hz
          have := hn z hz
          rw [dist_comm, Real.dist_eq] at this
          exact this.le) (half_pos hε)
      filter_upwards [h1, hev] with n h2 h3 z hz
      have h4 := h2 z hz
      have hzE := h3 hz
      have a1 := cutoff_smooth hψ hψU hm (hf n) hzE
      have a2 := cutoff_smooth hψ hψU hm hg (hKW hz)
      have two : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
      have h5 := negLap_add_smul (a1.of_le two) (a2.of_le two) (-1)
      have e : (fun w => (ψ * (f n - m)) w + -1 * (ψ * (g - m)) w) = ψ * (f n - g) := funext fun w => by
        show ψ w * (f n w - m w) + -1 * (ψ w * (g w - m w)) = ψ w * (f n w - g w); ring
      rw [e] at h5
      rw [hS, hs n h3, Real.dist_eq]
      unfold src
      rw [indicator_of_mem (hKW hz), indicator_of_mem hzE]
      have e2 : -negLap (ψ * (g - m)) z - -negLap (ψ * (f n - m)) z = negLap (ψ * (f n - g)) z := by rw [h5]; ring
      rw [e2]
      exact h4.trans_lt (half_lt_self hε)
    have h6 := green_lim (A := U ⊓ W) hU inf_le_left (fun n => U ⊓ E n) (fun n => inf_le_inf_left U (hE n))
      (fun C hC hCA => by
        filter_upwards [hex C hC fun z hz => (hCA hz).2] with n hn z hz
        exact ⟨(hCA hz).1, hn hz⟩) hK hKU s S φ
      (fun n z hz => by rw [hs0 n z hz, hS, src_zero le_rfl hψU hm hg hN hN1 hz]) hlim
    rw [hS] at h6
    refine h6.congr' ?_
    filter_upwards [hev] with n hn
    rw [hs n hn]

end IGBlueprint.Lib.N80_5FinMlf
