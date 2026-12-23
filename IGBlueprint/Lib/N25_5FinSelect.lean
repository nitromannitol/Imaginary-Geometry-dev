import IGBlueprint.Lib.N25_5FinChart
import IGBlueprint.Lib.N25_5FinDense

/-! Measurable choice, from the countable list, of an ambient test which reads through a random bank
chart as a prescribed test of the half disk, up to a small uniform error (Lib for node 25.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N25_5Fin

open N25_5BankRectangle N25_5BankPairing

/-- The modulus of the derivative, read from countably many values. -/
def absDer (F : ℂ → ℂ) (w : ℂ) : ℝ :=
  limsup (fun k : ℕ => ‖((k:ℂ) + 1) * (F (w + ((k:ℂ) + 1)⁻¹) - F w)‖) atTop

theorem measurable_ev (w : ℂ) : Measurable fun F : ℂ → ℂ => F w := measurable_pi_apply w

theorem measurable_absDer (w : ℂ) : Measurable fun F : ℂ → ℂ => absDer F w := by
  have h : ∀ k : ℕ, Measurable fun F : ℂ → ℂ => ‖((k:ℂ) + 1) * (F (w + ((k:ℂ) + 1)⁻¹) - F w)‖ :=
    fun k => measurable_norm.comp (((measurable_ev (w + ((k:ℂ) + 1)⁻¹)).sub (measurable_ev w)).const_mul ((k:ℂ) + 1))
  exact Measurable.limsup h

theorem absDer_eq {F : ℂ → ℂ} {w : ℂ} (h : DifferentiableAt ℂ F w) : absDer F w = ‖deriv F w‖ := by
  refine Tendsto.limsup_eq (Tendsto.norm ?_)
  have h1 : Tendsto (fun k : ℕ => ((k:ℂ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      simpa only [one_div] using this
    · exact inv_ne_zero (Nat.cast_add_one_ne_zero k)
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h.hasDerivAt).comp h1
  refine h2.congr fun k => ?_
  simp only [comp_apply, inv_inv, smul_eq_mul]

section Good

variable {U : Window}

/-- The countable form of `the support of φ is in F(K) and its density is ε-near τ on K`. -/
def Good (C₀ K₀ : Set ℂ) (φ τ : ℂ → ℝ) (ε : ℝ) (F : ℂ → ℂ) : Prop :=
  (∀ c ∈ C₀, ∀ n : ℕ, ∃ w ∈ K₀, ‖F w - c‖ < 1 / ((n:ℝ) + 1)) ∧
    ∀ w ∈ K₀, |absDer F w ^ 2 * φ (F w) - τ w| ≤ ε

theorem measurableSet_good {C₀ K₀ : Set ℂ} (hC : C₀.Countable) (hK : K₀.Countable) {φ τ : ℂ → ℝ}
    (hφ : Continuous φ) (ε : ℝ) : MeasurableSet {F : ℂ → ℂ | Good C₀ K₀ φ τ ε F} := by
  refine MeasurableSet.inter ?_ ?_
  · have e : {F : ℂ → ℂ | ∀ c ∈ C₀, ∀ n : ℕ, ∃ w ∈ K₀, ‖F w - c‖ < 1 / ((n:ℝ) + 1)} =
        ⋂ c ∈ C₀, ⋂ n : ℕ, ⋃ w ∈ K₀, {F : ℂ → ℂ | ‖F w - c‖ < 1 / ((n:ℝ) + 1)} := by
      ext F; simp
    show MeasurableSet {F : ℂ → ℂ | ∀ c ∈ C₀, ∀ n : ℕ, ∃ w ∈ K₀, ‖F w - c‖ < 1 / ((n:ℝ) + 1)}
    rw [e]
    refine MeasurableSet.biInter hC fun c _ => MeasurableSet.iInter fun n =>
      MeasurableSet.biUnion hK fun w _ => ?_
    have h : Measurable fun F : ℂ → ℂ => ‖F w - c‖ := measurable_norm.comp ((measurable_ev w).sub_const c)
    exact measurableSet_lt h measurable_const
  · have e : {F : ℂ → ℂ | ∀ w ∈ K₀, |absDer F w ^ 2 * φ (F w) - τ w| ≤ ε} =
        ⋂ w ∈ K₀, {F : ℂ → ℂ | |absDer F w ^ 2 * φ (F w) - τ w| ≤ ε} := by
      ext F; simp
    show MeasurableSet {F : ℂ → ℂ | ∀ w ∈ K₀, |absDer F w ^ 2 * φ (F w) - τ w| ≤ ε}
    rw [e]
    refine MeasurableSet.biInter hK fun w _ => ?_
    have h : Measurable fun F : ℂ → ℂ => absDer F w ^ 2 * φ (F w) - τ w :=
      (((measurable_absDer w).pow_const 2).mul (hφ.measurable.comp (measurable_ev w))).sub_const _
    exact measurableSet_le (measurable_norm.comp h) measurable_const

variable {D : Set ℂ} {r : ℝ} {F : ℂ → ℂ}

theorem continuousOn_pull (hF : bankChart D r F) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    ContinuousOn (pull F φ) (halfDisk r) :=
  (((hF.2.1.deriv (isOpen_hd r)).continuousOn.norm).pow 2).mul
    (hφ.comp_continuousOn hF.2.1.continuousOn)

/-- For a bank chart the countable form gives the full form. -/
theorem of_good (hF : bankChart D r F) {K C₀ K₀ : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ halfDisk r)
    (hK₀ : K₀ ⊆ K) (hKc : K ⊆ closure K₀) {φ τ : ℂ → ℝ} (hφ : Continuous φ) (hτ : Continuous τ)
    (hCc : tsupport φ ⊆ closure C₀) {ε : ℝ} (h : Good C₀ K₀ φ τ ε F) :
    tsupport φ ⊆ F '' K ∧ ∀ w ∈ K, |pull F φ w - τ w| ≤ ε := by
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn (hF.2.1.continuousOn.mono hKr)
  refine ⟨hCc.trans (closure_minimal (fun c hc => ?_) hFK.isClosed), ?_⟩
  · rw [← hFK.isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨w, hw, hwc⟩ := h.1 c hc n
    exact ⟨F w, mem_image_of_mem F (hK₀ hw), by rw [dist_comm, dist_eq_norm]; exact hwc.trans hn⟩
  · have hcont : ContinuousOn (fun w => |pull F φ w - τ w|) K :=
      (((continuousOn_pull hF hφ).mono hKr).sub hτ.continuousOn).abs
    have hcl : IsClosed (K ∩ (fun w => |pull F φ w - τ w|) ⁻¹' Iic ε) :=
      hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
    have hsub : K₀ ⊆ K ∩ (fun w => |pull F φ w - τ w|) ⁻¹' Iic ε := fun w hw => by
      refine ⟨hK₀ hw, ?_⟩
      have := h.2 w hw
      rwa [absDer_eq (hF.2.1.differentiableAt ((isOpen_hd r).mem_nhds (hKr (hK₀ hw))))] at this
    exact fun w hw => (closure_minimal hsub hcl (hKc hw)).2

/-- For a bank chart the full form gives the countable form. -/
theorem good_of (hF : bankChart D r F) {K C₀ K₀ : Set ℂ} (hKr : K ⊆ halfDisk r)
    (hK₀ : K₀ ⊆ K) (hKc : K ⊆ closure K₀) {φ τ : ℂ → ℝ} (hC₀ : C₀ ⊆ tsupport φ) {ε : ℝ}
    (h1 : tsupport φ ⊆ F '' K) (h2 : ∀ w ∈ K, |pull F φ w - τ w| ≤ ε) : Good C₀ K₀ φ τ ε F := by
  refine ⟨fun c hc n => ?_, fun w hw => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := h1 (hC₀ hc)
    have hcv : ContinuousAt F v :=
      (hF.2.1.differentiableAt ((isOpen_hd r).mem_nhds (hKr hv))).continuousAt
    obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hcv (1 / ((n:ℝ) + 1)) (by positivity)
    obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.1 (hKc hv) δ hδ
    refine ⟨w, hw, ?_⟩
    rw [← dist_eq_norm]
    exact hδF (by rwa [dist_comm])
  · rw [absDer_eq (hF.2.1.differentiableAt ((isOpen_hd r).mem_nhds (hKr (hK₀ hw))))]
    exact h2 w (hK₀ hw)

/-- The list contains a good test for every bank chart. -/
theorem exists_near (hDU : D ⊆ points U) (hF : bankChart D r F) {φ : ℕ → Test U}
    (hφ : ∀ O : Set ℂ, IsOpen O → O ⊆ points U →
      ∀ Φ : ℂ → ℝ, smooth Φ → HasCompactSupport Φ → tsupport Φ ⊆ O → ∀ ε : ℝ, 0 < ε →
        ∃ i, tsupport (φ i) ⊆ O ∧ ∀ z, |φ i z - Φ z| < ε)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ halfDisk r) {τ : ℂ → ℝ} (hτ : smooth τ)
    (hτc : HasCompactSupport τ) (hτK : tsupport τ ⊆ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, tsupport (φ i) ⊆ F '' K ∧ ∀ w ∈ K, |pull F (φ i) w - τ w| ≤ ε := by
  let T : Test (hCap r) := ⟨τ, hτ, hτc, by
    rw [coe_hCap]; exact hτK.trans (interior_subset.trans hKr)⟩
  let Φ := confPushTest (bankBijection hF) T
  have hΦ : ∀ w ∈ halfDisk r, pull F Φ w = τ w := fun w hw => by
    have h := Reversal.confPushTest_inverse_eq_confPullFun (bankBijection hF) Φ
    rw [Reversal.confPushTest_inverse_left (bankBijection hF) T] at h
    have h2 := congrFun h w
    rw [SmallGammaGeodesics.CC.confPullFun_of_mem (by rwa [coe_hCap])] at h2
    exact h2.symm
  have hFc : ContinuousOn F (halfDisk r) := hF.2.1.continuousOn
  have hs : tsupport Φ ⊆ F '' interior K := by
    have hcomp : IsCompact (F '' tsupport τ) :=
      hτc.isCompact.image_of_continuousOn (hFc.mono (hτK.trans (interior_subset.trans hKr)))
    refine (closure_minimal (fun z hz => ?_) hcomp.isClosed).trans (image_mono hτK)
    have hzV : z ∈ F '' halfDisk r := Φ.tsupport_subset (subset_tsupport _ hz)
    obtain ⟨w, hw, rfl⟩ := hzV
    refine mem_image_of_mem F (subset_tsupport _ fun h0 => hz ?_)
    have := hΦ w hw
    rw [h0, pull] at this
    refine (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 ?_))
    exact QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_hd r) hF.2.1 hF.2.2.1 hw
  have hO : IsOpen (F '' interior K) := QuantumZipper.CA.isOpen_image_of_injOn (isOpen_hd r) hF.2.1
    hF.2.2.1 isOpen_interior (interior_subset.trans hKr)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn
    (f := fun w => ‖deriv F w‖ ^ 2) ((((hF.2.1.deriv (isOpen_hd r)).continuousOn.norm).pow 2).mono hKr)
  have hL1 : 0 < |L| + 1 := by positivity
  obtain ⟨i, hi, hi2⟩ := hφ _ hO ((image_mono (interior_subset.trans hKr)).trans
    ((image_subset_iff.2 hF.2.2.2.1).trans hDU)) Φ Φ.contDiff Φ.hasCompactSupport hs
    (ε / (|L| + 1)) (by positivity)
  refine ⟨i, hi.trans (image_mono interior_subset), fun w hw => ?_⟩
  rw [← hΦ w (hKr hw), pull, pull, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖deriv F w‖ ^ 2 ≤ |L| + 1 := by
    have := hL w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at this
    linarith [le_abs_self L]
  calc ‖deriv F w‖ ^ 2 * |φ i (F w) - Φ (F w)| ≤ (|L| + 1) * (ε / (|L| + 1)) :=
        mul_le_mul h1 (hi2 _).le (abs_nonneg _) hL1.le
    _ = ε := by field_simp

end Good

/-- **Measurable choice.** -/
theorem exists_select {U : Window} {φ : ℕ → Test U}
    (hφ : ∀ O : Set ℂ, IsOpen O → O ⊆ points U →
      ∀ Φ : ℂ → ℝ, smooth Φ → HasCompactSupport Φ → tsupport Φ ⊆ O → ∀ ε : ℝ, 0 < ε →
        ∃ i, tsupport (φ i) ⊆ O ∧ ∀ z, |φ i z - Φ z| < ε)
    {r : ℝ} {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ halfDisk r) {τ : ℂ → ℝ} (hτ : smooth τ)
    (hτc : HasCompactSupport τ) (hτK : tsupport τ ⊆ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : (ℂ → ℂ) → ℕ, Measurable J ∧ ∀ (F : ℂ → ℂ) (D : Set ℂ), D ⊆ points U → bankChart D r F →
      tsupport (φ (J F)) ⊆ F '' K ∧ ∀ w ∈ K, |pull F (φ (J F)) w - τ w| ≤ ε := by
  classical
  obtain ⟨K₀, hK₀, hK₀c, hKcl⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  choose C₀ hC₀ hC₀c hCcl using fun i =>
    (TopologicalSpace.IsSeparable.of_separableSpace (tsupport (φ i))).exists_countable_dense_subset
  let p : (ℂ → ℂ) → ℕ → Prop := fun F i =>
    Good (C₀ i) K₀ (φ i) τ ε F ∨ ∀ j, ¬ Good (C₀ j) K₀ (φ j) τ ε F
  have hp : ∀ F, ∃ i, p F i := fun F => by
    by_cases h : ∃ i, Good (C₀ i) K₀ (φ i) τ ε F
    · exact h.imp fun i hi => Or.inl hi
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  have hm : ∀ i, MeasurableSet {F : ℂ → ℂ | Good (C₀ i) K₀ (φ i) τ ε F} := fun i =>
    measurableSet_good (hC₀c i) hK₀c (φ i).continuous ε
  refine ⟨fun F => Nat.find (hp F), measurable_find hp fun i => ?_, fun F D hD hF => ?_⟩
  · refine (hm i).union ?_
    have e : {F : ℂ → ℂ | ∀ j, ¬ Good (C₀ j) K₀ (φ j) τ ε F} =
        ⋂ j, {F : ℂ → ℂ | Good (C₀ j) K₀ (φ j) τ ε F}ᶜ := by
      ext F; simp
    show MeasurableSet {F : ℂ → ℂ | ∀ j, ¬ Good (C₀ j) K₀ (φ j) τ ε F}
    rw [e]
    exact MeasurableSet.iInter fun j => (hm j).compl
  · obtain ⟨i, hi1, hi2⟩ := exists_near hD hF hφ hK hKr hτ hτc hτK hε
    have hg : Good (C₀ i) K₀ (φ i) τ ε F := good_of hF hKr hK₀ hKcl (hC₀ i) hi1 hi2
    rcases Nat.find_spec (hp F) with h | h
    · exact of_good hF hK hKr hK₀ hKcl (φ _).continuous hτ.continuous (hCcl _) h
    · exact absurd hg (h i)

end IGBlueprint.Lib.N25_5Fin
