import IGBlueprint.Lib.ExtZhanMono

/-! # The maximal inequality -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The running supremum over all times. -/
def supr (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ⨆ t : ℝ≥0, ENNReal.ofReal (Z t ω)

theorem measurable_supr {Z : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) : Measurable (supr Z) := by
  refine measurable_of_Ioi fun a => ?_
  have e : supr Z ⁻¹' Ioi a = ⋃ n : ℕ, {ω | a < ENNReal.ofReal (Z (TopologicalSpace.denseSeq ℝ≥0 n) ω)} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, supr, lt_iSup_iff, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      have ho : IsOpen {t | a < ENNReal.ofReal (Z t ω)} :=
        isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp (hc ω))
      obtain ⟨y, hy, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _ ho ⟨t, ht⟩
      exact ⟨n, hy⟩
    · rintro ⟨n, hn⟩; exact ⟨_, hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_lt measurable_const (hm _).ennreal_ofReal

/-- The supermartingale property at bounded stopping times. -/
def SM (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ) (a : ℝ) : Prop :=
  ∀ (T : ℝ≥0) (τ : Ω → ℝ≥0), (IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, τ ω ≤ T) →
    ∫⁻ ω, ENNReal.ofReal (Z (τ ω) ω) ∂P ≤ ENNReal.ofReal a

theorem weak_max {Z : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable[𝓕 t] (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ t ω, 0 ≤ Z t ω) {a : ℝ} (hE : SM P 𝓕 Z a)
    {l : ℝ} (hl : 0 < l) :
    P {ω | ENNReal.ofReal l < supr Z ω} ≤ ENNReal.ofReal a / ENNReal.ofReal l := by
  have hl0 : ENNReal.ofReal l ≠ 0 := by simpa using hl
  have e : {ω | ENNReal.ofReal l < supr Z ω} = ⋃ n : ℕ, {ω | ∃ t : ℝ≥0, t ≤ n ∧ l < Z t ω} := by
    ext ω
    simp only [mem_ofPred_eq, supr, lt_iSup_iff, mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, t, hn, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).1 ht⟩
    · rintro ⟨n, t, _, ht⟩
      exact ⟨t, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).2 ht⟩
  have hmono : Monotone fun n : ℕ => {ω | ∃ t : ℝ≥0, t ≤ n ∧ l < Z t ω} := by
    rintro n k hnk ω ⟨t, ht, h⟩
    exact ⟨t, ht.trans (by exact_mod_cast hnk), h⟩
  rw [e, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => Z t ω / l
  have hYm : ∀ t, Measurable[𝓕 t] (Y t) := fun t => (hm t).div_const l
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω => (hc ω).div_const l
  have h1 := hE n (Semimart.hitTime Y n) (Semimart.isStoppingTime_hitTime hYm hYc n)
    (Semimart.hitTime_le Y n)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ h1
  have hZτ : Measurable fun ω => Z (Semimart.hitTime Y n ω) ω := by
    have h2 := (Semimart.stronglyAdapted_stop (f := Z) (fun s => (hm s).stronglyMeasurable) hc
      (Semimart.isStoppingTime_hitTime hYm hYc n) n).measurable.mono (𝓕.le n) le_rfl
    have h3 : ∀ ω, min (n : ℝ≥0) (Semimart.hitTime Y n ω) = Semimart.hitTime Y n ω := fun ω =>
      min_eq_right (Semimart.hitTime_le Y n ω)
    simpa only [h3] using h2
  refine le_trans (mul_le_mul_right (measure_mono ?_) _)
    (mul_meas_ge_le_lintegral₀ hZτ.ennreal_ofReal.aemeasurable (ENNReal.ofReal l))
  rintro ω ⟨t, ht, hlt⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : MathFin.exitTime Y 1 ω ≤ (n : ℝ≥0) := by
    refine (MathFin.exitTime_le_iff hYc 1 n ω).2 ⟨t, ⟨bot_le, ht⟩, ?_⟩
    have : (1 : ℝ) ≤ |Y t ω| := by
      refine le_trans ?_ (le_abs_self _)
      exact (one_le_div hl).2 hlt.le
    exact_mod_cast this
  have h3 := Semimart.coe_hitTime Y n ω
  rw [min_eq_left h2] at h3
  obtain ⟨r, hr, hr1⟩ := (MathFin.exitTime_le_iff hYc 1 _ ω).1 h3.symm.le
  rcases hr.2.eq_or_lt with rfl | hrs
  · have h4 : (1 : ℝ) ≤ |Y (Semimart.hitTime Y n ω) ω| := by exact_mod_cast hr1
    rw [abs_of_nonneg (div_nonneg (h0 _ _) hl.le)] at h4
    exact (one_le_div hl).1 h4
  · have h4 := Semimart.abs_lt_of_lt_hitTime hYc hrs
    have h5 : (1 : ℝ) ≤ |Y r ω| := by exact_mod_cast hr1
    linarith

/-- The constant of the maximal inequality with exponent `θ < 1`. -/
def maxC (θ : ℝ) : ℝ≥0∞ := 1 + ∑' n : ℕ, ENNReal.ofReal (2 * (2 : ℝ) ^ θ * ((2 : ℝ) ^ (θ - 1)) ^ n)

theorem maxC_ne_top {θ : ℝ} (h1 : θ < 1) : maxC θ ≠ ⊤ := by
  unfold maxC
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
  have hr : (2 : ℝ) ^ (θ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hs : Summable fun n : ℕ => 2 * (2 : ℝ) ^ θ * ((2 : ℝ) ^ (θ - 1)) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  exact hs.tsum_ofReal_ne_top

/-- **Maximal inequality in `L^θ`, `θ < 1`.** -/
theorem max_rpow [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable[𝓕 t] (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ t ω, 0 ≤ Z t ω) {a : ℝ} (ha : 0 < a)
    (hE : SM P 𝓕 Z a) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ ω, supr Z ω ^ θ ∂P ≤ maxC θ * ENNReal.ofReal (a ^ θ) := by
  have hSm : Measurable (supr Z) := measurable_supr (fun t => (hm t).mono (𝓕.le t) le_rfl) hc
  let A : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal ((2 : ℝ) ^ n * a / 2) < supr Z ω}
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt measurable_const hSm
  let b : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * a) ^ θ)
  have hpt : ∀ ω, supr Z ω ^ θ ≤ ENNReal.ofReal (a ^ θ) + ∑' n, (A n).indicator (fun _ => b n) ω := by
    intro ω
    have hrp : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (c ^ θ) = ENNReal.ofReal c ^ θ := fun c hc =>
      (ENNReal.ofReal_rpow_of_nonneg hc hθ.le).symm
    by_cases h1 : supr Z ω ≤ ENNReal.ofReal a
    · refine le_add_right ?_
      rw [hrp a ha.le]
      exact ENNReal.rpow_le_rpow h1 hθ.le
    push Not at h1
    refine le_add_left ?_
    by_cases htop : supr Z ω = ⊤
    · have h2 : ∀ n, (A n).indicator (fun _ => b n) ω = b n := fun n =>
        indicator_of_mem (by simp only [A, mem_ofPred_eq, htop]; exact ENNReal.ofReal_lt_top) _
      simp only [h2, htop, ENNReal.top_rpow_of_pos hθ]
      have h3 : (∑' _ : ℕ, b 0) = ⊤ := by
        refine ENNReal.tsum_const_eq_top_of_ne_zero ?_
        simp only [b, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        positivity
      rw [← h3]
      refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
      refine Real.rpow_le_rpow (by positivity) ?_ hθ.le
      gcongr <;> simp
    · have h2 : a < (supr Z ω).toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).2 h1
        rwa [ENNReal.toReal_ofReal ha.le] at this
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := (supr Z ω).toReal / a) (y := 2)
        ((one_le_div ha).2 h2.le) one_lt_two
      rw [le_div_iff₀ ha] at hn1
      rw [div_lt_iff₀ ha] at hn2
      have hA : ω ∈ A n := by
        simp only [A, mem_ofPred_eq]
        refine (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).2 ?_
        have : 0 < (2 : ℝ) ^ n * a := by positivity
        linarith
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [indicator_of_mem hA]
      simp only [b]
      rw [hrp _ (by positivity)]
      refine ENNReal.rpow_le_rpow ?_ hθ.le
      exact (ENNReal.le_ofReal_iff_toReal_le htop (by positivity)).2 hn2.le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (measurable_const.indicator (hAm n)).aemeasurable, maxC, add_mul, one_mul,
    ENNReal.tsum_mul_right.symm]
  gcongr with n
  rw [lintegral_indicator_const (hAm n)]
  have hln : 0 < (2 : ℝ) ^ n * a / 2 := by positivity
  refine (mul_le_mul_right (weak_max hm hc h0 hE hln) _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos hln, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e1 : ((2 : ℝ) ^ (n + 1) * a) ^ θ = ((2 : ℝ) ^ θ) ^ n * 2 ^ θ * a ^ θ := by
    rw [Real.mul_rpow (by positivity) ha.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    push_cast; ring_nf
  have e2 : ((2 : ℝ) ^ (θ - 1)) = 2 ^ θ / 2 := by rw [Real.rpow_sub_one (by norm_num)]
  rw [e1, e2, div_pow]
  field_simp

end IGBlueprint.Lib.ExtZhan
