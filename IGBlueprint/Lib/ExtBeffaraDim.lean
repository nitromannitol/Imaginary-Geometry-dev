import IGBlueprint.Lib.ExtBeffaraRestart
import IGBlueprint.Lib.N4_7Sharp
import InteractingSLE.Foundations.SLE.All

/-!
# Beffara's theorem: the dimension of the SLE trace
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lower bound with one exponent, for a good version.** -/
theorem dimH_ge_good {κ r : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hr0 : 0 < r) (hr : r < 1 / 2)
    (ha : 1 < rsLam κ r) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (rsLam κ r) ≤ dimH (sleTrace κ B ω '' Ici 0) := by
  obtain ⟨δ, Λ, hp⟩ := exists_par hκ hκ8 hr0 hr
  obtain ⟨c, L, p, hc, hL, hp0, hO⟩ := hp.often
  have h1 := ae_exists_often (P := P) hp0 (fun hB hBc hBm hB0 => hO hB hBc hBm hB0) hB hBc hBm hB0
  have h2 : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ e > (0 : ℝ),
      ContinuousOn (sleTrace κ (shiftB B (2 * k : ℕ)) ω) (Ici 0) ∧
      ∀ N : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) N, ∀ y ∈ Ioc (0 : ℝ) 1,
        ‖fwdMapInv (drive κ (shiftB B (2 * k : ℕ)) ω) t (y * Complex.I) -
          sleTrace κ (shiftB B (2 * k : ℕ)) ω t‖ ≤ C * y ^ e := by
    rw [ae_all_iff]
    intro k
    obtain ⟨e, he, h⟩ := ae_sleTrace_good (isBrownianReal_shift_indep hB κ (2 * k : ℕ)).1 hκ hκ8
    filter_upwards [h] with ω hω
    exact ⟨e, he, hω.2.1, hω.2.2⟩
  filter_upwards [h1, h2] with ω ⟨k, hk⟩ hgood
  obtain ⟨e, he, hcont, hrate⟩ := hgood k
  obtain ⟨C, hC⟩ := hrate 2
  set τ : ℝ≥0 := ((2 * k : ℕ) : ℝ≥0) with hτ
  have hW := continuous_drive_path (κ := κ) (hBc ω)
  have hW0 : drive κ B ω 0 = 0 := drive_zero (hB0 ω)
  have hV := continuous_drive_path (κ := κ) (shiftB_cont hBc τ ω)
  have hV0 : drive κ (shiftB B τ) ω 0 = 0 := drive_zero (shiftB_zero τ ω)
  have hrate2 : ∀ t ∈ Icc (1 : ℝ) 2, ∀ y ∈ Ioc (0 : ℝ) 1,
      ‖fwdMapInv (drive κ (shiftB B τ) ω) t (y * Complex.I) - sleTrace κ (shiftB B τ) ω t‖ ≤
        C * y ^ e := fun t ht => hC t ⟨by linarith [ht.1], by simpa using ht.2⟩
  have hdim := hp.dimH_ge hc hL hV hV0
    (hcont.mono fun t ht => (zero_le_one.trans ht.1 : (0 : ℝ) ≤ t)) he hrate2 hk
  refine dimH_transfer hW hW0 (s := τ) τ.2 (fun u hu => ?_) (by simpa using ha) hdim
  have ht := tendsto_of_rate he (hrate2 u hu)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (fwdMapInv_congr (continuous_shiftDrive hW _) (shiftDrive_zero _ _) hV hV0
    (by linarith [hu.1]) (drive_shiftB_eqOn κ B τ ω u) (mulI_mem hy)).symm

/-- **Lower bound for `κ < 8`.** -/
theorem dimH_ge {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (1 + κ / 8) ≤ dimH (sleTrace κ B ω '' Ici 0) := by
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := exists_good_version0 hB
  set ρ : ℕ → ℝ := fun n => 1 / 2 - 1 / ((n : ℝ) + 1) with hρ
  have hρt : Tendsto ρ atTop (𝓝 (1 / 2)) := by
    simpa [hρ] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hlamc : Continuous fun r => rsLam κ r := by unfold rsLam; fun_prop
  have hlam : Tendsto (fun n => rsLam κ (ρ n)) atTop (𝓝 (1 + κ / 8)) := by
    have h := (hlamc.tendsto (1 / 2)).comp hρt
    have e : rsLam κ (1 / 2) = 1 + κ / 8 := by unfold rsLam; ring
    rwa [e] at h
  have hev : ∀ᶠ n in atTop, 0 < ρ n ∧ 1 < rsLam κ (ρ n) :=
    (hρt.eventually (Ioi_mem_nhds (by norm_num))).and
      (hlam.eventually (Ioi_mem_nhds (by linarith)))
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < ρ n ∧ 1 < rsLam κ (ρ n) →
      ENNReal.ofReal (rsLam κ (ρ n)) ≤ dimH (sleTrace κ G ω '' Ici 0) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 < ρ n ∧ 1 < rsLam κ (ρ n)
    · have hr : ρ n < 1 / 2 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [hρ]; simp only; linarith
      filter_upwards [dimH_ge_good hκ hκ8 hn.1 hr hn.2 hG hGc hGm hG0] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hn
  filter_upwards [hall, hae] with ω hω heq
  have e : sleTrace κ B ω = sleTrace κ G ω := by
    have : drive κ B ω = drive κ G ω := by
      funext t; simp only [drive]; rw [heq]
    unfold sleTrace; rw [this]
  rw [e]
  exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlam)
    (hev.mono fun n hn => hω n hn)

/-- **Upper bound for `κ < 8`.** -/
theorem dimH_le {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH (sleTrace κ B ω '' Ici 0) ≤ ENNReal.ofReal (1 + κ / 8) := by
  obtain ⟨e, he, h⟩ := ae_sleTrace_good hB hκ hκ8
  filter_upwards [h, N4_7Dim.trace_dimension hκ hκ8 P B hB, hB.cont, hB.eval_zero_ae_eq_zero]
    with ω hω hdim hc h0
  have hW := continuous_drive_path (κ := κ) hc
  have hW0 : drive κ B ω 0 = 0 := drive_zero h0
  have hsub : sleTrace κ B ω '' Ici 0 ⊆
      (sleTrace κ B ω '' Ici 0 ∩ H) ∪ {z : ℂ | z.im = 0} := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨C, hC⟩ := hω.2.2 N
    have h1 := mem_Hbar_of_tendsto hW hW0 ht (tendsto_of_rate he (hC t ⟨ht, hN⟩))
    rcases h1.eq_or_lt with h2 | h2
    · exact Or.inr h2.symm
    · exact Or.inl ⟨⟨t, ht, rfl⟩, h2⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union]
  refine max_le hdim (dimH_real_line_le.trans ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Beffara's theorem**: the SLE trace has Hausdorff dimension `min(2, 1 + κ/8)`. -/
theorem dimH_trace {κ : ℝ} (hκ : 0 < κ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH (sleTrace κ B ω '' Ici 0) = ENNReal.ofReal (min 2 (1 + κ / 8)) := by
  rcases lt_or_ge κ 8 with hκ8 | hκ8
  · filter_upwards [dimH_ge hκ hκ8 hB, dimH_le hκ hκ8 hB] with ω h1 h2
    rw [min_eq_right (by linarith)]
    exact le_antisymm h2 h1
  · filter_upwards [InteractingSLE.ae_sleTrace_image_eq_Hbar_of_eight_le hB hκ8] with ω h
    have hi : Hbar ∈ 𝓝 Complex.I :=
      mem_of_superset (isOpen_H.mem_nhds (show 0 < Complex.I.im by simp))
        fun z hz => (show 0 < z.im from hz).le
    rw [h, min_eq_left (by linarith), Real.dimH_of_mem_nhds hi, Complex.finrank_real_complex]
    simp

end IGBlueprint.Lib.ExtBeffara
