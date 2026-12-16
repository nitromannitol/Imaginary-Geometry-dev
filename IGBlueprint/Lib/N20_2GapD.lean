import IGBlueprint.Lib.N20_2GapC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force: Markov's inequality for `e^{-ν A} h(X)`

* `LbHyp.measure_n_le`: at a fixed localization (`ℓ`, `n`);
* `LbHyp.measure_sup_ge_le`: before the first collision, on `[0, T]`;
* `LbHyp.ae_bdd`: hence `e^{-ν A} h(X)` is almost surely bounded on `[0, T]` before the first
  collision. -/

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

variable {h h1 h2 : ℝ → ℝ}

/-- The hypotheses on the observable. -/
structure ObsHyp (κ m e ν C₀ : ℝ) (h h1 h2 : ℝ → ℝ) : Prop where
  hC : ContDiffOn ℝ 3 h (Ioo 0 (2 * π))
  hd1 : ∀ y ∈ Ioo 0 (2 * π), HasDerivAt h (h1 y) y
  hd2 : ∀ y ∈ Ioo 0 (2 * π), HasDerivAt h1 (h2 y) y
  hh0 : ∀ y ∈ Ioo 0 (2 * π), 0 ≤ h y
  hν : 0 ≤ ν
  hC₀ : 0 ≤ C₀
  hgen : ∀ y ∈ Ioo 0 (2 * π), h1 y * (κ * Real.cot (y / 2) - m) +
    e ^ 2 / 2 * h2 y - ν * (1 / (2 * Real.sin (y / 2) ^ 2)) * h y ≤ C₀

omit hH in
theorem J_nonneg {ν J : ℝ} {T : ℝ≥0} (hJ : ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) :
    0 ≤ J :=
  le_trans (intervalIntegral.integral_nonneg T.coe_nonneg fun u _ => (Real.exp_pos _).le) hJ

/-- The integrated generator is at most `C₀ J`. -/
theorem integral_gen_le {ν C₀ J : ℝ} (hO : ObsHyp κ m e ν C₀ h h1 h2) {ℓ n y : ℝ}
    (hℓ : ℓ ∈ Ioc 0 π) (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n) {T : ℝ≥0}
    (hJ : ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) (ω : Ω) :
    ∫ u in (0 : ℝ)..(sigA ν ℓ n y h X B G T ω : ℝ),
      Ito.itoGen (ΦA ν e h) (ΛA e x ℓ X B G u.toNNReal ω, B u.toNNReal ω)
        (lamA κ m ℓ X G u ω) ≤ C₀ * J := by
  have hJ0 := J_nonneg hJ
  have hCJ : 0 ≤ C₀ * J := mul_nonneg hO.hC₀ hJ0
  by_cases hω : ω ∈ G
  · set σ := sigA ν ℓ n y h X B G T ω with hσ
    have hσT : (σ : ℝ) ≤ T := NNReal.coe_le_coe.2 (sigA_le ν ℓ n y T ω)
    have hcont : Continuous fun u : ℝ => C₀ * Real.exp (-(ν * u / 2)) := by fun_prop
    have hmono : ∫ u in (0 : ℝ)..(σ : ℝ), C₀ * Real.exp (-(ν * u / 2)) ≤ C₀ * J := by
      rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hJ) hO.hC₀
      exact intervalIntegral.integral_mono_interval le_rfl σ.coe_nonneg hσT
        (ae_of_all _ fun u => (Real.exp_pos _).le)
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(ν * u / 2))).intervalIntegrable _ _)
    by_cases hint : IntervalIntegrable (fun u : ℝ => Ito.itoGen (ΦA ν e h)
        (ΛA e x ℓ X B G u.toNNReal ω, B u.toNNReal ω) (lamA κ m ℓ X G u ω)) volume 0 σ
    · refine le_trans (intervalIntegral.integral_mono_on σ.coe_nonneg hint
        (hcont.intervalIntegrable _ _) fun u hu => ?_) hmono
      exact hH.itoGen_le hO.hC hO.hd1 hO.hd2 hO.hν hO.hC₀ hO.hgen hℓ hxℓ hy hn hω hu
    · rw [intervalIntegral.integral_undef hint]; exact hCJ
  · rw [sigA_zero_of_not hω, NNReal.coe_zero, intervalIntegral.integral_same]; exact hCJ

theorem MA_zero {ν ℓ n y : ℝ} (T : ℝ≥0) (ω : Ω) :
    MA κ m e x ν ℓ n y h X B G T 0 ω = h x := by
  have hm : min 0 (sigA ν ℓ n y h X B G T ω) = 0 := min_eq_left zero_le
  simp only [MA, hm, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero]
  by_cases hω : ω ∈ G
  · simp only [ΛA, hω, if_true, ΦA, hH.X_zero' hω, hH.hB0, mul_zero, sub_zero, add_zero,
      Acl, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul]
  · simp only [ΛA, hω, if_false, ΦA, hH.hB0, mul_zero, add_zero, neg_zero, Real.exp_zero,
      one_mul]

/-- The value of the observable at the localizing time. -/
theorem ΦA_sig {ν ℓ n y : ℝ} (hh : ContinuousOn h (Ioo 0 (2 * π))) (hℓ : ℓ ∈ Ioc 0 π)
    (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n) (T : ℝ≥0) {ω : Ω} (hω : ω ∈ G) :
    ΦA ν e h (ΛA e x ℓ X B G (sigA ν ℓ n y h X B G T ω) ω, B (sigA ν ℓ n y h X B G T ω) ω) =
      Real.exp (-(ν * Acl (Lv ℓ) X (sigA ν ℓ n y h X B G T ω) ω)) *
        h (X (sigA ν ℓ n y h X B G T ω) ω) := by
  simp only [ΦA, ΛA, hω, if_true, sub_add_cancel]

/-- **Markov's inequality at a fixed localization.** -/
theorem measure_n_le [IsProbabilityMeasure P] {ν C₀ J : ℝ} (hO : ObsHyp κ m e ν C₀ h h1 h2)
    {ℓ : ℝ} (hℓ : ℓ ∈ Ioc 0 π) (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) {y : ℝ} (hy : h x ≤ y)
    (hy0 : 0 < y) (T : ℝ≥0) (hJ : ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) (n : ℕ) :
    P {ω | ω ∈ G ∧ (∀ t ≤ T, |B t ω| < n ∧ Ic X t ω < n) ∧ ∃ t ≤ T,
      (∀ u ≤ t, X u ω ∈ Ioo ℓ (2 * π - ℓ)) ∧ y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ≤
      ENNReal.ofReal ((h x + C₀ * J) / y) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hh := hO.hC.continuousOn
  have hM := hH.martingale_MA (κ := κ) (m := m) hO.hC (ν := ν) hℓ hxℓ hy hn T
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have e0 : (fun ω => MA κ m e x ν ℓ n y h X B G T 0 ω) = fun _ => h x :=
    funext fun ω => hH.MA_zero T ω
  rw [e0, integral_const, probReal_univ, one_smul] at hint
  set g := fun ω => MA κ m e x ν ℓ n y h X B G T T ω + C₀ * J with hg
  have hσT : ∀ ω, min T (sigA ν ℓ n y h X B G T ω) = sigA ν ℓ n y h X B G T ω :=
    fun ω => min_eq_right (sigA_le ν ℓ n y T ω)
  -- the observable at the localizing time is nonnegative
  have hΦ0 : ∀ ω, 0 ≤ ΦA ν e h (ΛA e x ℓ X B G (sigA ν ℓ n y h X B G T ω) ω,
      B (sigA ν ℓ n y h X B G T ω) ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [hH.ΦA_sig hh hℓ hxℓ hy hn T hω]
      have hXI := (hH.phiA_le hh (ν := ν) hℓ hxℓ hy hn (T := T) hω le_rfl).2.2.1
      exact mul_nonneg (Real.exp_pos _).le (hO.hh0 _
        ⟨by linarith [hXI.1, hℓ.1], by linarith [hXI.2, hℓ.1]⟩)
    · simp only [sigA_zero_of_not hω, ΦA, ΛA, hω, if_false, hH.hB0, mul_zero, add_zero,
        neg_zero, Real.exp_zero, one_mul]
      exact hO.hh0 x ⟨by linarith [hxℓ.1, hℓ.1], by linarith [hxℓ.2, hℓ.1]⟩
  have hlow : ∀ ω, ΦA ν e h (ΛA e x ℓ X B G (sigA ν ℓ n y h X B G T ω) ω,
      B (sigA ν ℓ n y h X B G T ω) ω) ≤ g ω := by
    intro ω
    have := hH.integral_gen_le hO hℓ hxℓ hy hn hJ ω
    simp only [hg, MA, hσT ω]
    linarith
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => (hΦ0 ω).trans (hlow ω)
  have hgi : Integrable g P := (hM.integrable T).add (integrable_const _)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg0) hgi y
  have hgint : ∫ ω, g ω ∂P = h x + C₀ * J := by
    simp only [hg]
    rw [integral_add (hM.integrable T) (integrable_const _), ← hint, integral_const,
      probReal_univ, one_smul]
  rw [hgint] at hmk
  have hsub : {ω | ω ∈ G ∧ (∀ t ≤ T, |B t ω| < n ∧ Ic X t ω < n) ∧ ∃ t ≤ T,
      (∀ u ≤ t, X u ω ∈ Ioo ℓ (2 * π - ℓ)) ∧
        y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ⊆ {ω | y ≤ g ω} := by
    rintro ω ⟨hω, hBI, t, htT, hXt, hyt⟩
    -- the level is reached at `t`
    have hAt : Acl (Lv ℓ) X t ω = Atr X t ω := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le t.coe_nonneg] at hu
      have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
      have := hXt _ hut
      exact clk_eq hℓ ⟨this.1.le, this.2.le⟩
    have hXt' := hXt t le_rfl
    have hφt : 0 ≤ phiA ν ℓ n y h X B G t ω := by
      simp only [phiA, if_pos hω, hAt, clampI_of_mem ⟨hXt'.1.le, hXt'.2.le⟩, le_max_iff]
      right; right; linarith
    have hc := hH.continuous_phiA hh (ν := ν) (n := n) (y := y) hℓ ω
    set σ := sigA ν ℓ n y h X B G T ω with hσdef
    have hσeq : σ = hittingBtwn (phiA ν ℓ n y h X B G) (Ici 0) 0 T ω := by
      simp only [hσdef, sigA, if_pos hω]
    have hφσ : 0 ≤ phiA ν ℓ n y h X B G σ ω := by
      rw [hσeq]; exact nonneg_at_hitting hc htT hφt
    have hσt : σ ≤ t := by
      rw [hσeq]; exact hittingBtwn_le_of_mem zero_le htT hφt
    obtain ⟨hB1, hI1⟩ := hBI σ (hσt.trans htT)
    have hX1 := hXt σ hσt
    simp only [phiA, if_pos hω, clampI_of_mem ⟨hX1.1.le, hX1.2.le⟩, le_max_iff] at hφσ
    have hΦy : y ≤ ΦA ν e h (ΛA e x ℓ X B G σ ω, B σ ω) := by
      rw [hσdef, hH.ΦA_sig hh hℓ hxℓ hy hn T hω, ← hσdef]
      rcases hφσ with (h1 | h1) | (h1 | h1) | h1
      · linarith
      · linarith
      · linarith [hX1.1]
      · linarith [hX1.2]
      · linarith
    exact hΦy.trans (hlow ω)
  have hreal : P.real {ω | ω ∈ G ∧ (∀ t ≤ T, |B t ω| < n ∧ Ic X t ω < n) ∧ ∃ t ≤ T,
      (∀ u ≤ t, X u ω ∈ Ioo ℓ (2 * π - ℓ)) ∧
        y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ≤ (h x + C₀ * J) / y := by
    have h1 := measureReal_mono hsub (measure_ne_top P _)
    rw [le_div_iff₀ hy0]
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

end IGBlueprint.Lib.LbHit.LbHyp
