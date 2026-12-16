import IGBlueprint.Lib.N20_2GapB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force: the supermartingale bound for `e^{-ν A} h(X)`

* `LbHyp.martingale_MA`: the localized observable minus its integrated generator is a
  martingale (Leo's `Ito.martingale_itoLocalized`);
* `LbHyp.measure_n_le`: Markov's inequality at a fixed localization;
* `LbHyp.measure_sup_ge_le`: removing the localization,
  `P(G, ∃ t ≤ T before the first collision, y ≤ e^{-ν A_t} h(X_t)) ≤ (h(x) + C₀ J)/y`;
* `LbHyp.ae_bdd`, `LbHyp.ae_bdd_all`: hence `e^{-ν A} h(X)` is almost surely bounded before the
  first collision, on `[0, T]`, and on `[0, ∞)` when the bound `J` is uniform in `T`. -/

namespace IGBlueprint.Lib.N20_2

open InteractingSLE IGBlueprint.Lib.LbHit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The stopped observable minus its integrated generator. -/
def MA (κ m e x ν ℓ n y : ℝ) (h : ℝ → ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (T : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ΦA ν e h (ΛA e x ℓ X B G (min t (sigA ν ℓ n y h X B G T ω)) ω,
      B (min t (sigA ν ℓ n y h X B G T ω)) ω) -
    ∫ u in (0 : ℝ)..(min t (sigA ν ℓ n y h X B G T ω) : ℝ≥0),
      Ito.itoGen (ΦA ν e h) (ΛA e x ℓ X B G u.toNNReal ω, B u.toNNReal ω) (lamA κ m ℓ X G u ω)

end IGBlueprint.Lib.N20_2

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

theorem Acl_nonneg {L : ℝ} (hL : 0 ≤ L) (t : ℝ≥0) (ω : Ω) : 0 ≤ Acl L X t ω :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun u _ => clk_nonneg hL _

theorem Acl_le {L : ℝ} (hL : 0 ≤ L) (t : ℝ≥0) (ω : Ω) : Acl L X t ω ≤ L * t := by
  have := intervalIntegral.integral_mono_on t.coe_nonneg (hH.intervalIntegrable_clk hL ω t)
    (intervalIntegrable_const (c := L)) fun u _ => clk_le L (X u.toNNReal ω)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  unfold Acl; linarith

variable {h : ℝ → ℝ}

/-- Before the localizing time the clock is at least half the time. -/
theorem half_le_Acl (hh : ContinuousOn h (Ioo 0 (2 * π))) {ν ℓ n y : ℝ} (hℓ : ℓ ∈ Ioc 0 π)
    (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n) {T : ℝ≥0} {ω : Ω}
    (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ sigA ν ℓ n y h X B G T ω) :
    (t : ℝ) / 2 ≤ Acl (Lv ℓ) X t ω := by
  have := intervalIntegral.integral_mono_on t.coe_nonneg (intervalIntegrable_const (c := 1 / 2))
    (hH.intervalIntegrable_clk (Lv_nonneg ℓ) ω t) fun u hu => by
      have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
      exact half_le_clk hℓ (hH.phiA_le hh hℓ hxℓ hy hn hω (hut.trans ht)).2.2.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  unfold Acl; linarith

/-- **The localized martingale.** -/
theorem martingale_MA (hC : ContDiffOn ℝ 3 h (Ioo 0 (2 * π))) {ν ℓ n y : ℝ}
    (hℓ : ℓ ∈ Ioc 0 π) (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n) (T : ℝ≥0) :
    Martingale (MA κ m e x ν ℓ n y h X B G T) 𝓗 P := by
  have hh := hC.continuousOn
  have hσ := hH.isStoppingTime_sigA hh (ν := ν) (n := n) (y := y) hℓ T
  have hΛm : ∀ t, Measurable[𝓗 t] (ΛA e x ℓ X B G t) := fun t => by
    have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ hH.hG
    exact Measurable.ite hGt
      (((hH.hXm t).sub (measurable_const.mul (hH.hB.2.1 t))).prodMk
        (hH.measurable_Acl (Lv ℓ) t)) measurable_const
  have hΛc : ∀ ω, Continuous (ΛA e x ℓ X B G · ω) := fun ω => by
    by_cases hω : ω ∈ G
    · simp only [ΛA, hω, if_true]
      exact ((hH.hXc ω).sub (continuous_const.mul (hH.hBc ω))).prodMk
        (hH.continuous_Acl (Lv_nonneg ℓ) ω)
    · simp only [ΛA, hω, if_false]
      exact continuous_const
  have hpi := Real.pi_pos
  have hU : IsOpen {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Ioo 0 (2 * π)} :=
    isOpen_Ioo.preimage (by fun_prop)
  refine Ito.martingale_itoLocalized (E := ℝ × ℝ) hH.hB hH.hBc hU (contDiffOn_ΦA hC)
    (isCompact_KA e n T ℓ) (KA_subset hℓ.1) hσ (Λ := ΛA e x ℓ X B G) (lam := lamA κ m ℓ X G)
    (Kb := κ * n + (|m| + Lv ℓ) * T)
    (fun t => ChartIto.measurable_stopped hΛm hΛc hσ t)
    (fun ω => hH.intervalIntegrable_lamA ω _ (NNReal.coe_nonneg _)) (fun ω t ht => ?_)
    (fun ω => ?_) (fun ω t ht => ?_)
  · by_cases hω : ω ∈ G
    · exact hH.ΛA_eq hω t
    · have ht0 : t = 0 := le_antisymm (ht.trans (sigA_zero_of_not hω).le) zero_le
      subst ht0
      simp
  · have hσT := sigA_le (h := h) (X := X) (B := B) (G := G) ν ℓ n y T ω
    have hL := Lv_nonneg ℓ
    have hKb0 : 0 ≤ κ * n + (|m| + Lv ℓ) * T :=
      add_nonneg (mul_nonneg hH.hκ hn) (mul_nonneg (by positivity) T.coe_nonneg)
    by_cases hω : ω ∈ G
    · have hσ0 := (sigA ν ℓ n y h X B G T ω).coe_nonneg
      have hc := hH.intervalIntegrable_cot hω _ hσ0
      have hb := intervalIntegral.integral_mono_on hσ0
        ((hH.intervalIntegrable_lamA (κ := κ) (m := m) (ℓ := ℓ) ω _ hσ0).norm)
        ((hc.abs.const_mul κ).add intervalIntegrable_const)
        (fun u _ => hH.norm_lamA_le (ω := ω) u)
      rw [intervalIntegral.integral_add (hc.abs.const_mul κ) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at hb
      have hI := (hH.phiA_le hh (ν := ν) hℓ hxℓ hy hn (T := T) hω le_rfl).2.1
      have hI' : ∫ u in (0 : ℝ)..(sigA ν ℓ n y h X B G T ω : ℝ),
          |Real.cot (X u.toNNReal ω / 2)| ≤ n := hI
      have h1 := mul_le_mul_of_nonneg_left hI' hH.hκ
      have h2 : ((sigA ν ℓ n y h X B G T ω : ℝ≥0) : ℝ) * (|m| + Lv ℓ) ≤ (|m| + Lv ℓ) * T := by
        have : ((sigA ν ℓ n y h X B G T ω : ℝ≥0) : ℝ) ≤ T := hσT
        nlinarith [abs_nonneg m]
      linarith
    · simp only [lamA, hω, if_false, norm_zero, intervalIntegral.integral_zero]
      exact hKb0
  · by_cases hω : ω ∈ G
    · obtain ⟨hBn, -, hXI, -⟩ := hH.phiA_le hh hℓ hxℓ hy hn hω ht
      have hX := hH.hXI ω t
      have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 (ht.trans (sigA_le ν ℓ n y T ω))
      simp only [ΛA, hω, if_true]
      refine ⟨?_, ?_, hBn, ?_⟩
      · calc |X t ω - e * B t ω| ≤ |X t ω| + |e * B t ω| := abs_sub _ _
          _ ≤ 2 * π + |e| * n := by
            rw [abs_mul, abs_of_nonneg hX.1]
            have := mul_le_mul_of_nonneg_left hBn (abs_nonneg e)
            linarith [hX.2]
      · rw [abs_of_nonneg (hH.Acl_nonneg (Lv_nonneg ℓ) t ω)]
        exact (hH.Acl_le (Lv_nonneg ℓ) t ω).trans
          (mul_le_mul_of_nonneg_left htT (Lv_nonneg ℓ))
      · show X t ω - e * B t ω + e * B t ω ∈ Icc ℓ (2 * π - ℓ)
        rw [sub_add_cancel]; exact hXI
    · have ht0 : t = 0 := le_antisymm (ht.trans (sigA_zero_of_not hω).le) zero_le
      subst ht0
      simp only [ΛA, hω, if_false, hH.hB0]
      have hL := Lv_nonneg ℓ
      refine ⟨?_, by simp; positivity, by simp [hn], by simpa using hxℓ⟩
      show |x| ≤ 2 * π + |e| * n
      rw [abs_of_nonneg hH.hx.1]
      have := mul_nonneg (abs_nonneg e) hn
      linarith [hH.hx.2]

/-- **The generator bound before the localizing time.** -/
theorem itoGen_le (hC : ContDiffOn ℝ 3 h (Ioo 0 (2 * π))) {h1 h2 : ℝ → ℝ}
    (hd1 : ∀ y ∈ Ioo 0 (2 * π), HasDerivAt h (h1 y) y)
    (hd2 : ∀ y ∈ Ioo 0 (2 * π), HasDerivAt h1 (h2 y) y) {ν C₀ : ℝ} (hν : 0 ≤ ν)
    (hC₀ : 0 ≤ C₀) (hgen : ∀ y ∈ Ioo 0 (2 * π), h1 y * (κ * Real.cot (y / 2) - m) +
      e ^ 2 / 2 * h2 y - ν * (1 / (2 * Real.sin (y / 2) ^ 2)) * h y ≤ C₀)
    {ℓ n y : ℝ} (hℓ : ℓ ∈ Ioc 0 π) (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n)
    {T : ℝ≥0} {ω : Ω} (hω : ω ∈ G) {u : ℝ} (hu : u ∈ Icc 0 (sigA ν ℓ n y h X B G T ω : ℝ)) :
    Ito.itoGen (ΦA ν e h) (ΛA e x ℓ X B G u.toNNReal ω, B u.toNNReal ω) (lamA κ m ℓ X G u ω) ≤
      C₀ * Real.exp (-(ν * u / 2)) := by
  have hh := hC.continuousOn
  have hut : u.toNNReal ≤ sigA ν ℓ n y h X B G T ω := Real.toNNReal_le_iff_le_coe.2 hu.2
  have hXI := (hH.phiA_le hh hℓ hxℓ hy hn hω hut).2.2.1
  have hA := hH.half_le_Acl hh hℓ hxℓ hy hn hω hut
  rw [Real.coe_toNNReal _ hu.1] at hA
  set z := X u.toNNReal ω with hz
  have hz0 : z ∈ Ioo 0 (2 * π) := ⟨by linarith [hXI.1, hℓ.1], by linarith [hXI.2, hℓ.1]⟩
  have hp : X u.toNNReal ω - e * B u.toNNReal ω + e * B u.toNNReal ω ∈ Ioo 0 (2 * π) := by
    rw [sub_add_cancel]; exact hz0
  simp only [ΛA, lamA, hω, if_true]
  rw [itoGen_ΦA isOpen_Ioo hC hd1 hd2 hp, sub_add_cancel, ← hz, clk_eq hℓ hXI]
  have hg := hgen z hz0
  have he1 : Real.exp (-(ν * Acl (Lv ℓ) X u.toNNReal ω)) ≤ Real.exp (-(ν * u / 2)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hA hν
    linarith
  calc Real.exp (-(ν * Acl (Lv ℓ) X u.toNNReal ω)) * (h1 z * (κ * Real.cot (z / 2) - m) +
        e ^ 2 / 2 * h2 z - ν * (1 / (2 * Real.sin (z / 2) ^ 2)) * h z)
      ≤ Real.exp (-(ν * Acl (Lv ℓ) X u.toNNReal ω)) * C₀ :=
        mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
    _ ≤ Real.exp (-(ν * u / 2)) * C₀ := mul_le_mul_of_nonneg_right he1 hC₀
    _ = C₀ * Real.exp (-(ν * u / 2)) := mul_comm _ _

end IGBlueprint.Lib.LbHit.LbHyp
