import IGBlueprint.Lib.N20_2GapD

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force: `e^{-ν A} h(X)` is almost surely bounded before the first collision

* `LbHyp.measure_sup_ge_le`: `P(G, ∃ t ≤ T before the first collision,
  y ≤ e^{-ν A_t} h(X_t)) ≤ (h(x) + C₀ J)/y`, with `∫₀ᵀ e^{-ν u/2} du ≤ J`;
* `LbHyp.measure_sup_ge_le_all`: the same for all times when `J` bounds every `T`;
* `LbHyp.ae_bdd`, `LbHyp.ae_bdd_all`: the almost sure bounds. -/

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

variable {h h1 h2 : ℝ → ℝ}

/-- **The bound before the first collision, on `[0, T]`.** -/
theorem measure_sup_ge_le [IsProbabilityMeasure P] {ν C₀ J : ℝ}
    (hO : ObsHyp κ m e ν C₀ h h1 h2) (hx : x ∈ Ioo 0 (2 * π)) {y : ℝ} (hy : h x ≤ y)
    (hy0 : 0 < y) (T : ℝ≥0) (hJ : ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) :
    P {ω | ω ∈ G ∧ ∃ t ≤ T, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
      y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ≤ ENNReal.ofReal ((h x + C₀ * J) / y) := by
  set ℓ₀ := min x (2 * π - x) with hℓ₀def
  have hℓ₀ : 0 < ℓ₀ := lt_min hx.1 (by linarith [hx.2])
  have hℓ₀π : ℓ₀ ≤ π := by
    rcases le_total x π with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  set ℓ : ℕ → ℝ := fun k => ℓ₀ / (k + 1) with hℓdef
  have hℓle : ∀ k, ℓ k ≤ ℓ₀ := fun k =>
    div_le_self hℓ₀.le (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hℓk : ∀ k, ℓ k ∈ Ioc 0 π := fun k => ⟨div_pos hℓ₀ (by positivity), (hℓle k).trans hℓ₀π⟩
  have hxk : ∀ k, x ∈ Icc (ℓ k) (2 * π - ℓ k) := fun k =>
    ⟨(hℓle k).trans (min_le_left _ _), by linarith [hℓle k, min_le_right x (2 * π - x)]⟩
  set W : ℕ → Set Ω := fun k => {ω | ω ∈ G ∧ (∀ t ≤ T, |B t ω| < k ∧ Ic X t ω < k) ∧
    ∃ t ≤ T, (∀ u ≤ t, X u ω ∈ Ioo (ℓ k) (2 * π - ℓ k)) ∧
      y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} with hW
  have hanti : ∀ k k' : ℕ, k ≤ k' → ℓ k' ≤ ℓ k := fun k k' hkk' =>
    div_le_div_of_nonneg_left hℓ₀.le (by positivity) (by
      have : (k : ℝ) ≤ k' := Nat.cast_le.2 hkk'
      linarith)
  have hmono : Monotone W := by
    intro k k' hkk' ω ⟨hω, hBI, t, htT, hXt, hyt⟩
    have hc : (k : ℝ) ≤ k' := Nat.cast_le.2 hkk'
    refine ⟨hω, fun s hs => ?_, t, htT, fun u hu => ?_, hyt⟩
    · obtain ⟨h1, h2⟩ := hBI s hs
      exact ⟨by linarith, by linarith⟩
    · have := hXt u hu
      have := hanti k k' hkk'
      exact ⟨by linarith [(hXt u hu).1], by linarith [(hXt u hu).2]⟩
  have hsub : {ω | ω ∈ G ∧ ∃ t ≤ T, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
      y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ⊆ ⋃ k, W k := by
    rintro ω ⟨hω, t, htT, hXt, hyt⟩
    -- the distance of `X` to the ends on `[0, t]`
    have hfc : ContinuousOn (fun u : ℝ≥0 => min (X u ω) (2 * π - X u ω)) (Icc 0 t) :=
      ((hH.hXc ω).min (continuous_const.sub (hH.hXc ω))).continuousOn
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
      ⟨0, zero_le, zero_le⟩ hfc
    set δ := min (X u₀ ω) (2 * π - X u₀ ω) with hδ
    have hδ0 : 0 < δ := lt_min (hXt u₀ hu₀.2).1 (by linarith [(hXt u₀ hu₀.2).2])
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (ℓ₀ / δ)
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hH.hBc ω).continuousOn
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (max R (Ic X T ω))
    refine mem_iUnion.2 ⟨max k₁ k₂, hω, fun s hs => ⟨?_, ?_⟩, t, htT, fun u hu => ?_, hyt⟩
    · have := hR s ⟨zero_le, hs⟩
      rw [Real.norm_eq_abs] at this
      have : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := Nat.cast_le.2 (le_max_right _ _)
      linarith [le_max_left R (Ic X T ω)]
    · have hIc : Ic X s ω ≤ Ic X T ω := by
        refine intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg
          (NNReal.coe_le_coe.2 hs) (ae_of_all _ fun u => abs_nonneg _)
          (hH.intervalIntegrable_cot hω T T.coe_nonneg).abs
      have : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := Nat.cast_le.2 (le_max_right _ _)
      linarith [le_max_right R (Ic X T ω)]
    · have hfu : δ ≤ min (X u ω) (2 * π - X u ω) := hmin ⟨zero_le, hu⟩
      have hlt : ℓ (max k₁ k₂) < δ := by
        have hk : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := Nat.cast_le.2 (le_max_left _ _)
        show ℓ₀ / ((max k₁ k₂ : ℕ) + 1) < δ
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ0] at hk₁
        nlinarith
      exact ⟨by linarith [min_le_left (X u ω) (2 * π - X u ω)],
        by linarith [min_le_right (X u ω) (2 * π - X u ω)]⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  refine (measure_mono hsub).trans (le_of_tendsto' hlim fun k => ?_)
  exact hH.measure_n_le hO (hℓk k) (hxk k) hy hy0 T hJ k

/-- **The bound before the first collision, for all times.** -/
theorem measure_sup_ge_le_all [IsProbabilityMeasure P] {ν C₀ J : ℝ}
    (hO : ObsHyp κ m e ν C₀ h h1 h2) (hx : x ∈ Ioo 0 (2 * π)) {y : ℝ} (hy : h x ≤ y)
    (hy0 : 0 < y) (hJ : ∀ T : ℝ≥0, ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) :
    P {ω | ω ∈ G ∧ ∃ t, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
      y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ≤ ENNReal.ofReal ((h x + C₀ * J) / y) := by
  set W : ℕ → Set Ω := fun N => {ω | ω ∈ G ∧ ∃ t ≤ (N : ℝ≥0), (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
      y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} with hW
  have hmono : Monotone W := by
    intro N N' hNN' ω ⟨hω, t, ht, hX, hy⟩
    exact ⟨hω, t, ht.trans (Nat.cast_le.2 hNN'), hX, hy⟩
  have hsub : {ω | ω ∈ G ∧ ∃ t, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
      y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} ⊆ ⋃ N, W N := by
    rintro ω ⟨hω, t, hX, hy⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact mem_iUnion.2 ⟨N, hω, t, hN, hX, hy⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  refine (measure_mono hsub).trans (le_of_tendsto' hlim fun N => ?_)
  exact hH.measure_sup_ge_le hO hx hy hy0 N (hJ N)

omit hH in
theorem tendsto_ofReal_div (c a : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (c / (a + k))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop ?_)
  exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

/-- **`e^{-ν A} h(X)` is almost surely bounded on `[0, T]` before the first collision.** -/
theorem ae_bdd [IsProbabilityMeasure P] {ν C₀ J : ℝ} (hO : ObsHyp κ m e ν C₀ h h1 h2)
    (hx : x ∈ Ioo 0 (2 * π)) (T : ℝ≥0)
    (hJ : ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) :
    ∀ᵐ ω ∂P, ω ∈ G → ∃ Y : ℝ, ∀ t ≤ T, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) →
      Real.exp (-(ν * Atr X t ω)) * h (X t ω) < Y := by
  have hh0 := hO.hh0 x hx
  set S := {ω | ω ∈ G ∧ ∀ Y : ℝ, ∃ t ≤ T, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
    Y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} with hS
  have hS0 : P S = 0 := by
    refine le_antisymm ?_ bot_le
    have hb : ∀ k : ℕ, P S ≤ ENNReal.ofReal ((h x + C₀ * J) / (h x + 1 + k)) := fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine le_trans (measure_mono ?_) (hH.measure_sup_ge_le hO hx (y := h x + 1 + k) (by linarith) (by positivity) T hJ)
      intro ω hω
      exact ⟨hω.1, hω.2 (h x + 1 + k)⟩
    exact ge_of_tendsto' (tendsto_ofReal_div _ _ (by positivity)) hb
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with ω hω hG
  by_contra hne
  push Not at hne
  exact hω ⟨hG, hne⟩

/-- **`e^{-ν A} h(X)` is almost surely bounded before the first collision.** -/
theorem ae_bdd_all [IsProbabilityMeasure P] {ν C₀ J : ℝ} (hO : ObsHyp κ m e ν C₀ h h1 h2)
    (hx : x ∈ Ioo 0 (2 * π))
    (hJ : ∀ T : ℝ≥0, ∫ u in (0 : ℝ)..T, Real.exp (-(ν * u / 2)) ≤ J) :
    ∀ᵐ ω ∂P, ω ∈ G → ∃ Y : ℝ, ∀ t, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) →
      Real.exp (-(ν * Atr X t ω)) * h (X t ω) < Y := by
  have hh0 := hO.hh0 x hx
  set S := {ω | ω ∈ G ∧ ∀ Y : ℝ, ∃ t, (∀ u ≤ t, X u ω ∈ Ioo 0 (2 * π)) ∧
    Y ≤ Real.exp (-(ν * Atr X t ω)) * h (X t ω)} with hS
  have hS0 : P S = 0 := by
    refine le_antisymm ?_ bot_le
    have hb : ∀ k : ℕ, P S ≤ ENNReal.ofReal ((h x + C₀ * J) / (h x + 1 + k)) := fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine le_trans (measure_mono ?_) (hH.measure_sup_ge_le_all hO hx (y := h x + 1 + k) (by linarith) (by positivity) hJ)
      intro ω hω
      exact ⟨hω.1, hω.2 (h x + 1 + k)⟩
    exact ge_of_tendsto' (tendsto_ofReal_div _ _ (by positivity)) hb
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS0] with ω hω hG
  by_contra hne
  push Not at hne
  exact hω ⟨hG, hne⟩

end IGBlueprint.Lib.LbHit.LbHyp
