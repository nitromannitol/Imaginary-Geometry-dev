import IGBlueprint.Laws

/-!
# Node 10.6, part G: the cost of a tilt with polynomial bounds off small events

`tilt_cost`: if the density of `ν` with respect to `μ` lies between the powers `(48/h)^(∓m)` off an
event which has probability at most `C₀ h^a` under both laws, then an event of `μ`-probability at
most `p` has `ν`-probability at most `C p^δ`, with constants depending on `C₀`, `a`, `m` only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint

/-- **The cost of a tilt.** -/
theorem tilt_cost {a C₀ m : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀) (hm : 0 ≤ m) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ {X : Type} [MeasurableSpace X] (μ ν : Measure X)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (w : X → ℝ), IsTilt ν μ w →
      ∀ G : ℝ → Set X, (∀ h, MeasurableSet (G h)) →
      (∀ h ∈ Ioo (0 : ℝ) (1 / 16), μ (G h)ᶜ ≤ ENNReal.ofReal (C₀ * h ^ a) ∧
        ν (G h)ᶜ ≤ ENNReal.ofReal (C₀ * h ^ a) ∧
        ∀ᵐ c ∂μ, c ∈ G h → (48 / h) ^ (-m) ≤ w c ∧ w c ≤ (48 / h) ^ m) →
      ∀ (A : Set X) (p : ℝ), MeasurableSet A → 0 ≤ p → μ.real A ≤ p → ν.real A ≤ C * p ^ δ := by
  -- the fixed level
  obtain ⟨h₀, hh₀, hh₀2⟩ : ∃ h ∈ Ioo (0 : ℝ) (1 / 16), C₀ * h ^ a ≤ 1 / 2 := by
    have h1 : Tendsto (fun h : ℝ => C₀ * h ^ a) (𝓝[>] 0) (𝓝 (C₀ * 0 ^ a)) :=
      ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C₀
    rw [Real.zero_rpow ha.ne', mul_zero] at h1
    have h2 := h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    have h3 : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo (0 : ℝ) (1 / 16) :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨h, h4, h5⟩ := (h2.and h3).exists
    exact ⟨h, h5, h4⟩
  have hh₀0 : 0 < h₀ := hh₀.1
  set z₀ : ℝ := (48 / h₀) ^ (-m) / 2 with hz₀
  have hq0 : 0 < 48 / h₀ := div_pos (by norm_num) hh₀.1
  have hz₀0 : 0 < z₀ := by positivity
  set s : ℝ := 1 / (2 * (m + 1)) with hs
  have hs0 : 0 < s := by positivity
  set B : ℝ := (48 / h₀) ^ m / z₀ with hB
  have hB0 : 0 < B := by positivity
  refine ⟨C₀ + B + 1, min (1 / 2) (s * a), by positivity, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans (by norm_num), ?_⟩
  intro X _ μ ν _ _ w hT G hGm hG A p hA hp hAp
  obtain ⟨hwi, hw0, hwp, hν⟩ := hT
  set Z : ℝ≥0∞ := ∫⁻ c, ENNReal.ofReal (w c) ∂μ with hZ
  have hνA : ∀ T : Set X, MeasurableSet T → ν T = Z⁻¹ * ∫⁻ c in T, ENNReal.ofReal (w c) ∂μ := by
    intro T hT
    rw [hν]
    unfold normalize weight
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hT,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rcases hp.eq_or_lt with h0 | hp0
  · -- absolute continuity
    subst h0
    have h1 : μ A = 0 := by
      have h2 : μ.real A = 0 := le_antisymm hAp measureReal_nonneg
      exact (measureReal_eq_zero_iff).1 h2
    have h2 : ν A = 0 := by
      rw [hνA A hA, setLIntegral_measure_zero _ _ h1, mul_zero]
    rw [measureReal_def, h2]
    have h3 : (0 : ℝ) ≤ C₀ + B + 1 := by linarith
    exact mul_nonneg h3 (Real.rpow_nonneg le_rfl _)
  have hδ0 : 0 < min (1 / 2) (s * a) := lt_min (by norm_num) (by positivity)
  rcases le_or_gt 1 p with h1p | hp1
  · have h1 : ν.real A ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ p ^ min (1 / 2) (s * a) := Real.one_le_rpow h1p hδ0.le
    nlinarith
  -- lower bound for the mass
  have hμG : (1 / 2 : ℝ) ≤ μ.real (G h₀) := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hG h₀ hh₀).1
    have h2 : μ.real (G h₀)ᶜ = 1 - μ.real (G h₀) := probReal_compl_eq_one_sub (hGm h₀)
    rw [measureReal_def] at h2
    linarith
  have hZlow : ENNReal.ofReal z₀ ≤ Z := by
    have h1 : ∫⁻ _ in G h₀, ENNReal.ofReal ((48 / h₀) ^ (-m)) ∂μ ≤ Z := by
      refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (G h₀) _)
      refine (ae_restrict_iff' (hGm h₀)).2 ?_
      filter_upwards [(hG h₀ hh₀).2.2] with c hc hcG
      exact ENNReal.ofReal_le_ofReal (hc hcG).1
    refine le_trans ?_ h1
    rw [lintegral_const, Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hz₀, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hμG (by positivity)
  -- the level for `p`
  set h : ℝ := h₀ * p ^ s with hh
  have hps0 : 0 < p ^ s := Real.rpow_pos_of_pos hp0 _
  have hps1 : p ^ s ≤ 1 := Real.rpow_le_one hp0.le hp1.le hs0.le
  have hh0 : 0 < h := mul_pos hh₀.1 hps0
  have hhle : h ≤ h₀ := mul_le_of_le_one_right hh₀.1.le hps1
  have hhm : h ∈ Ioo (0 : ℝ) (1 / 16) := ⟨hh0, hhle.trans_lt hh₀.2⟩
  obtain ⟨-, hG2, hG3⟩ := hG h hhm
  have hinter : ν (A ∩ G h) ≤ ENNReal.ofReal ((48 / h) ^ m * p / z₀) := by
    rw [hνA _ (hA.inter (hGm h))]
    have h1 : ∫⁻ c in A ∩ G h, ENNReal.ofReal (w c) ∂μ ≤ ENNReal.ofReal ((48 / h) ^ m * p) := by
      calc ∫⁻ c in A ∩ G h, ENNReal.ofReal (w c) ∂μ
          ≤ ∫⁻ _ in A ∩ G h, ENNReal.ofReal ((48 / h) ^ m) ∂μ := by
            refine lintegral_mono_ae ((ae_restrict_iff' (hA.inter (hGm h))).2 ?_)
            filter_upwards [hG3] with c hc hcG
            exact ENNReal.ofReal_le_ofReal (hc hcG.2).2
        _ = ENNReal.ofReal ((48 / h) ^ m) * μ (A ∩ G h) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal ((48 / h) ^ m) * ENNReal.ofReal p := by
            refine mul_le_mul_right ?_ _
            refine (measure_mono inter_subset_left).trans ?_
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
            exact ENNReal.ofReal_le_ofReal hAp
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hz₀0]
    exact mul_le_mul' (ENNReal.inv_le_inv.2 hZlow) h1
  have hmain : ν A ≤ ENNReal.ofReal (C₀ * h ^ a + (48 / h) ^ m * p / z₀) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ν A ≤ ν (G h)ᶜ + ν (A ∩ G h) := by
          refine (measure_mono fun c hc => ?_).trans (measure_union_le _ _)
          by_cases hcG : c ∈ G h
          exacts [Or.inr ⟨hc, hcG⟩, Or.inl hcG]
      _ ≤ _ := add_le_add hG2 hinter
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hmain
  refine hreal.trans ?_
  set δ := min (1 / 2) (s * a) with hδ
  have hpδ : 0 < p ^ δ := Real.rpow_pos_of_pos hp0 _
  have h1 : C₀ * h ^ a ≤ C₀ * p ^ δ := by
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    rw [hh, Real.mul_rpow hh₀.1.le hps0.le, ← Real.rpow_mul hp0.le]
    have h2 : h₀ ^ a ≤ 1 := Real.rpow_le_one hh₀.1.le (by linarith [hh₀.2]) ha.le
    calc h₀ ^ a * p ^ (s * a) ≤ 1 * p ^ (s * a) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp0.le _)
      _ = p ^ (s * a) := one_mul _
      _ ≤ p ^ δ := Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (min_le_right _ _)
  have h2 : (48 / h) ^ m * p / z₀ ≤ B * p ^ δ := by
    have e1 : 48 / h = 48 / h₀ * p ^ (-s) := by
      rw [hh, Real.rpow_neg hp0.le]; field_simp
    have e2 : (48 / h) ^ m * p = (48 / h₀) ^ m * p ^ (1 - s * m) := by
      rw [e1, Real.mul_rpow hq0.le (Real.rpow_nonneg hp0.le _), ← Real.rpow_mul hp0.le, mul_assoc]
      congr 1
      nth_rewrite 2 [← Real.rpow_one p]
      rw [← Real.rpow_add hp0]
      congr 1; ring
    have h3 : 1 / 2 ≤ 1 - s * m := by
      rw [hs]
      have h4 : 1 / (2 * (m + 1)) * m ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have h4 : p ^ (1 - s * m) ≤ p ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le ((min_le_left _ _).trans h3)
    calc (48 / h) ^ m * p / z₀ = B * p ^ (1 - s * m) := by rw [e2, hB]; ring
      _ ≤ B * p ^ δ := mul_le_mul_of_nonneg_left h4 hB0.le
  have h3 : (C₀ + B + 1) * p ^ δ = C₀ * p ^ δ + B * p ^ δ + p ^ δ := by ring
  rw [h3]
  linarith

end IGBlueprint.Lib.N10_6Fin
