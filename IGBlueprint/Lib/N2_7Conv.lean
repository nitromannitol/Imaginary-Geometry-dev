import IGBlueprint.Lib.MathlibAll

/-!
# Node 2.7: convergence of the correction integrals in the `τ` clock (IG.tex 975-990)

This file does steps 4-5 of the swallowing calculation along one path, in the clock
`τ = ∫ dt / Y²`. The data at a clock value `τ` (structure `Rep`) are:

* `Y > 0` (the gap `V_x - W`) and `X ≤ Y` (the nearest gap `X_1`);
* the representation `log Y = -a B_τ + c τ + I_τ + R_τ` with `|R| ≤ C`, where
  `I = ∫ Σ r_i w_i dτ` (line 970);
* the integrated summation by parts `ε J ≤ 2 J + I`, where `J = ∫ w_1 dτ` (line 977, from
  `N2_7Calc.abel_lower`);
* `log (Y - X) = L - 2 τ - 2 J` while `X < Y` (line 975, `d log (Y - X_1) = -2 dτ / u_1`);
* `w_1 = Y / X - 1 ≥ 0`.

Results:
* `gap_le`: `1 - X/Y ≤ exp (L + C + a B - (c+2) τ - ε J)` (line 980);
* `lower_finite`: at a finite clock with `B` bounded, `Y` is bounded below by a positive
  constant (lines 983-984);
* `J_bdd_infinite`: at an infinite clock with `c + 2 > 0` and `B_τ / τ → 0`, `J` is bounded
  (lines 984-986);
* `not_tendsto_infinite`: at an infinite clock with `c ≥ 0`, `B ≤ 0` at arbitrarily late
  clock values and `B_τ / τ → 0`, `Y` does not tend to `0` (lines 989-990).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N2_7Conv

/-- The pathwise data of the swallowing calculation at the clock value `τ`. -/
structure Rep (a c ε C L : ℝ) (Y X B I J R w : ℝ → ℝ) (τ : ℝ) : Prop where
  pos : 0 < Y τ
  le : X τ ≤ Y τ
  logY : Real.log (Y τ) = -a * B τ + c * τ + I τ + R τ
  remLe : |R τ| ≤ C
  abel : ε * J τ ≤ 2 * J τ + I τ
  gap : X τ < Y τ → Real.log (Y τ - X τ) = L - 2 * τ - 2 * J τ
  wNonneg : 0 ≤ w τ
  wEq : 0 < X τ → w τ = Y τ / X τ - 1

variable {a c ε C L : ℝ} {Y X B I J R w : ℝ → ℝ}

/-- Line 980: the relative distance of the nearest gap to `Y`. -/
theorem gap_le {τ : ℝ} (h : Rep a c ε C L Y X B I J R w τ) :
    1 - X τ / Y τ ≤ Real.exp (L + C + a * B τ - (c + 2) * τ - ε * J τ) := by
  rcases h.le.lt_or_eq with hlt | heq
  · have hYX : 0 < Y τ - X τ := sub_pos.2 hlt
    have e1 : 1 - X τ / Y τ = Real.exp (Real.log (Y τ - X τ) - Real.log (Y τ)) := by
      rw [Real.exp_sub, Real.exp_log hYX, Real.exp_log h.pos, sub_div, div_self h.pos.ne']
    rw [e1, h.gap hlt, h.logY]
    apply Real.exp_le_exp.2
    have h1 := h.abel
    have h2 := (abs_le.1 h.remLe).1
    linarith
  · rw [heq, div_self h.pos.ne', sub_self]
    exact (Real.exp_pos _).le

/-- When the nearest gap is at least half of `Y`, `w_1 ≤ 2 (1 - X/Y)`. -/
theorem w_le {τ : ℝ} (h : Rep a c ε C L Y X B I J R w τ) (hhalf : 1 - X τ / Y τ ≤ 1 / 2) :
    w τ ≤ 2 * (1 - X τ / Y τ) := by
  have hY := h.pos
  have hXY : Y τ ≤ 2 * X τ := by
    have h1 : 1 / 2 ≤ X τ / Y τ := by linarith
    rw [le_div_iff₀ hY] at h1
    linarith
  have hX : 0 < X τ := by linarith
  rw [h.wEq hX, div_sub_one hX.ne',
    show 1 - X τ / Y τ = (Y τ - X τ) / Y τ by rw [sub_div, div_self hY.ne'],
    mul_div_assoc', div_le_div_iff₀ hX hY]
  nlinarith [mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 hXY)]

/-! ## The integral `J` -/

section Integral

variable {S : Set ℝ} [S.OrdConnected]

theorem J_sub (hJ : ∀ τ ∈ S, J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ S, IntervalIntegrable w volume 0 τ) {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ S) (h2 : τ₂ ∈ S) :
    J τ₂ - J τ₁ = ∫ s in τ₁..τ₂, w s := by
  rw [hJ _ h2, hJ _ h1]
  exact intervalIntegral.integral_interval_sub_left (hint _ h2) (hint _ h1)

theorem J_mono (hJ : ∀ τ ∈ S, J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ S, IntervalIntegrable w volume 0 τ) (hw : ∀ τ ∈ S, 0 ≤ w τ)
    {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ S) (h2 : τ₂ ∈ S) (h12 : τ₁ ≤ τ₂) : J τ₁ ≤ J τ₂ := by
  have e := J_sub hJ hint h1 h2
  have h0 : 0 ≤ ∫ s in τ₁..τ₂, w s :=
    intervalIntegral.integral_nonneg h12 (fun u hu => hw u (Set.Icc_subset S h1 h2 hu))
  linarith

theorem J_nonneg (hJ : ∀ τ ∈ S, J τ = ∫ s in (0 : ℝ)..τ, w s) (hw : ∀ τ ∈ S, 0 ≤ w τ)
    (h0 : (0 : ℝ) ∈ S) {τ : ℝ} (hτ : τ ∈ S) (hτ0 : 0 ≤ τ) : 0 ≤ J τ := by
  rw [hJ _ hτ]
  exact intervalIntegral.integral_nonneg hτ0 (fun u hu => hw u (Set.Icc_subset S h0 hτ hu))

theorem J_le_add (hJ : ∀ τ ∈ S, J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ S, IntervalIntegrable w volume 0 τ) {g : ℝ → ℝ}
    {τ₁ τ₂ : ℝ} (h1 : τ₁ ∈ S) (h2 : τ₂ ∈ S) (h12 : τ₁ ≤ τ₂)
    (hb : ∀ s ∈ Icc τ₁ τ₂, w s ≤ g s) (hg : IntervalIntegrable g volume τ₁ τ₂) :
    J τ₂ ≤ J τ₁ + ∫ s in τ₁..τ₂, g s := by
  have e := J_sub hJ hint h1 h2
  have hwi : IntervalIntegrable w volume τ₁ τ₂ := (hint _ h1).symm.trans (hint _ h2)
  have hle := intervalIntegral.integral_mono_on h12 hwi hg hb
  linarith

end Integral

/-- `exp (-log 2) = 1/2`. -/
theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log two_pos, one_div]

/-- Lower bound for `log Y` from a bound on `J`. -/
theorem logY_ge {τ Jm : ℝ} (h : Rep a c ε C L Y X B I J R w τ) (hε : 0 < ε) (hJ0 : 0 ≤ J τ)
    (hJm : J τ ≤ Jm) : -a * B τ + c * τ - 2 * Jm - C ≤ Real.log (Y τ) := by
  have h1 := h.abel
  have h2 := (abs_le.1 h.remLe).1
  have h3 : 0 ≤ ε * J τ := mul_nonneg hε.le hJ0
  rw [h.logY]
  linarith

/-! ## Finite clock (lines 983-984) -/

/-- **Finite clock.** On `[0, T)` with `B` bounded, `Y` stays above a positive constant: the
integral `J` cannot diverge, since otherwise `u_1 → 1` and `w_1` stays bounded. -/
theorem lower_finite {T : ℝ} (hε : 0 < ε)
    (hrep : ∀ τ ∈ Ico 0 T, Rep a c ε C L Y X B I J R w τ)
    (hJ : ∀ τ ∈ Ico 0 T, J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ Ico 0 T, IntervalIntegrable w volume 0 τ)
    (hB : ∃ M, ∀ τ ∈ Ico 0 T, |B τ| ≤ M) :
    ∃ m > 0, ∀ τ ∈ Ico 0 T, m ≤ Y τ := by
  obtain ⟨M, hM⟩ := hB
  have hw : ∀ τ ∈ Ico 0 T, 0 ≤ w τ := fun τ hτ => (hrep τ hτ).wNonneg
  -- bounds on the drift terms
  have haB : ∀ τ ∈ Ico 0 T, |a * B τ| ≤ |a| * M := fun τ hτ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM τ hτ) (abs_nonneg a)
  have hcτ : ∀ d : ℝ, ∀ τ ∈ Ico 0 T, |d * τ| ≤ |d| * T := fun d τ hτ => by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact mul_le_mul_of_nonneg_left hτ.2.le (abs_nonneg d)
  -- `J` is bounded
  set K := L + C + |a| * M + |c + 2| * T with hK
  set Λ := (K + Real.log 2) / ε with hΛ
  obtain ⟨Jm, hJm⟩ : ∃ Jm, ∀ τ ∈ Ico 0 T, J τ ≤ Jm := by
    by_cases hall : ∀ τ ∈ Ico 0 T, J τ ≤ Λ
    · exact ⟨Λ, hall⟩
    push_neg at hall
    obtain ⟨τ₀, hτ₀, hΛτ₀⟩ := hall
    refine ⟨J τ₀ + T, fun τ hτ => ?_⟩
    have hT0 : 0 < T := lt_of_le_of_lt hτ₀.1 hτ₀.2
    rcases le_total τ τ₀ with hle | hle
    · have := J_mono hJ hint hw hτ hτ₀ hle
      linarith
    · have hb : ∀ s ∈ Icc τ₀ τ, w s ≤ (fun _ => (1 : ℝ)) s := by
        intro s hs
        have hsS : s ∈ Ico 0 T := Set.Icc_subset (Ico 0 T) hτ₀ hτ hs
        have hr := hrep s hsS
        have hJs : Λ < J s := lt_of_lt_of_le hΛτ₀ (J_mono hJ hint hw hτ₀ hsS hs.1)
        rw [hΛ] at hJs
        have hεJ : K + Real.log 2 ≤ ε * J s := (div_le_iff₀' hε).1 hJs.le
        have h1 := gap_le hr
        have h2 := (abs_le.1 (haB s hsS)).2
        have h3 := (abs_le.1 (hcτ (c + 2) s hsS)).1
        have h4 : Real.exp (L + C + a * B s - (c + 2) * s - ε * J s) ≤ 1 / 2 := by
          rw [← exp_neg_log_two]
          apply Real.exp_le_exp.2
          rw [hK] at hεJ
          linarith
        have h5 := w_le hr (h1.trans h4)
        show w s ≤ 1
        linarith
      have h6 := J_le_add hJ hint hτ₀ hτ hle hb intervalIntegrable_const
      have h7 : J τ ≤ J τ₀ + ∫ _ in τ₀..τ, (1 : ℝ) := h6
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h7
      linarith [hτ.2, hτ₀.1]
  -- lower bound on `Y`
  set K' := |a| * M + |c| * T + 2 * Jm + C with hK'
  refine ⟨Real.exp (-K'), Real.exp_pos _, fun τ hτ => ?_⟩
  have hr := hrep τ hτ
  have hT0 : 0 < T := lt_of_le_of_lt hτ.1 hτ.2
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT0⟩
  have hl := logY_ge hr hε (J_nonneg hJ hw h0 hτ hτ.1) (hJm τ hτ)
  have h2 := (abs_le.1 (haB τ hτ)).2
  have h3 := (abs_le.1 (hcτ c τ hτ)).1
  calc Real.exp (-K') ≤ Real.exp (Real.log (Y τ)) := Real.exp_le_exp.2 (by rw [hK']; linarith)
    _ = Y τ := Real.exp_log hr.pos

/-- At a finite clock `T > 0`, `Y` does not tend to `0` as `τ → T⁻`. -/
theorem not_tendsto_finite {T : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hrep : ∀ τ ∈ Ico 0 T, Rep a c ε C L Y X B I J R w τ)
    (hJ : ∀ τ ∈ Ico 0 T, J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ Ico 0 T, IntervalIntegrable w volume 0 τ)
    (hB : ∃ M, ∀ τ ∈ Ico 0 T, |B τ| ≤ M) :
    ¬ Tendsto Y (𝓝[<] T) (𝓝 0) := by
  intro hY
  obtain ⟨m, hm, hmY⟩ := lower_finite hε hrep hJ hint hB
  have h1 : ∀ᶠ τ in 𝓝[<] T, Y τ < m := hY.eventually (Iio_mem_nhds hm)
  have h2 : ∀ᶠ τ in 𝓝[<] T, τ ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  obtain ⟨τ, hτ1, hτ2⟩ := (h1.and h2).exists
  exact absurd (hmY τ ⟨hτ2.1.le, hτ2.2⟩) (not_le.2 hτ1)

/-! ## Infinite clock (lines 984-990) -/

/-- **Infinite clock.** With `c + 2 > 0` and `B_τ / τ → 0` (the strong law), `1 - u_1`
decays exponentially, hence so does `w_1`, and `J` is bounded. -/
theorem J_bdd_infinite (hε : 0 < ε) (hc : 0 < c + 2)
    (hrep : ∀ τ ∈ Ici (0 : ℝ), Rep a c ε C L Y X B I J R w τ)
    (hJ : ∀ τ ∈ Ici (0 : ℝ), J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ Ici (0 : ℝ), IntervalIntegrable w volume 0 τ)
    (hB : Tendsto (fun τ => B τ / τ) atTop (𝓝 0)) :
    ∃ Jm, ∀ τ ∈ Ici (0 : ℝ), J τ ≤ Jm := by
  have hw : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ w τ := fun τ hτ => (hrep τ hτ).wNonneg
  set δ := (c + 2) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have ha1 : 0 < |a| + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hB (δ / (|a| + 1)) (div_pos hδ0 ha1)
  -- late drift bound: `a B_τ ≤ δ τ`
  have hdrift : ∀ τ, max N 1 ≤ τ → a * B τ ≤ δ * τ := by
    intro τ hτ
    have hτpos : 0 < τ := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hτ)
    have h := hN τ (le_trans (le_max_left _ _) hτ)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hτpos, div_lt_iff₀ hτpos] at h
    have h1 : a * B τ ≤ |a| * |B τ| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |a| * |B τ| ≤ (|a| + 1) * |B τ| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (|a| + 1) * |B τ| ≤ (|a| + 1) * (δ / (|a| + 1) * τ) :=
      mul_le_mul_of_nonneg_left h.le ha1.le
    have h4 : (|a| + 1) * (δ / (|a| + 1) * τ) = δ * τ := by
      rw [← mul_assoc, mul_div_cancel₀ δ ha1.ne']
    linarith
  set T₂ := max (max N 1) ((L + C + Real.log 2) / δ) with hT₂
  have hT₂1 : max N 1 ≤ T₂ := le_max_left _ _
  have hT₂0 : (0 : ℝ) ≤ T₂ := le_trans (le_trans zero_le_one (le_max_right _ _)) hT₂1
  set K := 2 * Real.exp (L + C) with hK
  -- late bound on `w`
  have hwb : ∀ s, T₂ ≤ s → w s ≤ K * Real.exp (-δ * s) := by
    intro s hs
    have hs0 : s ∈ Ici (0 : ℝ) := le_trans hT₂0 hs
    have hr := hrep s hs0
    have hd := hdrift s (le_trans hT₂1 hs)
    have hJs : 0 ≤ J s := J_nonneg hJ hw (Set.mem_Ici.2 le_rfl) hs0 hs0
    have hεJ : 0 ≤ ε * J s := mul_nonneg hε.le hJs
    have h1 := gap_le hr
    have hexp : Real.exp (L + C + a * B s - (c + 2) * s - ε * J s) ≤
        Real.exp (L + C - δ * s) := by
      apply Real.exp_le_exp.2
      have : (c + 2) * s = 2 * (δ * s) := by rw [hδ]; ring
      linarith
    have hs2 : (L + C + Real.log 2) / δ ≤ s := le_trans (le_max_right _ _) hs
    have hhalf : Real.exp (L + C - δ * s) ≤ 1 / 2 := by
      rw [← exp_neg_log_two]
      apply Real.exp_le_exp.2
      have := (div_le_iff₀' hδ0).1 hs2
      linarith
    have h5 := w_le hr (h1.trans (hexp.trans hhalf))
    have e : Real.exp (L + C - δ * s) = Real.exp (L + C) * Real.exp (-δ * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [hK]
    rw [e] at hexp
    linarith
  -- integral of the exponential bound
  have hderiv : ∀ s, HasDerivAt (fun s => -(K / δ) * Real.exp (-δ * s))
      (K * Real.exp (-δ * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s => -δ * s) (-δ) s := by
      simpa using (hasDerivAt_id s).const_mul (-δ)
    have h2 := h1.exp.const_mul (-(K / δ))
    refine h2.congr_deriv ?_
    rw [show -(K / δ) * (Real.exp (-δ * s) * -δ) = K * Real.exp (-δ * s) * (δ / δ) by ring,
      div_self hδ0.ne', mul_one]
  have hcont : Continuous fun s => K * Real.exp (-δ * s) := by fun_prop
  refine ⟨J T₂ + K / δ * Real.exp (-δ * T₂), fun τ hτ => ?_⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKδ : 0 ≤ K / δ * Real.exp (-δ * T₂) :=
    mul_nonneg (div_nonneg hK0 hδ0.le) (Real.exp_pos _).le
  rcases le_total τ T₂ with hle | hle
  · have := J_mono hJ hint hw hτ (Set.mem_Ici.2 hT₂0) hle
    linarith
  · have hb : ∀ s ∈ Icc T₂ τ, w s ≤ (fun s => K * Real.exp (-δ * s)) s :=
      fun s hs => hwb s hs.1
    have hle2 := J_le_add hJ hint (Set.mem_Ici.2 hT₂0) hτ hle hb (hcont.intervalIntegrable _ _)
    have hint2 : ∫ s in T₂..τ, K * Real.exp (-δ * s) =
        -(K / δ) * Real.exp (-δ * τ) - -(K / δ) * Real.exp (-δ * T₂) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
        (hcont.intervalIntegrable _ _)
    have : 0 ≤ K / δ * Real.exp (-δ * τ) :=
      mul_nonneg (div_nonneg hK0 hδ0.le) (Real.exp_pos _).le
    have hle3 : J τ ≤ J T₂ + ∫ s in T₂..τ, K * Real.exp (-δ * s) := hle2
    rw [hint2] at hle3
    linarith

/-- **Conclusion at an infinite clock** (lines 989-990). If `c ≥ 0`, `a ≥ 0`, `B_τ / τ → 0`
and `B ≤ 0` at arbitrarily late clock values, then `Y` does not tend to `0`. -/
theorem not_tendsto_infinite (hε : 0 < ε) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hrep : ∀ τ ∈ Ici (0 : ℝ), Rep a c ε C L Y X B I J R w τ)
    (hJ : ∀ τ ∈ Ici (0 : ℝ), J τ = ∫ s in (0 : ℝ)..τ, w s)
    (hint : ∀ τ ∈ Ici (0 : ℝ), IntervalIntegrable w volume 0 τ)
    (hB : Tendsto (fun τ => B τ / τ) atTop (𝓝 0))
    (hneg : ∀ T : ℝ, ∃ τ, T < τ ∧ B τ ≤ 0) :
    ¬ Tendsto Y atTop (𝓝 0) := by
  intro hY
  have hw : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ w τ := fun τ hτ => (hrep τ hτ).wNonneg
  obtain ⟨Jm, hJm⟩ := J_bdd_infinite hε (by linarith) hrep hJ hint hB
  have hev : ∀ᶠ τ in atTop, Y τ < Real.exp (-(2 * Jm + C)) :=
    hY.eventually (Iio_mem_nhds (Real.exp_pos _))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨τ, hτ, hBτ⟩ := hneg (max T 0)
  have hτ0 : τ ∈ Ici (0 : ℝ) := Set.mem_Ici.2 (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hτ))
  have hr := hrep τ hτ0
  have hl := logY_ge hr hε (J_nonneg hJ hw (Set.mem_Ici.2 le_rfl) hτ0 hτ0) (hJm τ hτ0)
  have h1 : 0 ≤ -a * B τ := by nlinarith [mul_nonneg ha (neg_nonneg.2 hBτ)]
  have h2 : 0 ≤ c * τ := mul_nonneg hc hτ0
  have hge : Real.exp (-(2 * Jm + C)) ≤ Y τ :=
    calc Real.exp (-(2 * Jm + C)) ≤ Real.exp (Real.log (Y τ)) := Real.exp_le_exp.2 (by linarith)
      _ = Y τ := Real.exp_log hr.pos
  exact absurd (hT τ (le_trans (le_max_left _ _) hτ.le)) (not_lt.2 hge)

end IGBlueprint.Lib.N2_7Conv
