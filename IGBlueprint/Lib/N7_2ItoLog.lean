import IGBlueprint.Lib.N7_2LoewnerLim
import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N6_1Theta
import IGBlueprint.Lib.N6_1Input
import IGBlueprint.Lib.N6_1Hel
import InteractingSLE.Spec.Sec2.GirsanovSLE
import MathFin.Probability.Brownian.WeightedQuadraticVariation
import MathFin.Probability.Brownian.Ito.ItoFormulaRemainder

/-!
# Node 7.2: pathwise Itô logarithm identity `martRatio = doleansDensity`

For a bounded-gap stopped evolution of `w₁ = wallWord p u₁` (up to a bounded stopping time
`τ ≤ T` before which every separated mark of `u₁` and `u₂` stays at distance `≥ δ > 0` from the
driver `W`, from the opening images `O_L, O_R`, and from every other separated mark), we prove:

* `log_abs_taylor1`, `log_abs_taylor2`: elementary 1st- and 2nd-order Taylor remainder bounds for
  `x ↦ Real.log |x|` away from `0`.
* `log_abs_integral_sub`: deterministic 1D chain rule
  `Real.log |c + Y b| - Real.log |c + Y a| = ∫ u in a..b, (c + Y u)⁻¹ * y u` for any
  `IntervalIntegrable y` with `|c + Y u| ≥ δ > 0` on `[a, b]` (handling unbounded `L¹` drifts
  such as opposite-shore origin collisions `1 / (W - O_{s_opp})` natively!).
* `tendsto_qv_dyadic`: `L²(P)` convergence of weighted Brownian quadratic variation
  `∑ c(grid n i) * (ΔB_i)^2 → ∫_0^T c_u du` along the dyadic grid of `GirsanovRiemann`.
* `log_abs_ito_ae`: exact pathwise Itô formula for `Real.log |√k B_t + Y_t|` stopped at `τ ≤ T`.
* `martRatio_eq_doleansDensity_ae`: exact pathwise identification
  `martRatio p k u₁ u₂ (X ω).realDriver (τ ω) = doleansDensity P 𝓗 B θ T ω` `P`-a.s.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2ItoLog

open IGBlueprint IGBlueprint.Lib.N7_2Algebra IGBlueprint.Lib.N7_2Pocket
  IGBlueprint.Lib.N7_2LoewnerLim IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Girsanov MartChar MartChar.RealFlow

/-! ### 1. Elementary Taylor bounds and `L¹`-drift FTC for `Real.log |·|` -/

private theorem hasDerivAt_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log |t|) x⁻¹ x :=
  Real.hasDerivAt_log hx |> fun h => by
    simpa [Real.log_abs] using h

theorem log_abs_taylor1 {δ x h : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) (hh : |h| ≤ δ / 2) :
    |Real.log |x + h| - Real.log |x| - h / x| ≤ (2 / δ ^ 2) * h ^ 2 := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hx; linarith
  have hseg : ∀ u ∈ uIcc x (x + h), δ / 2 ≤ |u| := by
    intro u hu
    have hdu : |u - x| ≤ |h| := by
      rcases le_total x (x + h) with hle | hge
      · rw [uIcc_of_le hle] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith : 0 ≤ h)]; linarith [hu.2]
      · rw [uIcc_of_ge hge] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith : h ≤ 0)]; linarith [hu.1]
    have := abs_sub_abs_le_abs_sub x u
    rw [abs_sub_comm] at this
    linarith
  have hd : ∀ u ∈ uIcc x (x + h),
      HasDerivAt (fun t => Real.log |t| - Real.log |x| - (t - x) / x) (u⁻¹ - x⁻¹) u := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; have := hseg u hu; rw [h0, abs_zero] at this; linarith
    have h1 := hasDerivAt_log_abs hu0
    have h2 : HasDerivAt (fun t => (t - x) / x) x⁻¹ u := by
      simpa using ((hasDerivAt_id u).sub_const x).div_const x
    exact (h1.sub_const _).sub h2
  have hbd : ∀ u ∈ uIcc x (x + h), ‖u⁻¹ - x⁻¹‖ ≤ (2 / δ ^ 2) * |h| := fun u hu => by
    have hu_lo := hseg u hu
    have hu0 : u ≠ 0 := by intro h0; rw [h0, abs_zero] at hu_lo; linarith
    have hdu : |u - x| ≤ |h| := by
      rcases le_total x (x + h) with hle | hge
      · rw [uIcc_of_le hle] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith : 0 ≤ h)]; linarith [hu.2]
      · rw [uIcc_of_ge hge] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith : h ≤ 0)]; linarith [hu.1]
    rw [Real.norm_eq_abs, show u⁻¹ - x⁻¹ = (x - u) / (u * x) by field_simp [hu0, hx0],
      abs_div, abs_mul, abs_sub_comm]
    have hden : δ ^ 2 / 2 ≤ |u| * |x| := by nlinarith
    calc |u - x| / (|u| * |x|) ≤ |h| / (δ ^ 2 / 2) :=
          div_le_div₀ (abs_nonneg _) hdu (by positivity) hden
      _ = (2 / δ ^ 2) * |h| := by ring
  have hmvt := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hbd left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_self, zero_div, sub_zero] at hmvt
  calc |Real.log |x + h| - Real.log |x| - h / x|
      ≤ (2 / δ ^ 2) * |h| * |h| := hmvt
    _ = (2 / δ ^ 2) * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

theorem log_abs_taylor2 {δ x h : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) (hh : |h| ≤ δ / 2) :
    |Real.log |x + h| - Real.log |x| - h / x + h ^ 2 / (2 * x ^ 2)| ≤
      (16 / δ ^ 3) * |h| ^ 3 := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, abs_zero] at hx; linarith
  have hseg : ∀ u ∈ uIcc x (x + h), δ / 2 ≤ |u| := by
    intro u hu
    have hdu : |u - x| ≤ |h| := by
      rcases le_total x (x + h) with hle | hge
      · rw [uIcc_of_le hle] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith : 0 ≤ h)]; linarith [hu.2]
      · rw [uIcc_of_ge hge] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith : h ≤ 0)]; linarith [hu.1]
    have := abs_sub_abs_le_abs_sub x u
    rw [abs_sub_comm] at this
    linarith
  have hd : ∀ u ∈ uIcc x (x + h),
      HasDerivAt (fun t => Real.log |t| - Real.log |x| - (t - x) / x + (t - x) ^ 2 / (2 * x ^ 2))
        (u⁻¹ - x⁻¹ + (u - x) / x ^ 2) u := fun u hu => by
    have hu0 : u ≠ 0 := by intro h0; have := hseg u hu; rw [h0, abs_zero] at this; linarith
    have h1 := hasDerivAt_log_abs hu0
    have h2 : HasDerivAt (fun t => (t - x) / x) x⁻¹ u := by
      simpa using ((hasDerivAt_id u).sub_const x).div_const x
    have h3 : HasDerivAt (fun t => (t - x) ^ 2 / (2 * x ^ 2)) ((u - x) / x ^ 2) u := by
      have := (((hasDerivAt_id u).sub_const x).pow 2).div_const (2 * x ^ 2)
      refine this.congr_deriv ?_; simp; ring
    exact ((h1.sub_const _).sub h2).add h3
  have hbd : ∀ u ∈ uIcc x (x + h), ‖u⁻¹ - x⁻¹ + (u - x) / x ^ 2‖ ≤ (16 / δ ^ 3) * |h| ^ 2 := by
    intro u hu
    have hu_lo := hseg u hu
    have hu0 : u ≠ 0 := by intro h0; rw [h0, abs_zero] at hu_lo; linarith
    have hdu : |u - x| ≤ |h| := by
      rcases le_total x (x + h) with hle | hge
      · rw [uIcc_of_le hle] at hu
        rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith : 0 ≤ h)]; linarith [hu.2]
      · rw [uIcc_of_ge hge] at hu
        rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith : h ≤ 0)]; linarith [hu.1]
    rw [Real.norm_eq_abs, show u⁻¹ - x⁻¹ + (u - x) / x ^ 2 = (u - x) ^ 2 / (u * x ^ 2) by
      field_simp [hu0, hx0]; ring, abs_div, abs_pow, abs_mul, abs_pow]
    have hden : δ ^ 3 / 2 ≤ |u| * |x| ^ 2 := by
      have hx2 : δ ^ 2 ≤ |x| ^ 2 := by nlinarith
      nlinarith
    calc |u - x| ^ 2 / (|u| * |x| ^ 2) ≤ |h| ^ 2 / (δ ^ 3 / 2) :=
          div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hdu 2) (by positivity) hden
      _ = (2 / δ ^ 3) * |h| ^ 2 := by ring
      _ ≤ (16 / δ ^ 3) * |h| ^ 2 := by
          have : 2 / δ ^ 3 ≤ 16 / δ ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
          nlinarith [sq_nonneg |h|]
  have hmvt := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hbd left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, add_sub_cancel_left, sub_self, zero_div, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hmvt
  calc |Real.log |x + h| - Real.log |x| - h / x + h ^ 2 / (2 * x ^ 2)|
      ≤ (16 / δ ^ 3) * |h| ^ 2 * |h| := hmvt
    _ = (16 / δ ^ 3) * |h| ^ 3 := by ring

/-- **1D chain rule for `Real.log |Y u|` with an `L¹` derivative `y`** (`a ≤ b`).
Handles arbitrary `IntervalIntegrable y` (including unbounded integrable singularities). -/
theorem log_abs_integral_sub {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) {Y y : ℝ → ℝ}
    (hy : IntervalIntegrable y volume a b)
    (hY : ∀ u ∈ Icc a b, Y u = Y a + ∫ r in a..u, y r)
    (hlo : ∀ u ∈ Icc a b, δ ≤ |Y u|) :
    Real.log |Y b| - Real.log |Y a| = ∫ u in a..b, (Y u)⁻¹ * y u := by
  have hYcont : ContinuousOn Y (Icc a b) := by
    have hp : ContinuousOn (fun u => Y a + ∫ r in a..u, y r) (uIcc a b) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le hab]; exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hy).congr_set_ae Ioc_ae_eq_Icc.symm))
    rw [uIcc_of_le hab] at hp
    exact hp.congr hY
  have hYuc : UniformContinuousOn Y (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hYcont
  have hYsub : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → Y t - Y s = ∫ r in s..t, y r := by
    intro s t hs ht
    rw [hY t ht, hY s hs, add_sub_add_left_eq_sub]
    have h1 : IntervalIntegrable y volume a s :=
      hy.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hs))
    have h2 : IntervalIntegrable y volume s t :=
      hy.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact hs) (by rw [uIcc_of_le hab]; exact ht))
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hy_inv_int : IntervalIntegrable (fun u => (Y u)⁻¹ * y u) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hy ⊢
    refine (hy.norm.const_mul δ⁻¹).mono' ?_ ?_
    · have hmY : AEMeasurable Y (volume.restrict (Ioc a b)) :=
        (hYcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      exact hmY.inv.aestronglyMeasurable.mul hy.aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_inv]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hδ (hlo u (Ioc_subset_Icc_self hu))) (norm_nonneg _)
  -- Approximate via uniform `m`-step partition `t_m k = a + k * (b - a) / (m + 1)`
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let pt : ℕ → ℕ → ℝ := fun m k => a + (k : ℝ) * (b - a) / (m + 1 : ℝ)
  have hpt_mem : ∀ m k, k ≤ m + 1 → pt m k ∈ Icc a b := fun m k hk => by
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hk' : (k : ℝ) ≤ m + 1 := by exact_mod_cast hk
    refine ⟨by dsimp [pt]; linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.2 hab)) hm.le], ?_⟩
    dsimp [pt]
    have : (k : ℝ) * (b - a) / (m + 1 : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hm]; nlinarith
    linarith
  -- Step function `stepY m u = (Y (pt m k))⁻¹` on `(pt m k, pt m (k+1)]`
  let idx : ℕ → ℝ → ℕ := fun m u => min m ⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊
  have hsum_step : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k)) =
      ∫ u in Ioc a b, (Y (pt m (idx m u)))⁻¹ * y u := by
    intro m
    have hba : 0 < b - a := sub_pos.2 hlt
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k)) =
        ∫ u in Ioc (pt m k) (pt m (k + 1)), (Y (pt m (idx m u)))⁻¹ * y u := by
      intro k hk
      have hk_le : k < m + 1 := Finset.mem_range.1 hk
      have hle : pt m k ≤ pt m (k + 1) := by
        dsimp [pt]; gcongr; exact_mod_cast Nat.le_succ k
      rw [hYsub _ _ (hpt_mem m k hk_le.le) (hpt_mem m (k + 1) hk_le),
        intervalIntegral.integral_of_le hle, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_ne_real (pt m (k + 1))] with u hne hu
      have hu_lt : u < pt m (k + 1) := lt_of_le_of_ne hu.2 hne
      have hfl : ⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ = k := by
        rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg (sub_nonneg.2 ((hpt_mem m k hk_le.le).1.trans hu.1.le)) hm.le) hba.le)]
        constructor
        · rw [le_div_iff₀ hba]; dsimp [pt] at hu; have := hu.1
          have : (k : ℝ) * (b - a) / (m + 1 : ℝ) < u - a := by linarith
          have := (div_lt_iff₀ hm).1 this; linarith
        · rw [div_lt_iff₀ hba]; dsimp [pt] at hu_lt
          have : u - a < ((k + 1 : ℕ) : ℝ) * (b - a) / (m + 1 : ℝ) := by linarith
          push_cast at this; have := (lt_div_iff₀ hm).1 this; linarith
      have hidx : idx m u = k := by
        dsimp only [idx]; rw [hfl]; exact min_eq_right (Nat.lt_succ_iff.1 hk_le)
      rw [hidx]
    rw [Finset.sum_congr rfl hsplit]
    -- Combine adjacent `Ioc` intervals via `intervalIntegral.sum_integral_adjacent_intervals`
    have hint_k : ∀ k < m + 1,
        IntervalIntegrable (fun u => (Y (pt m (idx m u)))⁻¹ * y u) volume (pt m k) (pt m (k + 1)) := by
      intro k hk
      have hle : pt m k ≤ pt m (k + 1) := by dsimp [pt]; gcongr; exact_mod_cast Nat.le_succ k
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hyk := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hy
      have hsub : Ioc (pt m k) (pt m (k + 1)) ⊆ Ioc a b :=
        Ioc_subset_Ioc (hpt_mem m k hk.le).1 (hpt_mem m (k + 1) hk).2
      refine ((hyk.mono_set hsub).const_mul (Y (pt m k))⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_ne_real (pt m (k + 1)))] with u hu hne
      have hu_lt : u < pt m (k + 1) := lt_of_le_of_ne hu.2 hne
      have hfl : ⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ = k := by
        rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg (sub_nonneg.2 ((hpt_mem m k hk.le).1.trans hu.1.le)) hm.le) hba.le)]
        constructor
        · rw [le_div_iff₀ hba]; dsimp [pt] at hu
          have : (k : ℝ) * (b - a) / (m + 1 : ℝ) < u - a := by linarith [hu.1]
          have := (div_lt_iff₀ hm).1 this; linarith
        · rw [div_lt_iff₀ hba]; dsimp [pt] at hu_lt
          have : u - a < ((k + 1 : ℕ) : ℝ) * (b - a) / (m + 1 : ℝ) := by linarith
          push_cast at this; have := (lt_div_iff₀ hm).1 this; linarith
      have hidx : idx m u = k := by
        dsimp only [idx]; rw [hfl]; exact min_eq_right (Nat.lt_succ_iff.1 hk)
      rw [hidx]
    have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (f := fun u => (Y (pt m (idx m u)))⁻¹ * y u)
      (a := pt m) hint_k
    have hpt0 : pt m 0 = a := by simp [pt]
    have hpt1 : pt m (m + 1) = b := by
      dsimp [pt]; push_cast; field_simp [hm.ne']; ring
    rw [hpt0, hpt1, intervalIntegral.integral_of_le hab] at hsum_int
    rw [← hsum_int]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : pt m k ≤ pt m (k + 1) := by dsimp [pt]; gcongr; exact_mod_cast Nat.le_succ k
    exact (intervalIntegral.integral_of_le hle).symm
  -- Limit of main sum = `∫ u in a..b, (Y u)⁻¹ * y u` by dominated convergence!
  have hmain_lim : Tendsto (fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 1), (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k)))
      atTop (𝓝 (∫ u in a..b, (Y u)⁻¹ * y u)) := by
    simp_rw [hsum_step, intervalIntegral.integral_of_le hab]
    have hyIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hy
    refine tendsto_integral_of_dominated_convergence (fun u => δ⁻¹ * ‖y u‖) ?_
      (hyIoc.norm.const_mul δ⁻¹) ?_ ?_
    · intro m
      have hm_idx : Measurable (idx m) :=
        measurable_const.min (Nat.measurable_floor.comp
          (((measurable_id.sub measurable_const).mul_const _).div_const _))
      have hm_Y : Measurable fun u => (Y (pt m (idx m u)))⁻¹ :=
        (measurable_from_nat (f := fun k => (Y (pt m k))⁻¹)).comp hm_idx
      exact hm_Y.aestronglyMeasurable.mul hyIoc.aestronglyMeasurable
    · intro m
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u _ => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_inv]
      have hk : idx m u ≤ m + 1 := (min_le_left _ _).trans (Nat.le_succ m)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlo _ (hpt_mem m _ hk))) (norm_nonneg _)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      have hpt_lim : Tendsto (fun m : ℕ => pt m (idx m u)) atTop (𝓝 u) := by
        have hba : 0 < b - a := sub_pos.2 hlt
        have hdiff : ∀ m : ℕ, |pt m (idx m u) - u| ≤ (b - a) / (m + 1 : ℝ) := fun m => by
          have hm : (0 : ℝ) < m + 1 := by positivity
          have hu_le : (u - a) * (m + 1 : ℝ) / (b - a) ≤ m + 1 := by
            rw [div_le_iff₀ hba]; nlinarith [hu.2]
          by_cases hfl : ⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ ≤ m
          · have hidx : idx m u = ⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ := min_eq_right hfl
            rw [hidx]; dsimp [pt]
            have h1 := Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.2 hu.1.le) hm.le) hba.le)
            have h2 := Nat.lt_floor_add_one ((u - a) * (m + 1 : ℝ) / (b - a))
            rw [le_div_iff₀ hba] at h1
            rw [div_lt_iff₀ hba] at h2
            rw [abs_le]
            constructor
            · have : ((⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ : ℝ) + 1) * (b - a) / (m + 1 : ℝ) > u - a := by
                rw [gt_iff_lt, lt_div_iff₀ hm]; linarith
              have : (⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ : ℝ) * (b - a) / (m + 1 : ℝ) + (b - a) / (m + 1 : ℝ) > u - a := by
                linarith [show ((⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ : ℝ) + 1) * (b - a) / (m + 1 : ℝ) =
                  (⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ : ℝ) * (b - a) / (m + 1 : ℝ) + (b - a) / (m + 1 : ℝ) by ring]
              linarith
            · have : (⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ : ℝ) * (b - a) / (m + 1 : ℝ) ≤ u - a := by
                rw [div_le_iff₀ hm]; linarith
              linarith [div_nonneg hba.le hm.le]
          · have hidx : idx m u = m := min_eq_left (not_le.1 hfl).le
            rw [hidx]; dsimp [pt]
            have hge : (m + 1 : ℝ) ≤ (u - a) * (m + 1 : ℝ) / (b - a) := by
              have : m + 1 ≤ ⌊(u - a) * (m + 1 : ℝ) / (b - a)⌋₊ := Nat.succ_le_of_lt (not_le.1 hfl)
              exact le_trans (by exact_mod_cast this)
                (Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.2 hu.1.le) hm.le) hba.le))
            have hub : u = b := by
              rw [le_div_iff₀ hba] at hge
              have : b - a ≤ u - a := by nlinarith
              linarith [hu.2]
            rw [hub, abs_le]
            have h1 : a + (m : ℝ) * (b - a) / (m + 1 : ℝ) - b = -((b - a) / (m + 1 : ℝ)) := by
              field_simp [hm.ne']; ring
            rw [h1]; constructor <;> linarith [div_nonneg hba.le hm.le]
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
        refine ⟨N, fun m hm => ?_⟩
        rw [Real.dist_eq]
        have hm1 : (b - a) / ε < m + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
        exact (hdiff m).trans_lt ((div_lt_iff₀ (by positivity)).2 (by
          have := (div_lt_iff₀ hε).1 hm1; linarith))
      have hY_lim : Tendsto (fun m => Y (pt m (idx m u))) atTop (𝓝 (Y u)) :=
        (hYcont u (Ioc_subset_Icc_self hu)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
            (Eventually.of_forall fun m => hpt_mem m _ ((min_le_left _ _).trans (Nat.le_succ m))))
      have hYu0 : Y u ≠ 0 := by intro h0; have := hlo u (Ioc_subset_Icc_self hu); rw [h0, abs_zero] at this; linarith
      exact (hY_lim.inv₀ hYu0).mul_const (y u)
  -- Error sum → 0 by uniform continuity of `Y` + `log_abs_taylor1`!
  have herr_lim : Tendsto (fun m : ℕ =>
      |(Real.log |Y b| - Real.log |Y a|) -
        ∑ k ∈ Finset.range (m + 1), (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k))|)
      atTop (𝓝 0) := by
    have htele : ∀ m : ℕ, Real.log |Y b| - Real.log |Y a| =
        ∑ k ∈ Finset.range (m + 1), (Real.log |Y (pt m (k + 1))| - Real.log |Y (pt m k)|) := by
      intro m
      rw [Finset.sum_range_sub (fun k => Real.log |Y (pt m k)|)]
      have hm : (0 : ℝ) < m + 1 := by positivity
      have h0 : pt m 0 = a := by simp [pt]
      have h1 : pt m (m + 1) = b := by dsimp [pt]; push_cast; field_simp [hm.ne']; ring
      rw [h0, h1]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hy_norm : 0 ≤ ∫ r in Ioc a b, ‖y r‖ := integral_nonneg fun _ => norm_nonneg _
    set η : ℝ := min (δ / 2) (ε / (2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1))
    have hη : 0 < η := lt_min (half_pos hδ) (div_pos hε (by positivity))
    obtain ⟨γ, hγ, hγuc⟩ := Metric.uniformContinuousOn_iff.1 hYuc η hη
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / γ)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_abs, htele m, ← Finset.sum_sub_distrib]
    have hstep : (b - a) / (m + 1 : ℝ) < γ := by
      have hm1 : (b - a) / γ < m + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
      exact (div_lt_iff₀ (by positivity)).2 (by have := (div_lt_iff₀ hγ).1 hm1; linarith)
    have hsum_le : |∑ k ∈ Finset.range (m + 1),
        ((Real.log |Y (pt m (k + 1))| - Real.log |Y (pt m k)|) -
          (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k)))| ≤
        (2 / δ ^ 2) * η * (∫ r in Ioc a b, ‖y r‖) := by
      calc |∑ k ∈ Finset.range (m + 1), _|
          ≤ ∑ k ∈ Finset.range (m + 1),
              |(Real.log |Y (pt m (k + 1))| - Real.log |Y (pt m k)|) -
                (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1), (2 / δ ^ 2) * η * ∫ r in Ioc (pt m k) (pt m (k + 1)), ‖y r‖ := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt : k < m + 1 := Finset.mem_range.1 hk
            have hm1 : pt m k ∈ Icc a b := hpt_mem m k hk_lt.le
            have hm2 : pt m (k + 1) ∈ Icc a b := hpt_mem m (k + 1) hk_lt
            have hdist : dist (pt m (k + 1)) (pt m k) < γ := by
              rw [Real.dist_eq]
              have hsub : pt m (k + 1) - pt m k = (b - a) / (m + 1 : ℝ) := by
                dsimp [pt]; push_cast; ring
              rw [hsub, abs_of_pos (div_pos (sub_pos.2 hlt) (by positivity))]
              exact hstep
            have hΔY : |Y (pt m (k + 1)) - Y (pt m k)| < η := by
              simpa [Real.dist_eq] using hγuc _ hm2 _ hm1 hdist
            have h1 := log_abs_taylor1 hδ (hlo _ hm1) (hΔY.le.trans (min_le_left _ _))
            rw [add_sub_cancel, div_eq_inv_mul] at h1
            have hle_pt : pt m k ≤ pt m (k + 1) := by dsimp [pt]; gcongr; exact_mod_cast Nat.le_succ k
            have hΔint : |Y (pt m (k + 1)) - Y (pt m k)| ≤ ∫ r in Ioc (pt m k) (pt m (k + 1)), ‖y r‖ := by
              rw [hYsub _ _ hm1 hm2, intervalIntegral.integral_of_le hle_pt, ← Real.norm_eq_abs]
              exact norm_integral_le_integral_norm _
            calc _ ≤ (2 / δ ^ 2) * (Y (pt m (k + 1)) - Y (pt m k)) ^ 2 := h1
              _ = (2 / δ ^ 2) * |Y (pt m (k + 1)) - Y (pt m k)| * |Y (pt m (k + 1)) - Y (pt m k)| := by
                  rw [mul_assoc, ← sq, sq_abs]
              _ ≤ (2 / δ ^ 2) * η * ∫ r in Ioc (pt m k) (pt m (k + 1)), ‖y r‖ := by
                  have hnon : 0 ≤ 2 / δ ^ 2 := by positivity
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hΔY.le hnon) hΔint (abs_nonneg _) (by positivity)
        _ = (2 / δ ^ 2) * η * ∫ r in Ioc a b, ‖y r‖ := by
            rw [← Finset.mul_sum]
            congr 1
            have hsum_n := intervalIntegral.sum_integral_adjacent_intervals (f := fun r => ‖y r‖)
              (a := pt m) fun k hk => by
                exact (hy.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hab]; exact hpt_mem m k hk.le)
                  (by rw [uIcc_of_le hab]; exact hpt_mem m (k + 1) hk))).norm
            have hm0 : (0 : ℝ) < m + 1 := by positivity
            have h0 : pt m 0 = a := by simp [pt]
            have h1 : pt m (m + 1) = b := by dsimp [pt]; push_cast; field_simp [hm0.ne']; ring
            rw [h0, h1, intervalIntegral.integral_of_le hab] at hsum_n
            rw [← hsum_n]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hle : pt m k ≤ pt m (k + 1) := by dsimp [pt]; gcongr; exact_mod_cast Nat.le_succ k
            exact (intervalIntegral.integral_of_le hle).symm
    have hη_le : η ≤ ε / (2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1) := min_le_right _ _
    have hden_pos : 0 < 2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1 := by positivity
    have hmul : (2 / δ ^ 2) * η * (∫ r in Ioc a b, ‖y r‖) ≤
        (2 / δ ^ 2) * (ε / (2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1)) * (∫ r in Ioc a b, ‖y r‖) := by
      gcongr
    have hlt_eps : (2 / δ ^ 2) * (ε / (2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1)) *
        (∫ r in Ioc a b, ‖y r‖) < ε := by
      rw [show (2 / δ ^ 2) * (ε / (2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1)) *
            (∫ r in Ioc a b, ‖y r‖) =
          ε * ((2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖)) /
            (2 * (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) + 1) by ring,
        div_lt_iff₀ hden_pos]
      nlinarith [show 0 ≤ (2 / δ ^ 2) * (∫ r in Ioc a b, ‖y r‖) by positivity]
    exact hsum_le.trans_lt (hmul.trans_lt hlt_eps)
  have hdiff_lim : Tendsto (fun m : ℕ =>
      |(Real.log |Y b| - Real.log |Y a|) -
        ∑ k ∈ Finset.range (m + 1), (Y (pt m k))⁻¹ * (Y (pt m (k + 1)) - Y (pt m k))|)
      atTop (𝓝 |(Real.log |Y b| - Real.log |Y a|) - ∫ u in a..b, (Y u)⁻¹ * y u|) :=
    (tendsto_const_nhds.sub hmain_lim).abs
  have hzero := tendsto_nhds_unique hdiff_lim herr_lim
  exact sub_eq_zero.1 (abs_eq_zero.1 hzero)

/-! ### 2. Weighted Brownian quadratic variation on the dyadic grid of `GirsanovRiemann` -/

section QV

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- Dyadic weighted quadratic variation sum on `[0, T]` using `Girsanov.grid` and `Girsanov.cells`. -/
def qvSum (B c : ℝ≥0 → Ω → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (cells n),
    c (grid n i) ω * (B (min (grid n (i + 1)) T) ω - B (min (grid n i) T) ω) ^ 2

/-- Clamped dyadic Riemann sum `∑ c(grid n i) * (min (grid n (i+1)) T - min (grid n i) T)`. -/
def dtSum (c : ℝ≥0 → Ω → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (cells n),
    c (grid n i) ω * (((min (grid n (i + 1)) T : ℝ≥0) : ℝ) - (min (grid n i) T : ℝ≥0))

/-- **Mean-square bound for the weighted quadratic variation fluctuation**:
for `hB : IsFilteredPreBrownian B 𝓕 P`, bounded adapted `c` (`|c t ω| ≤ M`), and `T ≤ n`,
`∫ (qvSum B c n T - dtSum c n T)^2 dP ≤ 2 * M^2 * T / 2^n`. -/
theorem integral_sq_qvSum_sub_dtSum_le (hB : IsFilteredPreBrownian B 𝓕 P)
    {c : ℝ≥0 → Ω → ℝ} (hcm : StronglyAdapted 𝓕 c) {M : ℝ} (hM : 0 ≤ M)
    (hcb : ∀ t ω, |c t ω| ≤ M) {T : ℝ≥0} {n : ℕ} (hTn : T ≤ n) :
    ∫ ω, (qvSum B c n T ω - dtSum c n T ω) ^ 2 ∂P ≤ 2 * M ^ 2 * (T : ℝ) / 2 ^ n := by
  let t : ℕ → ℝ≥0 := fun i => min (grid n i) T
  let Δ : ℕ → Ω → ℝ := fun i ω =>
    (B (t (i + 1)) ω - B (t i) ω) ^ 2 - ((t (i + 1) : ℝ) - t i)
  let Z : ℕ → Ω → ℝ := fun i ω => c (grid n i) ω * Δ i ω
  have hle : ∀ i, t i ≤ t (i + 1) := fun i =>
    min_le_min_right T (grid_mono n (Nat.le_succ i))
  have hdiff : ∀ ω, qvSum B c n T ω - dtSum c n T ω = ∑ i ∈ Finset.range (cells n), Z i ω := fun ω => by
    unfold qvSum dtSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Z, Δ, t]; ring
  simp_rw [hdiff]
  have hZm : ∀ i, Measurable (Z i) := fun i => by
    have h1 : Measurable (c (grid n i)) := (hcm (grid n i)).measurable.mono (𝓕.le _) le_rfl
    have h2 : Measurable (fun ω => B (t (i + 1)) ω - B (t i) ω) :=
      ((hB.stronglyAdapted _).measurable.mono (𝓕.le _) le_rfl).sub
        ((hB.stronglyAdapted _).measurable.mono (𝓕.le _) le_rfl)
    exact h1.mul ((h2.pow_const 2).sub measurable_const)
  have hZmem2 : ∀ i, MemLp (Z i) 2 P := fun i => by
    have hΔ2 : MemLp (Δ i) 2 P :=
      MathFin.QuadraticVariationL2.memLp_increment_sq_centered_two hB.toIsPreBrownianReal
        (t i) (t (i + 1)) ((t (i + 1) : ℝ) - t i)
    exact (hΔ2.norm.const_mul M).mono'
      (((hcm (grid n i)).mono (𝓕.le _)).aestronglyMeasurable.mul hΔ2.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hcb _ _) (norm_nonneg _))
  -- Expand `(∑ Z i)^2 = ∑_i (Z i)^2 + ∑_{i ≠ j} Z i * Z j`
  have hprod_int : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) P := fun i j =>
    (hZmem2 i).integrable_mul (hZmem2 j)
  -- Cross terms vanish (`i < j`): `Z i * c (grid n j)` is `𝓕 (t j)`-measurable and independent of `Δ j`!
  have hcross : ∀ i j, i < j → ∫ ω, Z i ω * Z j ω ∂P = 0 := by
    intro i j hij
    --Wait: `c (grid n j)` is `𝓕 (grid n j)`-measurable, NOT `𝓕 (t j)`-measurable if `T < grid n j`!
    -- If `T ≤ grid n j`, then `t j = T = t (j + 1)`, so `Δ j = 0` IDENTICALLY!!
    by_cases hTj : grid n j ≤ T
    · have htj : t j = grid n j := min_eq_left hTj
      have hti1 : t (i + 1) ≤ t j := by
        calc t (i + 1) ≤ grid n (i + 1) := min_le_left _ _
          _ ≤ grid n j := grid_mono n (Nat.succ_le_of_lt hij)
          _ = t j := htj.symm
      have hti0 : t i ≤ t j := (hle i).trans hti1
      have hci : Measurable[𝓕 (t j)] (c (grid n i)) :=
        (hcm (grid n i)).measurable.mono (𝓕.mono ((grid_mono n hij.le).trans_eq htj.symm)) le_rfl
      have hcj : Measurable[𝓕 (t j)] (c (grid n j)) :=
        (hcm (grid n j)).measurable.mono (𝓕.mono htj.symm.le) le_rfl
      have hBi : Measurable[𝓕 (t j)] (fun ω => B (t (i + 1)) ω - B (t i) ω) :=
        ((hB.stronglyAdapted _).measurable.mono (𝓕.mono hti1) le_rfl).sub
          ((hB.stronglyAdapted _).measurable.mono (𝓕.mono hti0) le_rfl)
      have hpref : Measurable[𝓕 (t j)] (fun ω => Z i ω * c (grid n j) ω) :=
        (hci.mul ((hBi.pow_const 2).sub measurable_const)).mul hcj
      have hind := MathFin.ItoIsometryAdapted.adapted_indepFun_increment hB (hle j) hpref
      have hrew : (fun ω => Z i ω * Z j ω) =
          fun ω => (Z i ω * c (grid n j) ω) * ((fun x => x ^ 2 - ((t (j + 1) : ℝ) - t j))
            (B (t (j + 1)) ω - B (t j) ω)) := by funext ω; simp [Z, Δ]; ring
      have hΔm : Measurable (fun ω => B (t (j + 1)) ω - B (t j) ω) :=
        ((hB.stronglyAdapted (t (j + 1))).measurable.mono (𝓕.le _) le_rfl).sub
          ((hB.stronglyAdapted (t j)).measurable.mono (𝓕.le _) le_rfl)
      rw [hrew, hind.integral_mul_comp (g := fun x : ℝ => x ^ 2 - ((t (j + 1) : ℝ) - t j))
        ((continuous_pow 2).sub continuous_const).measurable
        (hpref.mono (𝓕.le _) le_rfl).aestronglyMeasurable hΔm.aemeasurable,
        MathFin.QuadraticVariationL2.integral_increment_centered_mean hB.toIsPreBrownianReal (hle j),
        mul_zero]
    · have hge : T ≤ grid n j := (not_le.1 hTj).le
      have hge1 : T ≤ grid n (j + 1) := hge.trans (grid_mono n (Nat.le_succ j))
      have hge' : (T : ℝ) ≤ grid n j := by exact_mod_cast hge
      have hge1' : (T : ℝ) ≤ grid n (j + 1) := by exact_mod_cast hge1
      have hΔ0 : ∀ ω, Δ j ω = 0 := fun ω => by
        simp [Δ, t, min_eq_right hge, min_eq_right hge1, min_eq_right hge', min_eq_right hge1']
      simp [Z, hΔ0]
  have hdiag : ∀ i, ∫ ω, Z i ω ^ 2 ∂P ≤ 2 * M ^ 2 * ((t (i + 1) : ℝ) - t i) ^ 2 := by
    intro i
    have hpt : ∀ ω, Z i ω ^ 2 ≤ M ^ 2 * (Δ i ω) ^ 2 := fun ω => by
      have hc2 : c (grid n i) ω ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (c (grid n i) ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb _ _) 2
      simp only [Z, mul_pow]
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    have hΔ2_int : Integrable (fun ω => (Δ i ω) ^ 2) P :=
      (MathFin.QuadraticVariationL2.memLp_increment_sq_centered_two hB.toIsPreBrownianReal
        (t i) (t (i + 1)) ((t (i + 1) : ℝ) - t i)).integrable_sq
    calc ∫ ω, Z i ω ^ 2 ∂P
        ≤ ∫ ω, M ^ 2 * (Δ i ω) ^ 2 ∂P :=
          integral_mono (hZmem2 i).integrable_sq (hΔ2_int.const_mul _) hpt
      _ = M ^ 2 * ∫ ω, (Δ i ω) ^ 2 ∂P := integral_const_mul _ _
      _ = M ^ 2 * (2 * ((t (i + 1) : ℝ) - t i) ^ 2) := by
          rw [MathFin.QuadraticVariationL2.integral_increment_sq_centered hB.toIsPreBrownianReal (hle i)]
      _ = 2 * M ^ 2 * ((t (i + 1) : ℝ) - t i) ^ 2 := by ring
  have hexp : ∫ ω, (∑ i ∈ Finset.range (cells n), Z i ω) ^ 2 ∂P =
      ∑ i ∈ Finset.range (cells n), ∫ ω, Z i ω ^ 2 ∂P := by
    have hsq : ∀ ω, (∑ i ∈ Finset.range (cells n), Z i ω) ^ 2 =
        ∑ i ∈ Finset.range (cells n), ∑ j ∈ Finset.range (cells n), Z i ω * Z j ω := fun ω => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod_int i j]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => hprod_int i j,
      Finset.sum_eq_single i (fun j _ hji => by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [show (fun ω => Z i ω * Z j ω) = fun ω => Z j ω * Z i ω by funext ω; ring]
          exact hcross j i hlt
        · exact hcross i j hgt) (fun hi' => absurd hi hi')]
    simp only [sq]
  rw [hexp]
  have hstep : ∀ i, ((t (i + 1) : ℝ) - t i) ≤ 1 / (2 : ℝ) ^ n := fun i => by
    have h1 : ((t (i + 1) : ℝ) - t i) ≤ ((grid n (i + 1) : ℝ) - grid n i) := by
      simp only [t, NNReal.coe_min]
      have hgm : (grid n i : ℝ) ≤ (grid n (i + 1) : ℝ) := by exact_mod_cast grid_mono n (Nat.le_succ i)
      rcases le_total (grid n (i + 1) : ℝ) (T : ℝ) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (hgm.trans h1)]
      · rcases le_total (grid n i : ℝ) (T : ℝ) with h2 | h2
        · rw [min_eq_right h1, min_eq_left h2]; linarith
        · rw [min_eq_right h1, min_eq_right h2]; linarith
    have h2 : ((grid n (i + 1) : ℝ) - grid n i) = 1 / (2 : ℝ) ^ n := by
      simp only [coe_grid]; push_cast; ring
    linarith
  have hsum_dt : ∑ i ∈ Finset.range (cells n), ((t (i + 1) : ℝ) - t i) = (T : ℝ) := by
    have hTn' : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
    rw [Finset.sum_range_sub (fun i => (t i : ℝ))]
    simp [t, grid_zero, grid_cells, min_eq_left (bot_le : (0 : ℝ≥0) ≤ T), min_eq_right hTn']
  calc ∑ i ∈ Finset.range (cells n), ∫ ω, Z i ω ^ 2 ∂P
      ≤ ∑ i ∈ Finset.range (cells n), 2 * M ^ 2 * ((t (i + 1) : ℝ) - t i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hdiag i
    _ ≤ ∑ i ∈ Finset.range (cells n), 2 * M ^ 2 * (1 / (2 : ℝ) ^ n) * ((t (i + 1) : ℝ) - t i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hnn : 0 ≤ (t (i + 1) : ℝ) - t i := sub_nonneg.2 (by exact_mod_cast hle i)
        calc 2 * M ^ 2 * ((t (i + 1) : ℝ) - t i) ^ 2
            = 2 * M ^ 2 * ((t (i + 1) : ℝ) - t i) * ((t (i + 1) : ℝ) - t i) := by ring
          _ ≤ 2 * M ^ 2 * (1 / (2 : ℝ) ^ n) * ((t (i + 1) : ℝ) - t i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hstep i) (by positivity)) hnn
    _ = 2 * M ^ 2 * (1 / (2 : ℝ) ^ n) * ∑ i ∈ Finset.range (cells n), ((t (i + 1) : ℝ) - t i) := by
        rw [← Finset.mul_sum]
    _ = 2 * M ^ 2 * (T : ℝ) / 2 ^ n := by rw [hsum_dt]; ring

/-- Along a subsequence of any subsequence, `qvSum B c (ns (ms k)) T → ∫_0^T c_u du` a.s.,
and `∑ (ΔB_i)^2 → T` a.s. (the `c ≡ 1` case). -/
theorem exists_subseq_ae_tendsto_qv (hB : IsFilteredPreBrownian B 𝓕 P)
    {c : ℝ≥0 → Ω → ℝ} (hcm : StronglyAdapted 𝓕 c) {M : ℝ} (hM : 0 ≤ M)
    (hcb : ∀ t ω, |c t ω| ≤ M) (hcreg : IsRiemannRegular P c)
    (T : ℝ≥0) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂P,
      Tendsto (fun k => qvSum B c (ns (ms k)) T ω) atTop (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), c u.toNNReal ω)) := by
  -- Use `L²` convergence of `qvSum - dtSum → 0` (via `integral_sq_qvSum_sub_dtSum_le`) +
  -- pathwise convergence `dtSum → ∫_0^T c` (via `GirsanovRiemann.tendsto_integral_stepFun`)!
  have hdt_eq : ∀ n : ℕ, T ≤ (n : ℝ≥0) → ∀ ω, dtSum c n T ω = ∫ u in (0 : ℝ)..(T : ℝ), stepFun c n u ω := by
    intro n hTn ω
    have := InteractingSLE.Girsanov.integral_step_eq_sum' (fun i => c (grid n i) ω)
      (m := n) (N := cells n) (t := T) (by rw [grid_cells]; exact hTn)
    simpa [dtSum, stepFun] using this.symm
  have hL2 : Tendsto (fun k => ∫ ω, (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k => 2 * M ^ 2 * (T : ℝ) / 2 ^ ns k)
      (Eventually.of_forall fun k => integral_nonneg fun _ => sq_nonneg _) ?_ ?_
    · filter_upwards [hns.eventually_ge_atTop ⌈(T : ℝ)⌉₊] with k hk
      exact integral_sq_qvSum_sub_dtSum_le hB hcm hM hcb (by
        have : (T : ℝ) ≤ (⌈(T : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        exact_mod_cast this.trans (Nat.cast_le.2 hk))
    · have h2 : Tendsto (fun k => (1 : ℝ) / (2 : ℝ) ^ ns k) atTop (𝓝 0) :=
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hns).congr
          fun k => by simp [one_div]
      simpa [div_eq_mul_inv] using h2.const_mul (2 * M ^ 2 * (T : ℝ))
  -- Extract a subsequence `ms` where `∑_k ∫ (qv - dt)^2 < ∞` (hence `qv - dt → 0` a.s. by Borel-Cantelli / Markov)!
  have hmeas : TendstoInMeasure P (fun k ω => qvSum B c (ns k) T ω - dtSum c (ns k) T ω) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hmark : ∀ k, P {ω | ε ≤ ‖(qvSum B c (ns k) T ω - dtSum c (ns k) T ω) - 0‖} ≤
        ENNReal.ofReal ((∫ ω, (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2 ∂P) / ε ^ 2) := by
      intro k
      have hint : Integrable (fun ω => (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2) P := by
        have hZm : ∀ i, MemLp (fun ω => c (grid (ns k) i) ω *
            ((B (min (grid (ns k) (i + 1)) T) ω - B (min (grid (ns k) i) T) ω) ^ 2 -
              (((min (grid (ns k) (i + 1)) T : ℝ≥0) : ℝ) - min (grid (ns k) i) T))) 2 P := fun i => by
          have hle : min (grid (ns k) i) T ≤ min (grid (ns k) (i + 1)) T :=
            min_le_min_right T (grid_mono (ns k) (Nat.le_succ i))
          have h2 : MemLp (fun ω => (B (min (grid (ns k) (i + 1)) T) ω - B (min (grid (ns k) i) T) ω) ^ 2 -
              (((min (grid (ns k) (i + 1)) T : ℝ≥0) : ℝ) - min (grid (ns k) i) T)) 2 P :=
            MathFin.QuadraticVariationL2.memLp_increment_sq_centered_two hB.toIsPreBrownianReal
              (min (grid (ns k) i) T) (min (grid (ns k) (i + 1)) T) _
          exact (h2.norm.const_mul M).mono'
            (((hcm (grid (ns k) i)).mono (𝓕.le _)).aestronglyMeasurable.mul h2.aestronglyMeasurable)
            (ae_of_all _ fun ω => by
              rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hcb _ _) (norm_nonneg _))
        have hsum := memLp_finsetSum (Finset.range (cells (ns k))) fun i _ => hZm i
        refine hsum.integrable_sq.congr (ae_of_all _ fun ω => ?_)
        simp only [qvSum, dtSum, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hsub : {ω | ε ≤ ‖(qvSum B c (ns k) T ω - dtSum c (ns k) T ω) - 0‖} ⊆
          {ω | ε ^ 2 ≤ (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2} := fun ω hω => by
        simp only [mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
        have := pow_le_pow_left₀ hε.le hω 2; rwa [sq_abs] at this
      calc P {ω | ε ≤ ‖(qvSum B c (ns k) T ω - dtSum c (ns k) T ω) - 0‖}
          ≤ P {ω | ε ^ 2 ≤ (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2} := measure_mono hsub
        _ ≤ ENNReal.ofReal ((∫ ω, (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2 ∂P) / ε ^ 2) := by
            have := mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε ^ 2))
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)] at this
            rw [ENNReal.ofReal_div_of_pos (pow_pos hε 2), ENNReal.le_div_iff_mul_le
              (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hε 2)).ne') (Or.inl ENNReal.ofReal_ne_top)]
            rw [mul_comm]
            exact le_trans (mul_le_mul_of_nonneg_left (measure_mono fun ω hω =>
              ENNReal.ofReal_le_ofReal hω) bot_le) this
    have h0 : Tendsto (fun k => (∫ ω, (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2 ∂P) / ε ^ 2) atTop (𝓝 0) := by
      simpa [zero_div] using hL2.div_const (ε ^ 2)
    have h0' : Tendsto (fun k => ENNReal.ofReal ((∫ ω, (qvSum B c (ns k) T ω - dtSum c (ns k) T ω) ^ 2 ∂P) / ε ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0' (fun _ => bot_le) hmark
  obtain ⟨ms, hmono, hms⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨ms, hmono, ?_⟩
  filter_upwards [hms, hcreg] with ω h1 h2
  have hdt_lim : Tendsto (fun k => dtSum c (ns (ms k)) T ω) atTop
      (𝓝 (∫ u in (0 : ℝ)..(T : ℝ), c u.toNNReal ω)) := by
    have hstep := (InteractingSLE.Girsanov.tendsto_integral_stepFun hcb h2 T id continuous_id).comp
      (hns.comp hmono.tendsto_atTop)
    refine hstep.congr' ?_
    filter_upwards [(hns.comp hmono.tendsto_atTop).eventually_ge_atTop ⌈(T : ℝ)⌉₊] with k hk
    exact (hdt_eq _ (by
      have : (T : ℝ) ≤ ((ns (ms k) : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      exact_mod_cast this) ω).symm
  simpa using (h1.add hdt_lim)

/-! ### 3. Pathwise Itô formula for `Real.log |√k B_t + Y_t|` stopped at `τ ≤ T` -/

set_option maxHeartbeats 800000 in
/-- **Pathwise Itô logarithm identity for `X_t = √k B_t + Y_t` stopped at a bounded stopping time `τ ≤ T`**:
If `X_t = √k B_t + Y_t` with `Y_t = Y_0 + ∫_0^t y_u du` (`IntervalIntegrable y`), `|X_t| ≥ δ > 0`
on `[0, τ]`, and `η_t = 1_{t < τ} * (√k / X_t)` (strongly progressive, bounded, Riemann regular),
then `P`-a.s.:
`Real.log |X_{τ}| - Real.log |X_0|
   = stochIntegral P 𝓕 B η T + ∫_0^{τ} X_u⁻¹ * y_u du - (k / 2) * ∫_0^{τ} X_u⁻² du`. -/
theorem log_abs_ito_ae (hB : IsFilteredPreBrownian B 𝓕 P) (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → ℝ} {y : ℝ → Ω → ℝ} {τ : Ω → ℝ≥0}
    (hτT : ∀ ω, τ ω ≤ T)
    (hY_ad : StronglyAdapted 𝓕 Y)
    (hτ_st : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | τ ω ≤ t})
    (hY_int : ∀ᵐ ω ∂P, IntervalIntegrable (y · ω) volume 0 T ∧
      ∀ t : ℝ≥0, t ≤ τ ω → Y t ω = Y 0 ω + ∫ r in (0 : ℝ)..(t : ℝ), y r ω)
    (hgap : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → δ ≤ |√k * B t ω + Y t ω|)
    {η : ℝ≥0 → Ω → ℝ} (hηp : IsStronglyProgressive 𝓕 η) {Cη : ℝ} (hηb : ∀ t ω, |η t ω| ≤ Cη)
    (hηreg : IsRiemannRegular P η)
    (hη_lt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < τ ω → η t ω = √k / (√k * B t ω + Y t ω))
    (hη_gt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω < t → η t ω = 0) :
    ∀ᵐ ω ∂P, Real.log |√k * B (τ ω) ω + Y (τ ω) ω| - Real.log |√k * B 0 ω + Y 0 ω| =
      stochIntegral P 𝓕 B η T ω +
        (∫ u in (0 : ℝ)..(τ ω : ℝ), (√k * B u.toNNReal ω + Y u.toNNReal ω)⁻¹ * y u ω) -
        (k / 2) * ∫ u in (0 : ℝ)..(τ ω : ℝ), (√k * B u.toNNReal ω + Y u.toNNReal ω)⁻¹ ^ 2 := by
  -- Define `c_t = η_t^2 / 2` (actually `η_t^2 = 1_{t < τ} * k / X_t^2`, so `(1/2) * qvSum B (η^2) → (k/2) ∫_0^τ X^{-2}`)!
  let c : ℝ≥0 → Ω → ℝ := fun t ω => η t ω ^ 2
  have hcm : StronglyAdapted 𝓕 c := fun t => (hηp.stronglyAdapted t).pow 2
  have hcb : ∀ t ω, |c t ω| ≤ Cη ^ 2 := fun t ω => by
    simp only [c, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hηb t ω) 2
  have hcreg : IsRiemannRegular P c := by
    filter_upwards [hηreg] with ω hω
    filter_upwards [hω] with u hu using (continuous_pow 2).continuousAt.comp_continuousWithinAt hu
  -- Extract a common subsequence `ns` where:
  -- (1) `riemannSum B η (ns j) T → stochIntegral P 𝓕 B η T` a.s.
  -- (2) `qvSum B c (ns j) T → ∫_0^T c_u du` a.s.
  -- (3) `qvSum B 1 (ns j) T → T` a.s.
  obtain ⟨ns1, hns1, hlim1⟩ := InteractingSLE.Girsanov.exists_subseq_ae_tendsto hB
    hηp.stronglyAdapted hηb hηreg T id tendsto_id
  obtain ⟨ns2, hns2, hlim2⟩ := exists_subseq_ae_tendsto_qv hB hcm (sq_nonneg Cη) hcb hcreg T
    ns1 hns1.tendsto_atTop
  obtain ⟨ns3, hns3, hlim3⟩ := exists_subseq_ae_tendsto_qv hB
    (c := fun _ _ => (1 : ℝ)) (fun _ => stronglyMeasurable_const) zero_le_one
    (fun _ _ => by simp) (ae_of_all _ fun _ => ae_of_all _ fun _ => continuousWithinAt_const) T
    (fun j => ns1 (ns2 j)) (hns1.comp hns2).tendsto_atTop
  let seq : ℕ → ℕ := fun j => ns1 (ns2 (ns3 j))
  have hseq : Tendsto seq atTop atTop := (hns1.comp (hns2.comp hns3)).tendsto_atTop
  filter_upwards [hBc, hY_int, hgap, hη_lt, hη_gt, hlim1, hlim2, hlim3] with
    ω hBω ⟨hy_int, hYeq⟩ hgapω hηlt hηgt ⟨hstoch, _, _⟩ hqv hqv1
  -- Work pathwise for this fixed `ω`!
  set τ₀ := τ ω
  have hτ₀T : τ₀ ≤ T := hτT ω
  set X : ℝ≥0 → ℝ := fun t => √k * B t ω + Y t ω
  have hYcont : ContinuousOn (fun u : ℝ => Y u.toNNReal ω) (Icc 0 (τ₀ : ℝ)) := by
    have hp : ContinuousOn (fun u : ℝ => Y 0 ω + ∫ r in (0 : ℝ)..u, y r ω) (uIcc 0 (τ₀ : ℝ)) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le τ₀.coe_nonneg]
            exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg).1
              (hy_int.mono_set (uIcc_subset_uIcc_left (by
                rw [uIcc_of_le T.coe_nonneg]; exact ⟨τ₀.coe_nonneg, by exact_mod_cast hτ₀T⟩)))).congr_set_ae
              Ioc_ae_eq_Icc.symm))
    rw [uIcc_of_le τ₀.coe_nonneg] at hp
    refine hp.congr fun u hu => ?_
    have hut : u.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hu.2
    rw [hYeq u.toNNReal hut, Real.coe_toNNReal u hu.1]
  have hXcont : ContinuousOn (fun u : ℝ => X u.toNNReal) (Icc 0 (τ₀ : ℝ)) :=
    (continuousOn_const.mul ((hBω.comp continuous_real_toNNReal).continuousOn)).add hYcont
  have hB_uc : UniformContinuousOn (fun u : ℝ => B u.toNNReal ω) (Icc 0 (T : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hBω.comp continuous_real_toNNReal).continuousOn
  have hY_uc : UniformContinuousOn (fun u : ℝ => Y u.toNNReal ω) (Icc 0 (τ₀ : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hYcont
  -- Split `Real.log |X τ₀| - Real.log |X 0|` along the clamped grid `s j i := min (grid (seq j) i) τ₀`!
  -- Wait: for `i` with `grid (seq j) i < τ₀ ≤ grid (seq j) (i + 1)`, there is AT MOST ONE boundary cell
  -- straddling `τ₀`! On all cells with `grid (seq j) (i + 1) ≤ τ₀`, `min (grid (seq j) ·) T` = `grid (seq j) ·`,
  -- and on all cells with `τ₀ ≤ grid (seq j) i`, `η (grid (seq j) i) ω = 0`!
  -- Because `B` and `Y` are continuous, the single straddling cell contributes `O(|ΔB| + |ΔY|) → 0`!
  have hqv_lim : Tendsto (fun j => qvSum B c (seq j) T ω) atTop
      (𝓝 (k * ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ ^ 2)) := by
    have h1 := hqv.comp hns3.tendsto_atTop
    have hEq_int : ∫ u in (0 : ℝ)..(T : ℝ), c u.toNNReal ω =
        k * ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ ^ 2 := by
      have hsub : IntervalIntegrable (fun u : ℝ => c u.toNNReal ω) volume 0 (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
        refine (integrableOn_const (C := Cη ^ 2) (hs := measure_Ioc_lt_top.ne)).mono'
          (((measurable_time_of_progressive hηp ω).pow_const 2).aestronglyMeasurable)
          (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hcb u.toNNReal ω)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hsub.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨τ₀.coe_nonneg, by exact_mod_cast hτ₀T⟩)))
        (hsub.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨τ₀.coe_nonneg, by exact_mod_cast hτ₀T⟩)))
      rw [← hsplit]
      have hzero : ∫ u in (τ₀ : ℝ)..(T : ℝ), c u.toNNReal ω = 0 := by
        rw [intervalIntegral.integral_of_le (by exact_mod_cast hτ₀T)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        have hgt : τ₀ < u.toNNReal := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (τ₀.coe_nonneg.trans hu.1.le)]; exact hu.1
        simp [c, hηgt u.toNNReal hgt]
      rw [hzero, add_zero, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le τ₀.coe_nonneg, intervalIntegral.integral_of_le τ₀.coe_nonneg]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_ne_real (τ₀ : ℝ)] with u hne hu
      have hlt : u.toNNReal < τ₀ := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu.1.le]; exact lt_of_le_of_ne hu.2 hne
      simp only [c, hηlt u.toNNReal hlt, div_pow, Real.sq_sqrt hk.le, X, inv_pow]; ring
    rwa [hEq_int] at h1
  have hstoch_lim : Tendsto (fun j => riemannSum B η (seq j) T ω) atTop (𝓝 (stochIntegral P 𝓕 B η T ω)) :=
    hstoch.comp (hns2.comp hns3).tendsto_atTop
  -- Now compare `Real.log |X τ₀| - Real.log |X 0|` with
  -- `riemannSum B η (seq j) T ω - (1/2) * qvSum B c (seq j) T ω + ∫_0^{τ₀} X_u⁻¹ * y_u du`!
  -- For each `j` with `T ≤ seq j`, let `s i := min (grid (seq j) i) τ₀` and `t i := min (grid (seq j) i) T`.
  -- Notice:
  -- (a) On every cell `i` with `grid (seq j) (i+1) ≤ τ₀`: `s i = t i = grid (seq j) i < τ₀`,
  --     `s (i+1) = t (i+1) = grid (seq j) (i+1) ≤ τ₀`, `η (grid (seq j) i) ω = √k / X (s i)`,
  --     and by `log_abs_taylor2` + `log_abs_integral_sub`:
  --     `log |X (s (i+1))| - log |X (s i)| = η_i ΔB_i - (1/2) c_i (ΔB_i)^2 + R_i + ∫_{s i}^{s (i+1)} (√k B (s (i+1)) + Y u)⁻¹ y u du`!
  -- (b) On every cell `i` with `τ₀ ≤ grid (seq j) i`: `s i = s (i+1) = τ₀`, `η (grid (seq j) i) ω = 0`, `c (grid (seq j) i) ω = 0`!
  -- (c) On the AT MOST ONE straddling cell `i*` with `grid (seq j) i* < τ₀ < grid (seq j) (i* + 1)`:
  --     every term is `O(sup_{|u-v| ≤ 2^{-seq j}} (|B u - B v| + |Y u - Y v|) + ∫_{s i*}^{τ₀} |y u| du) → 0`!
  have hdiff_zero : Tendsto (fun j =>
      (Real.log |X τ₀| - Real.log |X 0|) -
      (riemannSum B η (seq j) T ω - (1 / 2) * qvSum B c (seq j) T ω +
        ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ * y u ω)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose mesh fine enough so that:
    -- 1. `√k * |B u - B v| ≤ δ / 4` on `|u - v| ≤ 2^{-m}` (so Taylor2 and `|√k B(s_{i+1}) + Y u| ≥ δ/2` apply!)
    -- 2. All 4 error terms (straddling cell, cubic Taylor remainder, `B(s_{i+1}) - B u` drift error) sum to `< ε`!
    have hsqk : 0 < √k := Real.sqrt_pos.2 hk
    -- Bound on `∑ (ΔB_i)^2` along `seq j` (since `hqv1 → T`):
    have hqv1_bd : ∀ᶠ j in atTop, qvSum B (fun _ _ => 1) (seq j) T ω ≤ (T : ℝ) + 1 := by
      have h1 : ∫ u in (0 : ℝ)..(T : ℝ), (1 : ℝ) = (T : ℝ) := by simp
      rw [h1] at hqv1
      exact hqv1.eventually (gt_mem_nhds (by linarith)) |>.mono fun _ h => h.le
    -- Dominated convergence for the `y`-drift term with `B` evaluated at the right endpoint `s_{i+1}`:
    let rightGrid (m : ℕ) (u : ℝ) : ℝ≥0 := min (grid m (stepIdx m u + 1)) τ₀
    have hy_dom : Tendsto (fun j : ℕ =>
        ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ),
          ((√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω)⁻¹ - (X u.toNNReal)⁻¹) * y u ω)
        atTop (𝓝 0) := by
      have hyIoc : IntegrableOn (y · ω) (Ioc (0 : ℝ) (τ₀ : ℝ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg).1
          (hy_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨τ₀.coe_nonneg, by exact_mod_cast hτ₀T⟩)))
      obtain ⟨γ0, hγ0, hB_γ0⟩ := Metric.uniformContinuousOn_iff.1 hB_uc (δ / (2 * √k)) (by positivity)
      have hev_small : ∀ᶠ j in atTop, (1 : ℝ) / 2 ^ seq j < γ0 := by
        have h2 : Tendsto (fun j => (1 : ℝ) / 2 ^ seq j) atTop (𝓝 0) :=
          ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hseq).congr
            fun _ => by simp [one_div]
        exact h2.eventually (gt_mem_nhds hγ0)
      have hdom : Tendsto (fun j => ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ),
          ((√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω)⁻¹ - (X u.toNNReal)⁻¹) * y u ω)
          atTop (𝓝 (∫ _u in Ioc (0 : ℝ) (τ₀ : ℝ), (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun u => (3 / δ) * ‖y u ω‖) ?_ ?_ (hyIoc.norm.const_mul (3 / δ)) ?_
        · refine Eventually.of_forall fun j => ?_
          have hm1 : Measurable fun u : ℝ => rightGrid (seq j) u :=
            ((measurable_from_nat (f := fun i => grid (seq j) (i + 1))).comp (measurable_stepIdx (seq j))).min
              measurable_const
          have hm2 : Measurable fun u : ℝ => B (rightGrid (seq j) u) ω := hBω.measurable.comp hm1
          have hmY : AEMeasurable (fun u : ℝ => Y u.toNNReal ω) (volume.restrict (Ioc 0 (τ₀ : ℝ))) :=
            (hYcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
          have hmX : AEMeasurable (fun u : ℝ => X u.toNNReal) (volume.restrict (Ioc 0 (τ₀ : ℝ))) :=
            (hXcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
          exact (((hm2.aemeasurable.const_mul √k).add hmY).inv.sub hmX.inv).aestronglyMeasurable.mul
            hyIoc.aestronglyMeasurable
        · filter_upwards [hev_small] with j hj
          refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
          have hu_mem : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1.le, hu.2.trans (by exact_mod_cast hτ₀T)⟩
          have hr_mem : ((rightGrid (seq j) u : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) :=
            ⟨(rightGrid (seq j) u).coe_nonneg, (by exact_mod_cast (min_le_right _ _ : rightGrid (seq j) u ≤ τ₀).trans hτ₀T)⟩
          have hdist_u : dist ((rightGrid (seq j) u : ℝ≥0) : ℝ) u < γ0 := by
            rw [Real.dist_eq]
            have h1 : u ≤ ((rightGrid (seq j) u : ℝ≥0) : ℝ) := by
              simp only [rightGrid, NNReal.coe_min, le_min_iff]
              refine ⟨?_, hu.2⟩
              have := lt_coe_grid_stepIdx_add (n := seq j) u
              have hstep_eq : ((grid (seq j) (stepIdx (seq j) u + 1) : ℝ≥0) : ℝ) =
                  ((grid (seq j) (stepIdx (seq j) u) : ℝ≥0) : ℝ) + 1 / 2 ^ seq j := by
                simp only [coe_grid]; push_cast; ring
              linarith
            have h2 : ((rightGrid (seq j) u : ℝ≥0) : ℝ) - u ≤ 1 / 2 ^ seq j := by
              have hle1 : ((rightGrid (seq j) u : ℝ≥0) : ℝ) ≤ ((grid (seq j) (stepIdx (seq j) u + 1) : ℝ≥0) : ℝ) := by
                exact_mod_cast min_le_left _ _
              have hstep_eq : ((grid (seq j) (stepIdx (seq j) u + 1) : ℝ≥0) : ℝ) =
                  ((grid (seq j) (stepIdx (seq j) u) : ℝ≥0) : ℝ) + 1 / 2 ^ seq j := by
                simp only [coe_grid]; push_cast; ring
              have hle2 := coe_grid_stepIdx_le (n := seq j) hu.1.le
              linarith
            rw [abs_of_nonneg (sub_nonneg.2 h1)]
            exact h2.trans_lt hj
          have hBdiff : |B (rightGrid (seq j) u) ω - B u.toNNReal ω| < δ / (2 * √k) := by
            have := hB_γ0 _ hr_mem _ hu_mem hdist_u
            simpa [Real.dist_eq, Real.toNNReal_coe] using this
          have hXu : δ ≤ |X u.toNNReal| := hgapω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
          have hXu' : δ / 2 ≤ |√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω| := by
            have hsub : |(√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω) - X u.toNNReal| ≤ δ / 2 := by
              have : (√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω) - X u.toNNReal =
                  √k * (B (rightGrid (seq j) u) ω - B u.toNNReal ω) := by simp [X]; ring
              rw [this, abs_mul, abs_of_pos hsqk]
              have := (lt_div_iff₀' (by positivity : 0 < 2 * √k)).1 hBdiff
              linarith
            have := abs_sub_abs_le_abs_sub (X u.toNNReal) (√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω)
            rw [abs_sub_comm] at this; linarith
          rw [norm_mul, Real.norm_eq_abs]
          have hinv_bd : |(√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω)⁻¹ - (X u.toNNReal)⁻¹| ≤ 3 / δ := by
            calc _ ≤ |(√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω)⁻¹| + |(X u.toNNReal)⁻¹| := abs_sub _ _
              _ = |√k * B (rightGrid (seq j) u) ω + Y u.toNNReal ω|⁻¹ + |X u.toNNReal|⁻¹ := by rw [abs_inv, abs_inv]
              _ ≤ (δ / 2)⁻¹ + δ⁻¹ := add_le_add (inv_anti₀ (half_pos hδ) hXu') (inv_anti₀ hδ hXu)
              _ = 3 / δ := by field_simp [hδ.ne']; ring
          exact mul_le_mul_of_nonneg_right hinv_bd (norm_nonneg _)
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
          have hrg : Tendsto (fun j => rightGrid (seq j) u) atTop (𝓝 u.toNNReal) := by
            have h1 : Tendsto (fun j => ((rightGrid (seq j) u : ℝ≥0) : ℝ)) atTop (𝓝 u) := by
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
                (by
                  have h2 : Tendsto (fun j => u + (1 : ℝ) / 2 ^ seq j) atTop (𝓝 (u + 0)) :=
                    tendsto_const_nhds.add (((tendsto_inv_atTop_zero.comp
                      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hseq).congr fun _ => by simp [one_div])
                  simpa using h2) (fun j => ?_) (fun j => ?_)
              · simp only [rightGrid, NNReal.coe_min, le_min_iff]
                refine ⟨?_, hu.2⟩
                have := lt_coe_grid_stepIdx_add (n := seq j) u
                have hstep_eq : ((grid (seq j) (stepIdx (seq j) u + 1) : ℝ≥0) : ℝ) =
                    ((grid (seq j) (stepIdx (seq j) u) : ℝ≥0) : ℝ) + 1 / 2 ^ seq j := by
                  simp only [coe_grid]; push_cast; ring
                linarith
              · have hle1 : ((rightGrid (seq j) u : ℝ≥0) : ℝ) ≤ ((grid (seq j) (stepIdx (seq j) u + 1) : ℝ≥0) : ℝ) := by
                  exact_mod_cast min_le_left _ _
                have hstep_eq : ((grid (seq j) (stepIdx (seq j) u + 1) : ℝ≥0) : ℝ) =
                    ((grid (seq j) (stepIdx (seq j) u) : ℝ≥0) : ℝ) + 1 / 2 ^ seq j := by
                  simp only [coe_grid]; push_cast; ring
                have hle2 := coe_grid_stepIdx_le (n := seq j) hu.1.le
                simp only [one_div] at hstep_eq ⊢; linarith
            have := (continuous_real_toNNReal.tendsto u).comp h1
            simpa [Function.comp_def, Real.toNNReal_coe] using this
          have hBlim : Tendsto (fun j => B (rightGrid (seq j) u) ω) atTop (𝓝 (B u.toNNReal ω)) :=
            (hBω.tendsto _).comp hrg
          have hX0 : X u.toNNReal ≠ 0 := by
            intro h0; have := hgapω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
            rw [show √k * B u.toNNReal ω + Y u.toNNReal ω = 0 from h0, abs_zero] at this; linarith
          have hinv_lim := ((hBlim.const_mul √k).add tendsto_const_nhds).inv₀ hX0
          have hsub_lim := (hinv_lim.sub (tendsto_const_nhds (x := (X u.toNNReal)⁻¹))).mul_const (y u ω)
          simpa [X] using hsub_lim
      simpa [integral_zero] using hdom
    -- Now pick `N` large enough for all 4 bounds simultaneously!
    have hε4 : 0 < ε / 4 := by linarith
    have hCη0 : 0 ≤ Cη := (abs_nonneg _).trans (hηb 0 ω)
    obtain ⟨γB, hγB, hB_γ⟩ := Metric.uniformContinuousOn_iff.1 hB_uc
      (min (δ / (4 * √k)) (min (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1))
        (min (ε / (8 * (√k / δ + Cη) + 1)) (min 1 (ε / (8 * (Cη ^ 2 / 2) + 1))))))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min one_pos (by positivity)))))
    obtain ⟨γY, hγY, hY_γ⟩ := Metric.uniformContinuousOn_iff.1 hY_uc
      (min (δ / 4) (ε / (8 * (2 / δ) + 1))) (lt_min (by positivity) (by positivity))
    -- Also require `∫_{Ioc (τ₀ - 2^{-seq j}) τ₀} |y u ω| du < ε * δ / 16` for the straddling cell!
    have hy_tail : Tendsto (fun j : ℕ => ∫ u in Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ), ‖y u ω‖)
        atTop (𝓝 0) := by
      have hyIoc : IntegrableOn (y · ω) (Ioc (0 : ℝ) (τ₀ : ℝ)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg).1
          (hy_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨τ₀.coe_nonneg, by exact_mod_cast hτ₀T⟩)))
      have h0 : (∫ u in Ioc (0 : ℝ) (τ₀ : ℝ), (0 : ℝ)) = 0 := integral_zero _ _
      conv_rhs => rw [← h0]
      have hrew : ∀ j, ∫ u in Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ), ‖y u ω‖ =
          ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ), (Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ)).indicator (fun r => ‖y r ω‖) u := by
        intro j
        rw [setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.2 (Ioc_subset_Ioc_left (le_max_left _ _))]
      rw [show (fun j => ∫ u in Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ), ‖y u ω‖) =
        fun j => ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ), (Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ)).indicator (fun r => ‖y r ω‖) u
        from funext hrew]
      refine tendsto_integral_of_dominated_convergence (fun u => ‖y u ω‖)
        (fun j => hyIoc.norm.aestronglyMeasurable.indicator measurableSet_Ioc)
        hyIoc.norm (fun j => ae_of_all _ fun u => by
          by_cases h : u ∈ Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ)
          · rw [Set.indicator_of_mem h, norm_norm]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_ne_real (τ₀ : ℝ))] with u hu hne
      have hu_lt : u < (τ₀ : ℝ) := lt_of_le_of_ne hu.2 hne
      have h2 : Tendsto (fun j => (1 : ℝ) / 2 ^ seq j) atTop (𝓝 0) :=
        ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hseq).congr
          fun _ => by simp [one_div]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.2 hu_lt))] with j hj
      have hnot : u ∉ Ioc (max 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)) (τ₀ : ℝ) := fun h => by
        have := (le_max_right 0 ((τ₀ : ℝ) - 1 / 2 ^ seq j)).trans_lt h.1; linarith
      rw [Set.indicator_of_notMem hnot]
    have hev_all := ((hseq.eventually_ge_atTop (⌈(T : ℝ)⌉₊ + 1)).and
      ((hqv1_bd).and
      ((((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hseq).eventually
          (gt_mem_nhds (lt_min hγB hγY))).and
      ((eventually_atTop.2 ((Metric.tendsto_atTop.1 hy_dom) (ε / 4) hε4)).and
       (eventually_atTop.2 ((Metric.tendsto_atTop.1 hy_tail) (ε * δ / 16) (by positivity)))))))
    -- Extract the threshold `N` and assemble the cell-by-cell bound!
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev_all
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨hTn, hqv1_j, hmesh, hdom_j, htail_j⟩ := hN j hj
    have hTn' : T ≤ (seq j : ℝ≥0) := by
      have : (T : ℝ) ≤ (⌈(T : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast this.trans (Nat.cast_le.2 ((Nat.le_succ _).trans hTn))
    have hτn' : τ₀ ≤ (seq j : ℝ≥0) := hτ₀T.trans hTn'
    have hstep_lt : (1 : ℝ) / 2 ^ seq j < min γB γY := by simpa [one_div] using hmesh
    -- Telescope `Real.log |X τ₀| - Real.log |X 0|` on `s i = min (grid (seq j) i) τ₀`!
    let m := seq j
    let s : ℕ → ℝ≥0 := fun i => min (grid m i) τ₀
    let t : ℕ → ℝ≥0 := fun i => min (grid m i) T
    have htele : Real.log |X τ₀| - Real.log |X 0| =
        ∑ i ∈ Finset.range (cells m), (Real.log |X (s (i + 1))| - Real.log |X (s i)|) := by
      rw [Finset.sum_range_sub (fun i => Real.log |X (s i)|)]
      simp only [s, grid_zero, grid_cells,
        min_eq_right (show τ₀ ≤ (m : ℝ≥0) from hτn')]
      rw [show min (0 : ℝ≥0) τ₀ = 0 from min_eq_left (bot_le : (0 : ℝ≥0) ≤ τ₀)]
    -- Also write `∫ u in 0..τ₀, (√k B (rightGrid m u) + Y u)⁻¹ y u = ∑_i ∫_{s i}^{s (i+1)} (√k B (s (i+1)) + Y u)⁻¹ y u`!
    have hY_cell : ∀ i ∈ Finset.range (cells m),
        Real.log |√k * B (s (i + 1)) ω + Y (s (i + 1)) ω| -
          Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| =
        ∫ u in (s i : ℝ)..(s (i + 1) : ℝ),
          (√k * B (s (i + 1)) ω + Y u.toNNReal ω)⁻¹ * y u ω := by
      intro i _
      have hle : (s i : ℝ) ≤ (s (i + 1) : ℝ) := by
        exact_mod_cast min_le_min_right τ₀ (grid_mono m (Nat.le_succ i))
      have hsi_τ : s i ≤ τ₀ := min_le_right _ _
      have hsi1_τ : s (i + 1) ≤ τ₀ := min_le_right _ _
      have hdist_s : dist (s (i + 1) : ℝ) (s i : ℝ) < γB := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
        have h1 : (s (i + 1) : ℝ) - (s i : ℝ) ≤ 1 / 2 ^ m := by
          have hgm : (grid m i : ℝ) ≤ (grid m (i + 1) : ℝ) := by exact_mod_cast grid_mono m (Nat.le_succ i)
          have hdiff_g : (grid m (i + 1) : ℝ) - (grid m i : ℝ) = 1 / 2 ^ m := by
            simp only [coe_grid]; push_cast; ring
          simp only [s, NNReal.coe_min]
          rcases le_total (grid m (i + 1) : ℝ) (τ₀ : ℝ) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (hgm.trans h1), hdiff_g]
          · rcases le_total (grid m i : ℝ) (τ₀ : ℝ) with h2 | h2
            · rw [min_eq_right h1, min_eq_left h2]; linarith
            · rw [min_eq_right h1, min_eq_right h2]; linarith [show (0 : ℝ) ≤ 1 / 2 ^ m by positivity]
        exact h1.trans_lt (hstep_lt.trans_le (min_le_left _ _))
      have hYint_i : IntervalIntegrable (y · ω) volume (s i : ℝ) (s (i + 1) : ℝ) :=
        hy_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(s i).coe_nonneg, by exact_mod_cast hsi_τ.trans hτ₀T⟩)
          (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(s (i + 1)).coe_nonneg, by exact_mod_cast hsi1_τ.trans hτ₀T⟩))
      refine (log_abs_integral_sub hle (half_pos hδ) hYint_i (Y := fun u => √k * B (s (i + 1)) ω + Y u.toNNReal ω)
        (fun u hu => ?_) (fun u hu => ?_)).trans (by simp [Real.toNNReal_coe]) |> fun h => by
          simpa [Real.toNNReal_coe] using h
      · have hut : u.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (by exact_mod_cast hsi1_τ))
        have h1 := hYeq u.toNNReal hut
        have h2 := hYeq (s i) hsi_τ
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (hy_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(s i).coe_nonneg, by exact_mod_cast hsi_τ.trans hτ₀T⟩)))
          (hy_int.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(s i).coe_nonneg, by exact_mod_cast hsi_τ.trans hτ₀T⟩)
            (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(s i).coe_nonneg.trans hu.1, (hu.2.trans (by exact_mod_cast hsi1_τ.trans hτ₀T))⟩)))
        rw [Real.coe_toNNReal u ((s i).coe_nonneg.trans hu.1)] at h1
        simp only [Real.toNNReal_coe]
        rw [h1, h2, ← h3]; ring
      · have hut : u.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (by exact_mod_cast hsi1_τ))
        have hXu : δ ≤ |X u.toNNReal| := hgapω u.toNNReal hut
        have hdist_u : dist (s (i + 1) : ℝ) u < γB := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.2)]
          exact lt_of_le_of_lt (sub_le_sub_left hu.1 _) (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)] using hdist_s)
        have hBd := hB_γ (s (i + 1) : ℝ) ⟨(s (i + 1)).coe_nonneg, by exact_mod_cast hsi1_τ.trans hτ₀T⟩
          u ⟨(s i).coe_nonneg.trans hu.1, hu.2.trans (by exact_mod_cast hsi1_τ.trans hτ₀T)⟩ hdist_u
        simp only [Real.dist_eq, Real.toNNReal_coe] at hBd
        have hBd1 : |B (s (i + 1)) ω - B u.toNNReal ω| ≤ δ / (4 * √k) := hBd.le.trans (min_le_left _ _)
        have hdiff_X : |(√k * B (s (i + 1)) ω + Y u.toNNReal ω) - X u.toNNReal| ≤ δ / 4 := by
          have : (√k * B (s (i + 1)) ω + Y u.toNNReal ω) - X u.toNNReal =
              √k * (B (s (i + 1)) ω - B u.toNNReal ω) := by simp [X]; ring
          rw [this, abs_mul, abs_of_pos hsqk]
          have h1 := (le_div_iff₀' (by positivity : 0 < 4 * √k)).1 hBd1
          linarith [show 4 * √k * |B (s (i + 1)) ω - B u.toNNReal ω| =
            4 * (√k * |B (s (i + 1)) ω - B u.toNNReal ω|) by ring]
        have := abs_sub_abs_le_abs_sub (X u.toNNReal) (√k * B (s (i + 1)) ω + Y u.toNNReal ω)
        rw [abs_sub_comm] at this; linarith
    -- Split the range `cells m` into interior cells (`grid m (i + 1) ≤ τ₀`), post-`τ₀` cells (`τ₀ ≤ grid m i`),
    -- and the at-most-one straddling cell (`grid m i < τ₀ < grid m (i + 1)`):
    -- Sum of `∫_{s i}^{s (i+1)} (√k B (s (i+1)) + Y u)⁻¹ y u` equals `∫_{Ioc 0 τ₀} (√k B (rightGrid m u) + Y u)⁻¹ y u`!
    have hY_sum_eq : ∑ i ∈ Finset.range (cells m),
        ∫ u in (s i : ℝ)..(s (i + 1) : ℝ), (√k * B (s (i + 1)) ω + Y u.toNNReal ω)⁻¹ * y u ω =
        ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ), (√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ * y u ω := by
      have hcell : ∀ i ∈ Finset.range (cells m),
          ∫ u in (s i : ℝ)..(s (i + 1) : ℝ), (√k * B (s (i + 1)) ω + Y u.toNNReal ω)⁻¹ * y u ω =
          ∫ u in (s i : ℝ)..(s (i + 1) : ℝ), (√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ * y u ω := by
        intro i _
        have hle : (s i : ℝ) ≤ (s (i + 1) : ℝ) := by
          exact_mod_cast min_le_min_right τ₀ (grid_mono m (Nat.le_succ i))
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
        by_cases hge : τ₀ ≤ grid m i
        · simp [s, min_eq_right hge, min_eq_right (hge.trans (grid_mono m (Nat.le_succ i)))]
        · have hlt_i : grid m i < τ₀ := not_le.1 hge
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [ae_ne_real (grid m (i + 1) : ℝ)] with u hne hu
          have hsi : (s i : ℝ) = (grid m i : ℝ) := by simp [s, min_eq_left hlt_i.le]
          have hu_gt : (grid m i : ℝ) < u := hsi ▸ hu.1
          have hu_lt : u < (grid m (i + 1) : ℝ) := lt_of_le_of_ne
            (hu.2.trans (by exact_mod_cast min_le_left _ _)) hne
          have hfl : stepIdx m u = i := by
            have hu0 : 0 ≤ u := (s i).coe_nonneg.trans hu.1.le
            unfold stepIdx
            rw [Nat.floor_eq_iff (by positivity)]
            rw [coe_grid] at hu_gt hu_lt
            have h2 : (0 : ℝ) < 2 ^ m := by positivity
            constructor
            · exact ((div_lt_iff₀ h2).1 hu_gt).le
            · have h1 := (lt_div_iff₀ h2).1 hu_lt; push_cast at h1 ⊢; linarith
          simp only [rightGrid, hfl, s]
      rw [Finset.sum_congr rfl hcell]
      have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (n := cells m)
        (f := fun u => (√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ * y u ω) (a := fun i => (s i : ℝ))
        (fun i hi => by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast min_le_min_right τ₀ (grid_mono m (Nat.le_succ i)))]
          have hyIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).1 hy_int
          have hsub : Ioc (s i : ℝ) (s (i + 1) : ℝ) ⊆ Ioc 0 (T : ℝ) :=
            Ioc_subset_Ioc (s i).coe_nonneg (by exact_mod_cast (min_le_right _ _ : s (i + 1) ≤ τ₀).trans hτ₀T)
          have hlt_i : grid m i < τ₀ ∨ τ₀ ≤ grid m i := lt_or_ge _ _
          rcases hlt_i with hlt' | hge'
          · refine ((hyIoc.mono_set hsub).norm.const_mul (2 / δ)).mono' ?_ ?_
            · have hm1 : Measurable fun u : ℝ => rightGrid m u :=
                ((measurable_from_nat (f := fun r => grid m (r + 1))).comp (measurable_stepIdx m)).min measurable_const
              have hmY : AEMeasurable (fun u : ℝ => Y u.toNNReal ω) (volume.restrict (Ioc (s i : ℝ) (s (i + 1) : ℝ))) :=
                (hYcont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc (s i).coe_nonneg (by exact_mod_cast min_le_right _ _)))).aemeasurable measurableSet_Ioc
              exact (((hBω.measurable.comp hm1).aemeasurable.const_mul √k).add hmY).inv.aestronglyMeasurable.mul
                (hyIoc.mono_set hsub).aestronglyMeasurable
            · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
              have hsi1_τ : s (i + 1) ≤ τ₀ := min_le_right _ _
              have hut : u.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (by exact_mod_cast hsi1_τ))
              have hXu : δ ≤ |X u.toNNReal| := hgapω u.toNNReal hut
              have hdist_u : dist ((rightGrid m u : ℝ≥0) : ℝ) u < γB := by
                rw [Real.dist_eq]
                have h1 : u ≤ ((rightGrid m u : ℝ≥0) : ℝ) := by
                  simp only [rightGrid, NNReal.coe_min, le_min_iff]
                  refine ⟨?_, hu.2.trans (by exact_mod_cast hsi1_τ)⟩
                  have := lt_coe_grid_stepIdx_add (n := m) u
                  have hstep_eq : ((grid m (stepIdx m u + 1) : ℝ≥0) : ℝ) =
                      ((grid m (stepIdx m u) : ℝ≥0) : ℝ) + 1 / 2 ^ m := by simp only [coe_grid]; push_cast; ring
                  linarith
                have h2 : ((rightGrid m u : ℝ≥0) : ℝ) - u ≤ 1 / 2 ^ m := by
                  have hle1 : ((rightGrid m u : ℝ≥0) : ℝ) ≤ ((grid m (stepIdx m u + 1) : ℝ≥0) : ℝ) := by
                    exact_mod_cast min_le_left _ _
                  have hstep_eq : ((grid m (stepIdx m u + 1) : ℝ≥0) : ℝ) =
                      ((grid m (stepIdx m u) : ℝ≥0) : ℝ) + 1 / 2 ^ m := by simp only [coe_grid]; push_cast; ring
                  have hle2 := coe_grid_stepIdx_le (n := m) ((s i).coe_nonneg.trans hu.1.le)
                  linarith
                rw [abs_of_nonneg (sub_nonneg.2 h1)]
                exact h2.trans_lt (hstep_lt.trans_le (min_le_left _ _))
              have hBd := hB_γ _ ⟨(rightGrid m u).coe_nonneg, by exact_mod_cast (min_le_right _ _ : rightGrid m u ≤ τ₀).trans hτ₀T⟩
                u ⟨(s i).coe_nonneg.trans hu.1.le, hu.2.trans (by exact_mod_cast hsi1_τ.trans hτ₀T)⟩ hdist_u
              simp only [Real.dist_eq, Real.toNNReal_coe] at hBd
              have hdiff_X : |(√k * B (rightGrid m u) ω + Y u.toNNReal ω) - X u.toNNReal| ≤ δ / 4 := by
                have : (√k * B (rightGrid m u) ω + Y u.toNNReal ω) - X u.toNNReal =
                    √k * (B (rightGrid m u) ω - B u.toNNReal ω) := by simp [X]; ring
                rw [this, abs_mul, abs_of_pos hsqk]
                have h1 := (le_div_iff₀' (by positivity : 0 < 4 * √k)).1 (hBd.le.trans (min_le_left _ _))
                linarith [show 4 * √k * |B (rightGrid m u) ω - B u.toNNReal ω| =
                  4 * (√k * |B (rightGrid m u) ω - B u.toNNReal ω|) by ring]
              have hlo' : δ / 2 ≤ |√k * B (rightGrid m u) ω + Y u.toNNReal ω| := by
                have := abs_sub_abs_le_abs_sub (X u.toNNReal) (√k * B (rightGrid m u) ω + Y u.toNNReal ω)
                rw [abs_sub_comm] at this; linarith
              rw [norm_mul, Real.norm_eq_abs, abs_inv]
              exact mul_le_mul_of_nonneg_right (by
                have := inv_anti₀ (half_pos hδ) hlo'; rwa [inv_div] at this) (norm_nonneg _)
          · simp [s, min_eq_right hge', min_eq_right (hge'.trans (grid_mono m (Nat.le_succ i)))])
      simp only [s, grid_zero, grid_cells, NNReal.coe_zero,
        intervalIntegral.integral_of_le τ₀.coe_nonneg] at hsum_adj
      rw [show min (0 : ℝ≥0) τ₀ = 0 from min_eq_left bot_le,
        show min (m : ℝ≥0) τ₀ = τ₀ from min_eq_right hτn',
        NNReal.coe_zero, intervalIntegral.integral_of_le τ₀.coe_nonneg] at hsum_adj
      exact hsum_adj
    -- Now combine cell-by-cell:
    -- `log |X τ₀| - log |X 0| - (riemannSum - (1/2) qvSum + ∫_0^{τ₀} X⁻¹ y)`
    -- `= ∑_i ( [log |√k B(s_{i+1}) + Y(s_i)| - log |X(s_i)|] - η(g_i) ΔB_t_i + (1/2) c(g_i) (ΔB_t_i)^2 )`
    -- `  + (∫_{Ioc 0 τ₀} ((√k B(rightGrid) + Y)⁻¹ - X⁻¹) y)`!
    have hmaster : (Real.log |X τ₀| - Real.log |X 0|) -
        (riemannSum B η m T ω - (1 / 2) * qvSum B c m T ω +
          ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ * y u ω) =
        (∑ i ∈ Finset.range (cells m),
          ((Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) -
           η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) +
           (1 / 2) * c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2)) +
        ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ),
          ((√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ - (X u.toNNReal)⁻¹) * y u ω := by
      have hsplit_sum : Real.log |X τ₀| - Real.log |X 0| =
          (∑ i ∈ Finset.range (cells m),
            (Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|)) +
          ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ), (√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ * y u ω := by
        rw [htele, ← hY_sum_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← hY_cell i hi]; simp only [X]; ring
      have hint_sub : ∫ u in Ioc (0 : ℝ) (τ₀ : ℝ),
            ((√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ - (X u.toNNReal)⁻¹) * y u ω =
          (∫ u in Ioc (0 : ℝ) (τ₀ : ℝ), (√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ * y u ω) -
          (∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ * y u ω) := by
        rw [intervalIntegral.integral_of_le τ₀.coe_nonneg]
        have hyIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg).1
          (hy_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨τ₀.coe_nonneg, by exact_mod_cast hτ₀T⟩)))
        have hi2 : IntegrableOn (fun u => (X u.toNNReal)⁻¹ * y u ω) (Ioc (0 : ℝ) (τ₀ : ℝ)) := by
          refine (hyIoc.norm.const_mul δ⁻¹).mono'
            ((hXcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc |>.inv.aestronglyMeasurable.mul
              hyIoc.aestronglyMeasurable) ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
          rw [norm_mul, Real.norm_eq_abs, abs_inv]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hgapω _ (Real.toNNReal_le_iff_le_coe.2 hu.2))) (norm_nonneg _)
        have hi1 : IntegrableOn (fun u => (√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ * y u ω) (Ioc (0 : ℝ) (τ₀ : ℝ)) := by
          -- Same bound `2/δ * ‖y‖`
          have hm1 : Measurable fun u : ℝ => rightGrid m u :=
            ((measurable_from_nat (f := fun r => grid m (r + 1))).comp (measurable_stepIdx m)).min measurable_const
          have hmY : AEMeasurable (fun u : ℝ => Y u.toNNReal ω) (volume.restrict (Ioc 0 (τ₀ : ℝ))) :=
            (hYcont.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
          refine (hyIoc.norm.const_mul (2 / δ)).mono'
            ((((hBω.measurable.comp hm1).aemeasurable.const_mul √k).add hmY).inv.aestronglyMeasurable.mul
              hyIoc.aestronglyMeasurable) ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
          have hdist_u : dist ((rightGrid m u : ℝ≥0) : ℝ) u < γB := by
            rw [Real.dist_eq]
            have h1 : u ≤ ((rightGrid m u : ℝ≥0) : ℝ) := by
              simp only [rightGrid, NNReal.coe_min, le_min_iff]
              refine ⟨?_, hu.2⟩
              have := lt_coe_grid_stepIdx_add (n := m) u
              have hstep_eq : ((grid m (stepIdx m u + 1) : ℝ≥0) : ℝ) =
                  ((grid m (stepIdx m u) : ℝ≥0) : ℝ) + 1 / 2 ^ m := by simp only [coe_grid]; push_cast; ring
              linarith
            have h2 : ((rightGrid m u : ℝ≥0) : ℝ) - u ≤ 1 / 2 ^ m := by
              have hle1 : ((rightGrid m u : ℝ≥0) : ℝ) ≤ ((grid m (stepIdx m u + 1) : ℝ≥0) : ℝ) := by
                exact_mod_cast min_le_left _ _
              have hstep_eq : ((grid m (stepIdx m u + 1) : ℝ≥0) : ℝ) =
                  ((grid m (stepIdx m u) : ℝ≥0) : ℝ) + 1 / 2 ^ m := by simp only [coe_grid]; push_cast; ring
              have hle2 := coe_grid_stepIdx_le (n := m) hu.1.le
              linarith
            rw [abs_of_nonneg (sub_nonneg.2 h1)]
            exact h2.trans_lt (hstep_lt.trans_le (min_le_left _ _))
          have hBd := hB_γ _ ⟨(rightGrid m u).coe_nonneg, by exact_mod_cast (min_le_right _ _ : rightGrid m u ≤ τ₀).trans hτ₀T⟩
            u ⟨hu.1.le, hu.2.trans (by exact_mod_cast hτ₀T)⟩ hdist_u
          simp only [Real.dist_eq, Real.toNNReal_coe] at hBd
          have hdiff_X : |(√k * B (rightGrid m u) ω + Y u.toNNReal ω) - X u.toNNReal| ≤ δ / 4 := by
            have : (√k * B (rightGrid m u) ω + Y u.toNNReal ω) - X u.toNNReal =
                √k * (B (rightGrid m u) ω - B u.toNNReal ω) := by simp [X]; ring
            rw [this, abs_mul, abs_of_pos hsqk]
            have h1 := (le_div_iff₀' (by positivity : 0 < 4 * √k)).1 (hBd.le.trans (min_le_left _ _))
            linarith [show 4 * √k * |B (rightGrid m u) ω - B u.toNNReal ω| =
              4 * (√k * |B (rightGrid m u) ω - B u.toNNReal ω|) by ring]
          have hlo' : δ / 2 ≤ |√k * B (rightGrid m u) ω + Y u.toNNReal ω| := by
            have hXu' : δ ≤ |X u.toNNReal| := hgapω u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
            have htri := abs_sub_abs_le_abs_sub (X u.toNNReal) (√k * B (rightGrid m u) ω + Y u.toNNReal ω)
            rw [abs_sub_comm] at htri; linarith
          rw [norm_mul, Real.norm_eq_abs, abs_inv]
          exact mul_le_mul_of_nonneg_right (by
            have := inv_anti₀ (half_pos hδ) hlo'; rwa [inv_div] at this) (norm_nonneg _)
        rw [← integral_sub hi1 hi2]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ => by ring
      rw [hsplit_sum, hint_sub]
      unfold riemannSum qvSum
      rw [Finset.mul_sum]
      have hsum_eq : ∑ i ∈ Finset.range (cells m),
          ((Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) -
           η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) +
           (1 / 2) * c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2) =
        ∑ i ∈ Finset.range (cells m), (Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) -
        ∑ i ∈ Finset.range (cells m), η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) +
        ∑ i ∈ Finset.range (cells m), (1 / 2) * (c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]; ring
    rw [Real.dist_eq, sub_zero, hmaster]
    -- Bound the sum over `i ∈ range (cells m)` by `ε / 4 + ε / 2` and the integral by `ε / 4`!
    have hdom_bd : |∫ u in Ioc (0 : ℝ) (τ₀ : ℝ),
        ((√k * B (rightGrid m u) ω + Y u.toNNReal ω)⁻¹ - (X u.toNNReal)⁻¹) * y u ω| < ε / 4 := by
      simpa [Real.dist_eq] using hdom_j
    -- Split `range (cells m)` into `i` with `grid m (i + 1) ≤ τ₀` (Taylor2!),
    -- `i` with `τ₀ ≤ grid m i` (identically `0`!),
    -- and the AT MOST ONE straddling index `i` with `grid m i < τ₀ < grid m (i + 1)`!
    have hsum_bd : |∑ i ∈ Finset.range (cells m),
        ((Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) -
         η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) +
         (1 / 2) * c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2)| < 3 * ε / 4 := by
      let term : ℕ → ℝ := fun i =>
        (Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) -
        η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) +
        (1 / 2) * c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2
      have hzero_post : ∀ i, τ₀ < grid m i → term i = 0 := fun i hi => by
        have h1 : s i = τ₀ := min_eq_right hi.le
        have h2 : s (i + 1) = τ₀ := min_eq_right (hi.le.trans (grid_mono m (Nat.le_succ i)))
        have h3 : η (grid m i) ω = 0 := hηgt _ hi
        simp [term, h1, h2, h3, c, X]
      -- Bound for any interior cell (`grid m (i + 1) ≤ τ₀`):
      have hint_cell : ∀ i, grid m (i + 1) ≤ τ₀ →
          |term i| ≤ (16 / δ ^ 3) * (√k) ^ 3 *
            (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) *
            (B (t (i + 1)) ω - B (t i) ω) ^ 2 := by
        intro i hi
        have hi0 : grid m i < τ₀ := lt_of_lt_of_le (by
          show ((grid m i : ℝ≥0) : ℝ) < (grid m (i + 1) : ℝ≥0)
          simp only [coe_grid]; push_cast; gcongr; linarith) hi
        have hs0 : s i = grid m i := min_eq_left hi0.le
        have hs1 : s (i + 1) = grid m (i + 1) := min_eq_left hi
        have ht0 : t i = grid m i := min_eq_left (hi0.le.trans hτ₀T)
        have ht1 : t (i + 1) = grid m (i + 1) := min_eq_left (hi.trans hτ₀T)
        have hηi : η (grid m i) ω = √k / X (grid m i) := hηlt _ hi0
        have hci : c (grid m i) ω = k / X (grid m i) ^ 2 := by
          simp only [c, hηi, div_pow, Real.sq_sqrt hk.le]
        have hdist : dist (t (i + 1) : ℝ) (t i : ℝ) < γB := by
          rw [ht1, ht0, Real.dist_eq, show (grid m (i + 1) : ℝ) - (grid m i : ℝ) = 1 / 2 ^ m by
            simp only [coe_grid]; push_cast; ring, abs_of_pos (by positivity)]
          exact hstep_lt.trans_le (min_le_left _ _)
        have hBd := hB_γ (t (i + 1) : ℝ) ⟨(t (i + 1)).coe_nonneg, by exact_mod_cast min_le_right _ _⟩
          (t i : ℝ) ⟨(t i).coe_nonneg, by exact_mod_cast min_le_right _ _⟩ hdist
        simp only [Real.dist_eq, Real.toNNReal_coe] at hBd
        have hBd1 : |B (t (i + 1)) ω - B (t i) ω| ≤ δ / (4 * √k) := hBd.le.trans (min_le_left _ _)
        have hBd2 : |B (t (i + 1)) ω - B (t i) ω| ≤
            ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1) :=
          hBd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hh_le : |√k * (B (t (i + 1)) ω - B (t i) ω)| ≤ δ / 2 := by
          rw [abs_mul, abs_of_pos hsqk]
          have := (le_div_iff₀' (by positivity : 0 < 4 * √k)).1 hBd1; linarith
        have hT2 := log_abs_taylor2 hδ (hgapω (grid m i) hi0.le) hh_le
        have harg : X (grid m i) + √k * (B (t (i + 1)) ω - B (t i) ω) =
            √k * B (s (i + 1)) ω + Y (s i) ω := by
          rw [hs1, hs0, ht1, ht0]; simp [X]; ring
        have hterm_eq : term i =
            Real.log |X (grid m i) + √k * (B (t (i + 1)) ω - B (t i) ω)| - Real.log |X (grid m i)| -
            (√k * (B (t (i + 1)) ω - B (t i) ω)) / X (grid m i) +
            (√k * (B (t (i + 1)) ω - B (t i) ω)) ^ 2 / (2 * X (grid m i) ^ 2) := by
          rw [harg]; simp only [term, hs0, hηi, hci, mul_pow, Real.sq_sqrt hk.le]; ring
        rw [hterm_eq]
        calc _ ≤ (16 / δ ^ 3) * |√k * (B (t (i + 1)) ω - B (t i) ω)| ^ 3 := hT2
          _ = (16 / δ ^ 3) * (√k) ^ 3 * |B (t (i + 1)) ω - B (t i) ω| * (B (t (i + 1)) ω - B (t i) ω) ^ 2 := by
              rw [abs_mul, abs_of_pos hsqk, mul_pow, pow_succ |B (t (i + 1)) ω - B (t i) ω|, sq_abs]; ring
          _ ≤ (16 / δ ^ 3) * (√k) ^ 3 *
                (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) *
                (B (t (i + 1)) ω - B (t i) ω) ^ 2 := by
              gcongr
      -- Bound for the straddling cell (`grid m i ≤ τ₀ < grid m (i + 1)`):
      have hstrad_cell : ∀ i, grid m i ≤ τ₀ → τ₀ < grid m (i + 1) → |term i| < ε / 2 := by
        intro i hi0 hi1
        have hs0 : s i = grid m i := min_eq_left hi0
        have hs1 : s (i + 1) = τ₀ := min_eq_right hi1.le
        have ht0 : t i = grid m i := min_eq_left (hi0.trans hτ₀T)
        have hdist_s : dist (s (i + 1) : ℝ) (s i : ℝ) < γB := by
          rw [hs1, hs0, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hi0))]
          have h1 : (τ₀ : ℝ) - (grid m i : ℝ) ≤ (grid m (i + 1) : ℝ) - (grid m i : ℝ) :=
            sub_le_sub_right (by exact_mod_cast hi1.le) _
          have h2 : (grid m (i + 1) : ℝ) - (grid m i : ℝ) = 1 / 2 ^ m := by
            simp only [coe_grid]; push_cast; ring
          exact (h1.trans_eq h2).trans_lt (hstep_lt.trans_le (min_le_left _ _))
        have hdist_t : dist (t (i + 1) : ℝ) (t i : ℝ) < γB := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast min_le_min_right T (grid_mono m (Nat.le_succ i))))]
          have h1 : (t (i + 1) : ℝ) - (t i : ℝ) ≤ (grid m (i + 1) : ℝ) - (grid m i : ℝ) := by
            rw [ht0]; exact sub_le_sub_right (by exact_mod_cast min_le_left _ _) _
          have h2 : (grid m (i + 1) : ℝ) - (grid m i : ℝ) = 1 / 2 ^ m := by
            simp only [coe_grid]; push_cast; ring
          exact (h1.trans_eq h2).trans_lt (hstep_lt.trans_le (min_le_left _ _))
        have hBs := hB_γ (s (i + 1) : ℝ) ⟨(s (i + 1)).coe_nonneg, by exact_mod_cast (min_le_right _ _ : s (i + 1) ≤ τ₀).trans hτ₀T⟩
          (s i : ℝ) ⟨(s i).coe_nonneg, by exact_mod_cast (min_le_right _ _ : s i ≤ τ₀).trans hτ₀T⟩ hdist_s
        have hBt := hB_γ (t (i + 1) : ℝ) ⟨(t (i + 1)).coe_nonneg, by exact_mod_cast min_le_right _ _⟩
          (t i : ℝ) ⟨(t i).coe_nonneg, by exact_mod_cast min_le_right _ _⟩ hdist_t
        simp only [Real.dist_eq, Real.toNNReal_coe] at hBs hBt
        have hBs1 : |B (s (i + 1)) ω - B (s i) ω| ≤ δ / (4 * √k) := hBs.le.trans (min_le_left _ _)
        have hBs2 : |B (s (i + 1)) ω - B (s i) ω| ≤ ε / (8 * (√k / δ + Cη) + 1) :=
          hBs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hBt2 : |B (t (i + 1)) ω - B (t i) ω| ≤ ε / (8 * (√k / δ + Cη) + 1) :=
          hBt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hBt3 : |B (t (i + 1)) ω - B (t i) ω| ≤ ε / (8 * (Cη ^ 2 / 2) + 1) :=
          hBt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        have hBt1 : |B (t (i + 1)) ω - B (t i) ω| ≤ 1 :=
          hBt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        have hp1 : abs (Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) ≤
            (2 * √k / δ) * |B (s (i + 1)) ω - B (s i) ω| := by
          have hh : |√k * (B (s (i + 1)) ω - B (s i) ω)| ≤ δ / 2 := by
            rw [abs_mul, abs_of_pos hsqk]; have := (le_div_iff₀' (by positivity : 0 < 4 * √k)).1 hBs1; linarith
          have hT1 := log_abs_taylor1 hδ (hgapω (s i) (min_le_right _ _)) hh
          have harg : X (s i) + √k * (B (s (i + 1)) ω - B (s i) ω) = √k * B (s (i + 1)) ω + Y (s i) ω := by
            simp [X]; ring
          rw [harg] at hT1
          have htri := abs_sub_abs_le_abs_sub (Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|)
            (√k * (B (s (i + 1)) ω - B (s i) ω) / X (s i))
          have hlin : |√k * (B (s (i + 1)) ω - B (s i) ω) / X (s i)| ≤ (√k / δ) * |B (s (i + 1)) ω - B (s i) ω| := by
            rw [abs_div, abs_mul, abs_of_pos hsqk]
            have hXlo := hgapω (s i) (min_le_right _ _)
            calc √k * |B (s (i + 1)) ω - B (s i) ω| / |X (s i)|
                ≤ √k * |B (s (i + 1)) ω - B (s i) ω| / δ :=
                  div_le_div_of_nonneg_left (by positivity) hδ hXlo
              _ = (√k / δ) * |B (s (i + 1)) ω - B (s i) ω| := by ring
          have hquad : (2 / δ ^ 2) * (√k * (B (s (i + 1)) ω - B (s i) ω)) ^ 2 ≤
              (√k / δ) * |B (s (i + 1)) ω - B (s i) ω| := by
            rw [← sq_abs (√k * (B (s (i + 1)) ω - B (s i) ω)), sq |√k * (B (s (i + 1)) ω - B (s i) ω)|]
            have hhh : |√k * (B (s (i + 1)) ω - B (s i) ω)| ≤ δ / 4 := by
              rw [abs_mul, abs_of_pos hsqk]
              have h1 := (le_div_iff₀' (by positivity : 0 < 4 * √k)).1 hBs1
              linarith [show 4 * √k * |B (s (i + 1)) ω - B (s i) ω| =
                4 * (√k * |B (s (i + 1)) ω - B (s i) ω|) by ring]
            calc (2 / δ ^ 2) * (|√k * (B (s (i + 1)) ω - B (s i) ω)| * |√k * (B (s (i + 1)) ω - B (s i) ω)|)
                ≤ (2 / δ ^ 2) * ((δ / 4) * |√k * (B (s (i + 1)) ω - B (s i) ω)|) := by gcongr
              _ = (1 / (2 * δ)) * √k * |B (s (i + 1)) ω - B (s i) ω| := by
                  rw [abs_mul, abs_of_pos hsqk]; field_simp [hδ.ne']; ring
              _ ≤ (√k / δ) * |B (s (i + 1)) ω - B (s i) ω| := by
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hδ]
                  have : 0 ≤ √k * δ := mul_nonneg hsqk.le hδ.le
                  linarith
          have hsum_eq : (2 * √k / δ) * |B (s (i + 1)) ω - B (s i) ω| =
              (√k / δ) * |B (s (i + 1)) ω - B (s i) ω| + (√k / δ) * |B (s (i + 1)) ω - B (s i) ω| := by ring
          linarith [htri, hT1, hlin, hquad, hsum_eq]
        have hp2 : |η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω)| ≤
            Cη * |B (t (i + 1)) ω - B (t i) ω| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hηb _ _) (abs_nonneg _)
        have hp3 : |(1 / 2) * c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2| ≤
            (Cη ^ 2 / 2) * |B (t (i + 1)) ω - B (t i) ω| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_pow (B (t (i + 1)) ω - B (t i) ω) 2]
          have hc_le : |c (grid m i) ω| ≤ Cη ^ 2 := hcb _ _
          have hc_eq : |η (grid m i) ω ^ 2| = |c (grid m i) ω| := rfl
          rw [hc_eq]
          calc (1 / 2) * |c (grid m i) ω| * |B (t (i + 1)) ω - B (t i) ω| ^ 2
              ≤ (1 / 2) * Cη ^ 2 * |B (t (i + 1)) ω - B (t i) ω| ^ 2 := by
                gcongr
            _ = (Cη ^ 2 / 2) * |B (t (i + 1)) ω - B (t i) ω| ^ 2 := by ring
        have hlt_frac : ∀ (a : ℝ), 0 ≤ a → a * (ε / (8 * a + 1)) < ε / 8 := fun a ha => by
          rw [show a * (ε / (8 * a + 1)) = ε * a / (8 * a + 1) by ring, div_lt_iff₀ (by positivity)]
          nlinarith
        have h1' : (2 * √k / δ) * |B (s (i + 1)) ω - B (s i) ω| < ε / 4 := by
          have hle0 : √k / δ ≤ √k / δ + Cη := by linarith
          have := hlt_frac (√k / δ + Cη) (by positivity)
          have hle1 : (2 * √k / δ) * |B (s (i + 1)) ω - B (s i) ω| ≤
              2 * ((√k / δ + Cη) * (ε / (8 * (√k / δ + Cη) + 1))) := by
            have := mul_le_mul hle0 hBs2 (abs_nonneg _) (by positivity)
            linarith [show (2 * √k / δ) * |B (s (i + 1)) ω - B (s i) ω| =
              2 * ((√k / δ) * |B (s (i + 1)) ω - B (s i) ω|) by ring]
          linarith
        have h2' : Cη * |B (t (i + 1)) ω - B (t i) ω| < ε / 8 := by
          have hle0 : Cη ≤ √k / δ + Cη := by linarith [show 0 ≤ √k / δ by positivity]
          exact (mul_le_mul hle0 hBt2 (abs_nonneg _) (by positivity)).trans_lt
            (hlt_frac (√k / δ + Cη) (by positivity))
        have h3' : (Cη ^ 2 / 2) * |B (t (i + 1)) ω - B (t i) ω| ^ 2 < ε / 8 := by
          calc (Cη ^ 2 / 2) * |B (t (i + 1)) ω - B (t i) ω| ^ 2
              = (Cη ^ 2 / 2) * |B (t (i + 1)) ω - B (t i) ω| * |B (t (i + 1)) ω - B (t i) ω| := by ring
            _ ≤ (Cη ^ 2 / 2) * (ε / (8 * (Cη ^ 2 / 2) + 1)) * 1 := by
                exact mul_le_mul (mul_le_mul_of_nonneg_left hBt3 (by positivity)) hBt1 (abs_nonneg _) (by positivity)
            _ < ε / 8 := by rw [mul_one]; exact hlt_frac (Cη ^ 2 / 2) (by positivity)
        have htri : |term i| ≤ abs (Real.log |√k * B (s (i + 1)) ω + Y (s i) ω| - Real.log |X (s i)|) +
            |η (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω)| +
            |(1 / 2) * c (grid m i) ω * (B (t (i + 1)) ω - B (t i) ω) ^ 2| := by
          unfold term
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        linarith
      -- There is at most one `i` with `grid m i ≤ τ₀ < grid m (i + 1)`!
      let S_int := (Finset.range (cells m)).filter (fun i => grid m (i + 1) ≤ τ₀)
      let S_str := (Finset.range (cells m)).filter (fun i => grid m i ≤ τ₀ ∧ τ₀ < grid m (i + 1))
      have hstr_card : S_str.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [S_str, Finset.mem_filter] at ha hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : grid m (a + 1) ≤ grid m b := grid_mono m (Nat.succ_le_of_lt hlt)
          exact not_lt.2 (this.trans hb.2.1) ha.2.2
        · have : grid m (b + 1) ≤ grid m a := grid_mono m (Nat.succ_le_of_lt hgt)
          exact not_lt.2 (this.trans ha.2.1) hb.2.2
      have hsum_split : ∑ i ∈ Finset.range (cells m), term i =
          (∑ i ∈ S_int, term i) + (∑ i ∈ S_str, term i) := by
        have hdisj : Disjoint S_int S_str := Finset.disjoint_filter.2 fun i _ h1 h2 => not_lt.2 h1 h2.2
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun i hi hnot => ?_).symm
        apply hzero_post i
        by_contra hle
        push Not at hle
        rcases le_or_gt (grid m (i + 1)) τ₀ with hle1 | hgt1
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, hle1⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, hle, hgt1⟩))
      rw [hsum_split]
      have hInt_bd : |∑ i ∈ S_int, term i| < ε / 4 := by
        calc |∑ i ∈ S_int, term i|
            ≤ ∑ i ∈ S_int, |term i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ S_int, (16 / δ ^ 3) * (√k) ^ 3 *
                (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) *
                (B (t (i + 1)) ω - B (t i) ω) ^ 2 :=
              Finset.sum_le_sum fun i hi => hint_cell i (Finset.mem_filter.1 hi).2
          _ ≤ ∑ i ∈ Finset.range (cells m), (16 / δ ^ 3) * (√k) ^ 3 *
                (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) *
                (B (t (i + 1)) ω - B (t i) ω) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = (16 / δ ^ 3) * (√k) ^ 3 *
                (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) *
                qvSum B (fun _ _ => 1) m T ω := by
              rw [← Finset.mul_sum]; unfold qvSum; simp [t]
          _ ≤ (16 / δ ^ 3) * (√k) ^ 3 *
                (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) * ((T : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hqv1_j (by positivity)
          _ < ε / 4 := by
              set A := (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1)
              have hA : 0 ≤ A := by positivity
              rw [show (16 / δ ^ 3) * (√k) ^ 3 * (ε / (4 * (16 / δ ^ 3) * (√k) ^ 3 * ((T : ℝ) + 1) + 1)) *
                    ((T : ℝ) + 1) = ε * A / (4 * A + 1) by dsimp [A]; ring,
                div_lt_iff₀ (by positivity)]
              nlinarith
      have hStr_bd : |∑ i ∈ S_str, term i| < ε / 2 := by
        rcases Finset.card_le_one_iff_subset_singleton.1 hstr_card with ⟨i₀, hi₀⟩
        by_cases hne : S_str.Nonempty
        · have hmem : i₀ ∈ S_str := by
            obtain ⟨x, hx⟩ := hne
            have := hi₀ hx; rw [Finset.mem_singleton] at this; rwa [← this]
          have heq : S_str = {i₀} := Finset.Subset.antisymm hi₀ (Finset.singleton_subset_iff.2 hmem)
          rw [heq, Finset.sum_singleton]
          have hspec := (Finset.mem_filter.1 hmem).2
          exact hstrad_cell i₀ hspec.1 hspec.2
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, abs_zero]
          linarith
      calc |(∑ i ∈ S_int, term i) + (∑ i ∈ S_str, term i)|
          ≤ |∑ i ∈ S_int, term i| + |∑ i ∈ S_str, term i| := abs_add_le _ _
        _ < ε / 4 + ε / 2 := add_lt_add hInt_bd hStr_bd
        _ = 3 * ε / 4 := by ring
    calc |(∑ i ∈ Finset.range (cells m), _) + _|
        ≤ |∑ i ∈ Finset.range (cells m), _| + |_| := abs_add_le _ _
      _ < 3 * ε / 4 + ε / 4 := add_lt_add hsum_bd hdom_bd
      _ = ε := by ring
  -- Combine `hdiff_zero`, `hstoch_lim`, and `hqv_lim`!
  have hRHS_lim : Tendsto (fun j =>
      (Real.log |X τ₀| - Real.log |X 0|) -
      (riemannSum B η (seq j) T ω - (1 / 2) * qvSum B c (seq j) T ω +
        ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ * y u ω)) atTop
      (𝓝 ((Real.log |X τ₀| - Real.log |X 0|) -
        (stochIntegral P 𝓕 B η T ω - (1 / 2) * (k * ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ ^ 2) +
          ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ * y u ω))) :=
    tendsto_const_nhds.sub (((hstoch_lim.sub (hqv_lim.const_mul (1 / 2))).add tendsto_const_nhds))
  have h0 := tendsto_nhds_unique hRHS_lim hdiff_zero
  have : Real.log |X τ₀| - Real.log |X 0| =
      stochIntegral P 𝓕 B η T ω - (1 / 2) * (k * ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ ^ 2) +
      ∫ u in (0 : ℝ)..(τ₀ : ℝ), (X u.toNNReal)⁻¹ * y u ω := sub_eq_zero.1 h0
  linarith

/-! ### 4. Algebraic cancellation: `martRatio (τ ω) = doleansDensity P 𝓗 B θ T ω` -/

/-- Pure deterministic real-algebraic cancellation of all drift terms in `d(log martRatio)`!
Given `k > 0`, driver `W`, opening images `OL, OR`, separated marks on both shores for `u₁` and `u₂`
with matching opening weights `ρL = openWeight p u₁ .left = openWeight p u₂ .left`,
`ρR = openWeight p u₁ .right = openWeight p u₂ .right`, the sum of all deterministic drift terms
at a single time `u` equals `-(1 / 2) * thetaRaw k (wallWord p u₁) (wallWord p u₂) g u ^ 2`! -/
theorem drift_cancellation_pointwise {k : ℝ} (hk : 0 < k) {m : ℕ}
    (ρ₁ ρ₂ : Fin m → ℝ) (W OL OR : ℝ) (ρ0L ρ0R : ℝ) (V : Fin m → ℝ)
    (hW_V : ∀ i, W - V i ≠ 0) (hV_OL : ∀ i, V i - OL ≠ 0) (hV_OR : ∀ i, V i - OR ≠ 0)
    (hW_OL : W - OL ≠ 0) (hW_OR : W - OR ≠ 0)
    (hV_pair : ∀ i j, i < j → V j - V i ≠ 0) :
    let dW : ℝ := ρ0L / (W - OL) + ρ0R / (W - OR) + ∑ i : Fin m, ρ₁ i / (W - V i)
    let logDrift (ρ : Fin m → ℝ) : ℝ :=
      (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ * (dW + 2 / (W - V i))) -
      (k / 2) * (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ ^ 2) +
      (∑ i : Fin m, hExponent k (ρ i) * (-2 / (W - V i) ^ 2)) +
      (∑ i : Fin m, ∑ j : Fin m, if i < j then
        (ρ i * ρ j / (2 * k)) * (-2 / ((W - V i) * (W - V j))) else 0) +
      (∑ i : Fin m, (ρ i * ρ0L / (2 * k)) * (-2 / ((W - V i) * (W - OL)))) +
      (∑ i : Fin m, (ρ i * ρ0R / (2 * k)) * (-2 / ((W - V i) * (W - OR))))
    logDrift ρ₂ - logDrift ρ₁ =
      -(1 / (2 * k)) * (∑ i : Fin m, (ρ₂ i - ρ₁ i) / (W - V i)) ^ 2 := by
  intro dW logDrift
  -- Simplify `logDrift ρ` for ANY `ρ` into a quadratic form in `ρ`:
  have hsimpl : ∀ ρ : Fin m → ℝ,
      logDrift ρ =
        (1 / k) * (∑ i : Fin m, ρ i / (W - V i)) * (∑ j : Fin m, ρ₁ j / (W - V j)) -
        (1 / (2 * k)) * (∑ i : Fin m, ρ i / (W - V i)) ^ 2 := by
    intro ρ
    -- First check the `OL` and `OR` terms cancel IDENTICALLY!
    have h1 : (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ * (dW + 2 / (W - V i))) =
        (∑ i : Fin m, (ρ i * ρ0L / k) / ((W - V i) * (W - OL))) +
        (∑ i : Fin m, (ρ i * ρ0R / k) / ((W - V i) * (W - OR))) +
        (1 / k) * (∑ i : Fin m, ρ i / (W - V i)) * (∑ j : Fin m, ρ₁ j / (W - V j)) +
        (∑ i : Fin m, (2 * ρ i / k) / (W - V i) ^ 2) := by
      have hterm : ∀ i : Fin m,
          (ρ i / k) * (W - V i)⁻¹ * (dW + 2 / (W - V i)) =
          (ρ i * ρ0L / k) / ((W - V i) * (W - OL)) +
          (ρ i * ρ0R / k) / ((W - V i) * (W - OR)) +
          (1 / k) * (ρ i / (W - V i)) * (∑ j : Fin m, ρ₁ j / (W - V j)) +
          (2 * ρ i / k) / (W - V i) ^ 2 := fun i => by
        dsimp only [dW]
        field_simp [hk.ne', hW_V i, hW_OL, hW_OR]; all_goals ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hOL_cancel : (∑ i : Fin m, (ρ i * ρ0L / k) / ((W - V i) * (W - OL))) +
        (∑ i : Fin m, (ρ i * ρ0L / (2 * k)) * (-2 / ((W - V i) * (W - OL)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      field_simp [hk.ne', hW_V i, hW_OL]; all_goals ring
    have hOR_cancel : (∑ i : Fin m, (ρ i * ρ0R / k) / ((W - V i) * (W - OR))) +
        (∑ i : Fin m, (ρ i * ρ0R / (2 * k)) * (-2 / ((W - V i) * (W - OR)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      field_simp [hk.ne', hW_V i, hW_OR]; all_goals ring
    have hdiag_simpl :
        (∑ i : Fin m, (2 * ρ i / k) / (W - V i) ^ 2) -
        (k / 2) * (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ ^ 2) +
        (∑ i : Fin m, hExponent k (ρ i) * (-2 / (W - V i) ^ 2)) =
        -(1 / (2 * k)) * ∑ i : Fin m, (ρ i / (W - V i)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold hExponent
      field_simp [hk.ne', hW_V i]; ring
    have hsq_expand : (∑ i : Fin m, ρ i / (W - V i)) ^ 2 =
        (∑ i : Fin m, (ρ i / (W - V i)) ^ 2) +
        2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0 := by
      rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ i j : Fin m,
          (ρ i / (W - V i)) * (ρ j / (W - V j)) =
          (if i = j then (ρ i / (W - V i)) ^ 2 else 0) +
          (if i < j then (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0) +
          (if j < i then (ρ j / (W - V j)) * (ρ i / (W - V i)) else 0) := fun i j => by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [if_neg hlt.ne, if_pos hlt, if_neg (not_lt.2 hlt.le), zero_add, add_zero]
        · simp [sq]
        · rw [if_neg hgt.ne', if_neg (not_lt.2 hgt.le), if_pos hgt, zero_add, zero_add, mul_comm]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
      simp_rw [Finset.sum_add_distrib]
      have hd : (∑ i : Fin m, ∑ j : Fin m, if i = j then (ρ i / (W - V i)) ^ 2 else 0) =
          ∑ i : Fin m, (ρ i / (W - V i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp
      have hsym : (∑ i : Fin m, ∑ j : Fin m, if j < i then (ρ j / (W - V j)) * (ρ i / (W - V i)) else 0) =
          ∑ i : Fin m, ∑ j : Fin m, if i < j then (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0 :=
        Finset.sum_comm
      rw [hd, hsym]; ring
    have hoff_simpl :
        (∑ i : Fin m, ∑ j : Fin m, if i < j then
          (ρ i * ρ j / (2 * k)) * (-2 / ((W - V i) * (W - V j))) else 0) =
        -(1 / (2 * k)) * (2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then
          (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · field_simp [hk.ne', hW_V i, hW_V j]; all_goals ring
      · simp
    unfold logDrift
    rw [h1, hsq_expand]
    have hOL0 : (∑ i : Fin m, (ρ i * ρ0L / (2 * k)) * (-2 / ((W - V i) * (W - OL)))) =
        -(∑ i : Fin m, (ρ i * ρ0L / k) / ((W - V i) * (W - OL))) := by linarith [hOL_cancel]
    have hOR0 : (∑ i : Fin m, (ρ i * ρ0R / (2 * k)) * (-2 / ((W - V i) * (W - OR)))) =
        -(∑ i : Fin m, (ρ i * ρ0R / k) / ((W - V i) * (W - OR))) := by linarith [hOR_cancel]
    rw [hOL0, hOR0, hoff_simpl]
    have hd' : (∑ i : Fin m, (2 * ρ i / k) / (W - V i) ^ 2) -
        (k / 2) * (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ ^ 2) +
        (∑ i : Fin m, hExponent k (ρ i) * (-2 / (W - V i) ^ 2)) =
        -(1 / (2 * k)) * ∑ i : Fin m, (ρ i / (W - V i)) ^ 2 := hdiag_simpl
    linarith [hd']
  rw [hsimpl ρ₂, hsimpl ρ₁]
  have hsub : (∑ i : Fin m, (ρ₂ i - ρ₁ i) / (W - V i)) =
      (∑ i : Fin m, ρ₂ i / (W - V i)) - (∑ i : Fin m, ρ₁ i / (W - V i)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => sub_div _ _ _
  rw [hsub]
  ring

/-- Single-wall algebraic identity: for ANY finite set of separated marks `(V_i, ρ_i)` on both
shores and ANY external driver drift `D_ext`, the single-wall drift cancels `OL` and `OR`
identically and equals `(1/k) * (∑ ρ_i / (W - V_i)) * D_ext - (1/(2k)) * (∑ ρ_i / (W - V_i))^2`. -/
theorem single_wall_drift_eq {k : ℝ} (hk : 0 < k) {mL mR : ℕ}
    (ρL : Fin mL → ℝ) (ρR : Fin mR → ℝ) (W OL OR ρ0L ρ0R D_ext : ℝ)
    (VL : Fin mL → ℝ) (VR : Fin mR → ℝ)
    (hWL : ∀ i, W - VL i ≠ 0) (hWR : ∀ j, W - VR j ≠ 0)
    (hWOL : W - OL ≠ 0) (hWOR : W - OR ≠ 0) :
    let dW := ρ0L / (W - OL) + ρ0R / (W - OR) + D_ext
    let DL := ∑ i : Fin mL, ρL i / (W - VL i)
    let DR := ∑ j : Fin mR, ρR j / (W - VR j)
    let sL :=
      (∑ i : Fin mL, (ρL i / k) * (W - VL i)⁻¹ * (dW + 2 / (W - VL i))) -
      (k / 2) * (∑ i : Fin mL, (ρL i / k) * (W - VL i)⁻¹ ^ 2) +
      (∑ i : Fin mL, hExponent k (ρL i) * (-2 / (W - VL i) ^ 2)) +
      (∑ i : Fin mL, ∑ j : Fin mL, if i < j then
        (ρL i * ρL j / (2 * k)) * (-2 / ((W - VL i) * (W - VL j))) else 0) +
      (∑ i : Fin mL, (ρL i * ρ0L / (2 * k)) * (-2 / ((W - VL i) * (W - OL)))) +
      (∑ i : Fin mL, (ρL i * ρ0R / (2 * k)) * (-2 / ((W - VL i) * (W - OR))))
    let sR :=
      (∑ i : Fin mR, (ρR i / k) * (W - VR i)⁻¹ * (dW + 2 / (W - VR i))) -
      (k / 2) * (∑ i : Fin mR, (ρR i / k) * (W - VR i)⁻¹ ^ 2) +
      (∑ i : Fin mR, hExponent k (ρR i) * (-2 / (W - VR i) ^ 2)) +
      (∑ i : Fin mR, ∑ j : Fin mR, if i < j then
        (ρR i * ρR j / (2 * k)) * (-2 / ((W - VR i) * (W - VR j))) else 0) +
      (∑ i : Fin mR, (ρR i * ρ0R / (2 * k)) * (-2 / ((W - VR i) * (W - OR)))) +
      (∑ i : Fin mR, (ρR i * ρ0L / (2 * k)) * (-2 / ((W - VR i) * (W - OL))))
    let sCross :=
      ∑ i : Fin mL, ∑ j : Fin mR, (ρL i * ρR j / (2 * k)) * (-2 / ((W - VL i) * (W - VR j)))
    sL + sR + sCross = (1 / k) * (DL + DR) * D_ext - (1 / (2 * k)) * (DL + DR) ^ 2 := by
  intro dW DL DR sL sR sCross
  have hone : ∀ {m : ℕ} (ρ V : Fin m → ℝ) (hW : ∀ i, W - V i ≠ 0),
      (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ * (dW + 2 / (W - V i))) -
      (k / 2) * (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ ^ 2) +
      (∑ i : Fin m, hExponent k (ρ i) * (-2 / (W - V i) ^ 2)) +
      (∑ i : Fin m, ∑ j : Fin m, if i < j then
        (ρ i * ρ j / (2 * k)) * (-2 / ((W - V i) * (W - V j))) else 0) +
      (∑ i : Fin m, (ρ i * ρ0L / (2 * k)) * (-2 / ((W - V i) * (W - OL)))) +
      (∑ i : Fin m, (ρ i * ρ0R / (2 * k)) * (-2 / ((W - V i) * (W - OR)))) =
      (1 / k) * (∑ i : Fin m, ρ i / (W - V i)) * D_ext -
      (1 / (2 * k)) * (∑ i : Fin m, ρ i / (W - V i)) ^ 2 := by
    intro m ρ V hW
    have h1 : (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ * (dW + 2 / (W - V i))) =
        (∑ i : Fin m, (ρ i * ρ0L / k) / ((W - V i) * (W - OL))) +
        (∑ i : Fin m, (ρ i * ρ0R / k) / ((W - V i) * (W - OR))) +
        (1 / k) * (∑ i : Fin m, ρ i / (W - V i)) * D_ext +
        (∑ i : Fin m, (2 * ρ i / k) / (W - V i) ^ 2) := by
      have hterm : ∀ i : Fin m,
          (ρ i / k) * (W - V i)⁻¹ * (dW + 2 / (W - V i)) =
          (ρ i * ρ0L / k) / ((W - V i) * (W - OL)) +
          (ρ i * ρ0R / k) / ((W - V i) * (W - OR)) +
          (1 / k) * (ρ i / (W - V i)) * D_ext +
          (2 * ρ i / k) / (W - V i) ^ 2 := fun i => by
        dsimp only [dW]; field_simp [hk.ne', hW i, hWOL, hWOR]; all_goals ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hOL : (∑ i : Fin m, (ρ i * ρ0L / k) / ((W - V i) * (W - OL))) +
        (∑ i : Fin m, (ρ i * ρ0L / (2 * k)) * (-2 / ((W - V i) * (W - OL)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => by field_simp [hk.ne', hW i, hWOL]; all_goals ring
    have hOR : (∑ i : Fin m, (ρ i * ρ0R / k) / ((W - V i) * (W - OR))) +
        (∑ i : Fin m, (ρ i * ρ0R / (2 * k)) * (-2 / ((W - V i) * (W - OR)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => by field_simp [hk.ne', hW i, hWOR]; all_goals ring
    have hdiag :
        (∑ i : Fin m, (2 * ρ i / k) / (W - V i) ^ 2) -
        (k / 2) * (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ ^ 2) +
        (∑ i : Fin m, hExponent k (ρ i) * (-2 / (W - V i) ^ 2)) =
        -(1 / (2 * k)) * ∑ i : Fin m, (ρ i / (W - V i)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by unfold hExponent; field_simp [hk.ne', hW i]; ring
    have hsq : (∑ i : Fin m, ρ i / (W - V i)) ^ 2 =
        (∑ i : Fin m, (ρ i / (W - V i)) ^ 2) +
        2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0 := by
      rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ i j : Fin m,
          (ρ i / (W - V i)) * (ρ j / (W - V j)) =
          (if i = j then (ρ i / (W - V i)) ^ 2 else 0) +
          (if i < j then (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0) +
          (if j < i then (ρ j / (W - V j)) * (ρ i / (W - V i)) else 0) := fun i j => by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [if_neg hlt.ne, if_pos hlt, if_neg (not_lt.2 hlt.le), zero_add, add_zero]
        · simp [sq]
        · rw [if_neg hgt.ne', if_neg (not_lt.2 hgt.le), if_pos hgt, zero_add, zero_add, mul_comm]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
      simp_rw [Finset.sum_add_distrib]
      have hd : (∑ i : Fin m, ∑ j : Fin m, if i = j then (ρ i / (W - V i)) ^ 2 else 0) =
          ∑ i : Fin m, (ρ i / (W - V i)) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
      have hsym : (∑ i : Fin m, ∑ j : Fin m, if j < i then (ρ j / (W - V j)) * (ρ i / (W - V i)) else 0) =
          ∑ i : Fin m, ∑ j : Fin m, if i < j then (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0 := Finset.sum_comm
      rw [hd, hsym]; ring
    have hoff :
        (∑ i : Fin m, ∑ j : Fin m, if i < j then
          (ρ i * ρ j / (2 * k)) * (-2 / ((W - V i) * (W - V j))) else 0) =
        -(1 / (2 * k)) * (2 * ∑ i : Fin m, ∑ j : Fin m, if i < j then
          (ρ i / (W - V i)) * (ρ j / (W - V j)) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        split_ifs
        · field_simp [hk.ne', hW i, hW j]; all_goals ring
        · simp
    rw [h1, hsq]
    have hOL0 : (∑ i : Fin m, (ρ i * ρ0L / (2 * k)) * (-2 / ((W - V i) * (W - OL)))) =
        -(∑ i : Fin m, (ρ i * ρ0L / k) / ((W - V i) * (W - OL))) := by linarith [hOL]
    have hOR0 : (∑ i : Fin m, (ρ i * ρ0R / (2 * k)) * (-2 / ((W - V i) * (W - OR)))) =
        -(∑ i : Fin m, (ρ i * ρ0R / k) / ((W - V i) * (W - OR))) := by linarith [hOR]
    rw [hOL0, hOR0, hoff]
    have hd' : (∑ i : Fin m, (2 * ρ i / k) / (W - V i) ^ 2) -
        (k / 2) * (∑ i : Fin m, (ρ i / k) * (W - V i)⁻¹ ^ 2) +
        (∑ i : Fin m, hExponent k (ρ i) * (-2 / (W - V i) ^ 2)) =
        -(1 / (2 * k)) * ∑ i : Fin m, (ρ i / (W - V i)) ^ 2 := hdiag
    linarith [hd']
  have hsL : sL = (1 / k) * DL * D_ext - (1 / (2 * k)) * DL ^ 2 := hone ρL VL hWL
  have hsR : sR = (1 / k) * DR * D_ext - (1 / (2 * k)) * DR ^ 2 := by
    have := hone ρR VR hWR
    dsimp only [sR, DR] at this ⊢; linarith
  have hsC : sCross = -(1 / k) * (DL * DR) := by
    dsimp only [sCross, DL, DR]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hk.ne', hWL i, hWR j]; all_goals ring
  rw [hsL, hsR, hsC]; ring

/-- Linearity of `stochIntegral` under scalar multiplication. -/
theorem stochIntegral_const_mul_ae_eq (hB : IsFilteredPreBrownian B 𝓕 P) (a : ℝ)
    {θ : ℝ≥0 → Ω → ℝ} (hm : StronglyAdapted 𝓕 θ) {C : ℝ} (hb : ∀ t ω, |θ t ω| ≤ C)
    (hr : IsRiemannRegular P θ) (t : ℝ≥0) :
    stochIntegral P 𝓕 B (fun s ω => a * θ s ω) t =ᵐ[P]
      fun ω => a * stochIntegral P 𝓕 B θ t ω := by
  have hm' : StronglyAdapted 𝓕 (fun s ω => a * θ s ω) := fun s => (hm s).const_mul a
  have hb' : ∀ s ω, |a * θ s ω| ≤ |a| * C := fun s ω => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb s ω) (abs_nonneg a)
  have hr' : IsRiemannRegular P (fun s ω => a * θ s ω) := by
    filter_upwards [hr] with ω hω
    filter_upwards [hω] with u hu using (continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt hu
  obtain ⟨ns1, hns1, h1⟩ := InteractingSLE.Girsanov.exists_subseq_ae_tendsto hB hm hb hr t id tendsto_id
  obtain ⟨ns2, hns2, h2⟩ := InteractingSLE.Girsanov.exists_subseq_ae_tendsto hB hm' hb' hr' t ns1 hns1.tendsto_atTop
  filter_upwards [h1, h2] with ω ⟨hl1, _, _⟩ ⟨hl2, _, _⟩
  have hrm : ∀ k, riemannSum B (fun s ω => a * θ s ω) (ns1 (ns2 k)) t ω =
      a * riemannSum B θ (ns1 (ns2 k)) t ω := fun k => by
    unfold riemannSum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hl1' : Tendsto (fun k => a * riemannSum B θ (ns1 (ns2 k)) t ω) atTop
      (𝓝 (a * stochIntegral P 𝓕 B θ t ω)) :=
    (hl1.comp hns2.tendsto_atTop).const_mul a
  simp_rw [hrm] at hl2
  exact tendsto_nhds_unique hl2 hl1'

/-- Linearity of `stochIntegral` under finite sums. -/
theorem stochIntegral_finset_sum_ae_eq (hB : IsFilteredPreBrownian B 𝓕 P) {ι : Type*}
    (s : Finset ι) {θ : ι → ℝ≥0 → Ω → ℝ}
    (hm : ∀ i ∈ s, StronglyAdapted 𝓕 (θ i)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i ∈ s, ∀ t ω, |θ i t ω| ≤ C) (hr : ∀ i ∈ s, IsRiemannRegular P (θ i)) (t : ℝ≥0) :
    stochIntegral P 𝓕 B (fun u ω => ∑ i ∈ s, θ i u ω) t =ᵐ[P]
      fun ω => ∑ i ∈ s, stochIntegral P 𝓕 B (θ i) t ω := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) = fun _ _ => 0 * (0 : ℝ) := by funext _ _; ring
    obtain ⟨ns, _, hlim⟩ := InteractingSLE.Girsanov.exists_subseq_ae_tendsto hB
      (θ := fun _ _ => (0 : ℝ)) (fun _ => stronglyMeasurable_const) (C := 0) (fun _ _ => by simp)
      (ae_of_all _ fun _ => ae_of_all _ fun _ => continuousWithinAt_const) t id tendsto_id
    filter_upwards [hlim] with ω ⟨hl, _, _⟩
    have hrz : ∀ k, riemannSum B (fun _ _ => (0 : ℝ)) (ns k) t ω = 0 := fun k => by
      unfold riemannSum; simp only [zero_mul, Finset.sum_const_zero]
    have hl0 : Tendsto (fun k => riemannSum B (fun _ _ => (0 : ℝ)) (ns k) t ω) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k => (hrz k).symm
    exact (tendsto_nhds_unique hl hl0).trans Finset.sum_empty.symm
  | @insert a s ha ih =>
    have hma := hm a (Finset.mem_insert_self a s)
    have hba := hb a (Finset.mem_insert_self a s)
    have hra := hr a (Finset.mem_insert_self a s)
    have hms : StronglyAdapted 𝓕 (fun u ω => ∑ i ∈ s, θ i u ω) := fun u =>
      Finset.stronglyMeasurable_fun_sum s fun i hi => hm i (Finset.mem_insert_of_mem hi) u
    have hbs : ∀ u ω, |∑ i ∈ s, θ i u ω| ≤ s.card * C := fun u ω => by
      calc |∑ i ∈ s, θ i u ω| ≤ ∑ i ∈ s, |θ i u ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, C := Finset.sum_le_sum fun i hi => hb i (Finset.mem_insert_of_mem hi) u ω
        _ = s.card * C := by simp
    have hrs : IsRiemannRegular P (fun u ω => ∑ i ∈ s, θ i u ω) := by
      have hall : ∀ᵐ ω ∂P, ∀ i : {x // x ∈ s}, ∀ᵐ u ∂(volume : Measure ℝ),
          ContinuousWithinAt (fun r : ℝ≥0 => θ i.1 r ω) (Iic u.toNNReal) u.toNNReal :=
        ae_all_iff.2 fun i => hr i.1 (Finset.mem_insert_of_mem i.2)
      filter_upwards [hall] with ω hω
      filter_upwards [ae_all_iff.2 hω] with u hu
      exact tendsto_finset_sum s fun i hi => hu ⟨i, hi⟩
    have hadd := N6_1.stochIntegral_add_ae_eq hB hma hms hba hbs hra hrs t
    have hih := ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    filter_upwards [hadd, hih] with ω h1 h2
    have heq : (fun u ω => ∑ i ∈ insert a s, θ i u ω) = fun u ω => θ a u ω + ∑ i ∈ s, θ i u ω := by
      funext u ω; exact Finset.sum_insert ha
    rw [heq, h1, h2, Finset.sum_insert ha]

/-- **Pathwise equality `martRatio p k u₁ u₂ (X ω).realDriver (τ ω) = doleansDensity P 𝓕 B θ T ω`**
for any bounded stopping time `τ ≤ T` before `a.life` on which every separated mark of `u₁` and `u₂`
stays alive and at distance `≥ δ > 0` from `W`, `O_L`, `O_R`, and every other mark on its shore,
with `θ t ω = if t < τ ω then thetaRaw k (wallWord p u₁) (wallWord p u₂) (X ω).realDriver t else 0`! -/
private lemma msum_wall_marks (u : Wall) (s : Side) (f : ℝ → ℝ) :
    msum (u.marks s) f = u.bottom * f 0 + ∑ i : u.Idx, u.diff i * f (s.sign * u.pos i) := by
  have h1 : ∀ (a : ℝ × ℝ) (l : Marks),
      msum (a :: l) f = a.2 * f a.1 + msum l f := fun a l => by
    unfold msum
    change ∑ i : Fin (l.length + 1), ((a :: l).get i).2 * f ((a :: l).get i).1 = _
    rw [Fin.sum_univ_succ]
    simp [List.get_eq_getElem]
  rw [Wall.marks, h1]
  congr 1
  unfold msum
  exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => by
    simp [Wall.pos, Wall.diff, List.get_eq_getElem]

private lemma intervalIntegrable_fun_sum {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun r => ∑ i ∈ s, f i r) volume a b := by
  have h : (∑ i ∈ s, f i) = fun r => ∑ i ∈ s, f i r := funext fun r => Finset.sum_apply r s f
  exact h ▸ IntervalIntegrable.sum s hf

set_option maxHeartbeats 800000 in
theorem martRatio_eq_doleansDensity_ae (hB : IsFilteredPreBrownian B 𝓕 P)
    (hBc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) {p : Profile} {u₁ u₂ : Side → Wall}
    (hu₁ : ∀ s, p.required s → (u₁ s).valid) (hu₂ : ∀ s, p.required s → (u₂ s).valid)
    (hbot : ∀ s, p.required s → (u₁ s).bottom = (u₂ s).bottom)
    {X : Ω → Drive} (hXa : AdaptedBefore 𝓕 (fun ω => (X ω).life) (fun t ω => (X ω).W t))
    (hXc : ∀ ω, Continuous (X ω).W)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτT : ∀ ω, τ ω ≤ T)
    (hτ_st : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | τ ω ≤ t})
    (hτ_lt : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < (X ω).life)
    (hW_eq : ∀ᵐ ω ∂P, (X ω).W 0 = 0 ∧
      IsIntegratedSLEPath k (wallWord p u₁).xL (wallWord p u₁).xR
        (wallWord p u₁).ρL (wallWord p u₁).ρR (X ω).W
        ((X ω).left (wallWord p u₁)) ((X ω).right (wallWord p u₁)) (B · ω) (X ω).life ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
        forceDefect (fun r : ℝ≥0 => (X ω).realDriver r)
          (fun r : ℝ≥0 => rightImg (X ω).realDriver 0 r) t = 0) ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life →
        forceDefect (fun r : ℝ≥0 => -(X ω).realDriver r)
          (fun r : ℝ≥0 => rightImg (fun r => -(X ω).realDriver r) 0 r) t = 0))
    (hgood_gap : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω →
      (∀ s, p.required s → ∀ i : (u₁ s).Idx,
        sAlive s (X ω).realDriver (s.sign * (u₁ s).pos i) t ∧
        δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * (u₁ s).pos i) t| ∧
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u₁ s).pos i) t - sImg s (X ω).realDriver 0 t| ∧
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u₁ s).pos i) t - sImg s.opp (X ω).realDriver 0 t|) ∧
      (∀ s, p.required s → ∀ i : (u₂ s).Idx,
        sAlive s (X ω).realDriver (s.sign * (u₂ s).pos i) t ∧
        δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * (u₂ s).pos i) t| ∧
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u₂ s).pos i) t - sImg s (X ω).realDriver 0 t| ∧
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u₂ s).pos i) t - sImg s.opp (X ω).realDriver 0 t|) ∧
      (∀ s, p.required s → ∀ i j : (u₁ s).Idx, i < j →
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u₁ s).pos j) t -
             sImg s (X ω).realDriver (s.sign * (u₁ s).pos i) t|) ∧
      (∀ s, p.required s → ∀ i j : (u₂ s).Idx, i < j →
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u₂ s).pos j) t -
             sImg s (X ω).realDriver (s.sign * (u₂ s).pos i) t|) ∧
      (p.required .left → p.required .right →
        (∀ (i : (u₁ .left).Idx) (j : (u₁ .right).Idx),
          δ ≤ |sImg .right (X ω).realDriver ((u₁ .right).pos j) t -
               sImg .left (X ω).realDriver (-(u₁ .left).pos i) t|) ∧
        (∀ (i : (u₂ .left).Idx) (j : (u₂ .right).Idx),
          δ ≤ |sImg .right (X ω).realDriver ((u₂ .right).pos j) t -
               sImg .left (X ω).realDriver (-(u₂ .left).pos i) t|)))
    {θ : ℝ≥0 → Ω → ℝ} (hθp : IsStronglyProgressive 𝓕 θ) {Cθ : ℝ} (hθb : ∀ t ω, |θ t ω| ≤ Cθ)
    (hθreg : IsRiemannRegular P θ)
    (hθ_lt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < τ ω →
      θ t ω = thetaRaw k (wallWord p u₁) (wallWord p u₂) (X ω).realDriver t)
    (hθ_gt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω < t → θ t ω = 0) :
    ∀ᵐ ω ∂P, martRatio p k u₁ u₂ (X ω).realDriver (τ ω) = doleansDensity P 𝓕 B θ T ω := by
  set w₁ := wallWord p u₁
  set w₂ := wallWord p u₂
  have hsqk : 0 < √k := Real.sqrt_pos.2 hk
  set Wp : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
  set ζ : Ω → ℝ≥0∞ := fun ω => (X ω).life
  set τe : Ω → ℝ≥0∞ := fun ω => min (τ ω : ℝ≥0∞) (ζ ω)
  have hτe_st : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] {ω | τe ω ≤ s} := fun s => by
    have hζs : MeasurableSet[𝓕 s] {ω | (s : ℝ≥0∞) < ζ ω} := by
      simpa [ζ] using hXa s univ MeasurableSet.univ
    have heq : {ω | τe ω ≤ (s : ℝ≥0∞)} = {ω | τ ω ≤ s} ∪ {ω | (s : ℝ≥0∞) < ζ ω}ᶜ := by
      ext ω; simp only [τe, mem_setOf_eq, mem_union, mem_compl_iff, not_lt, min_le_iff, ENNReal.coe_le_coe]
    rw [heq]; exact (hτ_st s).union hζs.compl
  -- Helper: adaptedBefore for `sImg s (X ω).realDriver (s.sign * x) t`!
  have hImg_ab : ∀ (s : Side) (x : ℝ), 0 < x →
      AdaptedBefore 𝓕 ζ (fun t ω => sImg s (X ω).realDriver (s.sign * x) t) := by
    intro s x hx
    have hζ : ∀ t, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
      simpa [ζ] using hXa t univ MeasurableSet.univ
    cases s
    · have hWa' : AdaptedBefore 𝓕 ζ (fun t ω => -Wp t ω) := fun t A hA => by
        have := hXa t (Neg.neg ⁻¹' A) (measurable_neg hA); simpa [Wp] using this
      refine adaptedBefore_of_eq hζ (Y' := fun t ω =>
        -rightImg (Bessel.realPath (N2_5.frzP (fun t ω => -Wp t ω) ζ t) ω) x t)
        (fun t => (MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓕 t) (𝓕.le t))
          (W := N2_5.frzP (fun t ω => -Wp t ω) ζ t) (measurable_frzP hWa' t)
          (continuous_frzP (fun ω => (hXc ω).neg) t) x t).neg) fun t ω ht => ?_
      have hYc := continuous_frzP (W := fun t ω => -Wp t ω) (ζ := ζ) (fun ω => (hXc ω).neg) t ω
      simp only [sImg, limg, Side.sign, neg_mul, one_mul, neg_neg]
      congr 1
      refine Supp8.GB6.rightImg_congr (hYc.comp continuous_real_toNNReal) t.coe_nonneg fun r hr => ?_
      have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      show -(X ω).W r.toNNReal = N2_5.frzP (fun t ω => -Wp t ω) ζ t r.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζ ω from ht, ↓reduceIte, min_eq_left h1, Wp]
    · refine adaptedBefore_of_eq hζ (Y' := fun t ω =>
        rightImg (Bessel.realPath (N2_5.frzP Wp ζ t) ω) x t)
        (fun t => MartChar.measurable_rightImg_realPath (𝓕 := Filtration.const ℝ≥0 (𝓕 t) (𝓕.le t))
          (W := N2_5.frzP Wp ζ t) (measurable_frzP hXa t) (continuous_frzP hXc t) x t)
        fun t ω ht => ?_
      have hYc := continuous_frzP (W := Wp) (ζ := ζ) hXc t ω
      simp only [sImg, Side.sign, one_mul]
      refine Supp8.GB6.rightImg_congr (hYc.comp continuous_real_toNNReal) t.coe_nonneg fun r hr => ?_
      have h1 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
      show (X ω).W r.toNNReal = N2_5.frzP Wp ζ t r.toNNReal ω
      simp only [N2_5.frzP, show (t : ℝ≥0∞) < ζ ω from ht, ↓reduceIte, min_eq_left h1, Wp]
  -- Define cut progressive integrand `ηMark s x` via `GirsanovCut.cutDrift` + `GirsanovSLE.recipCut`!
  let Frec : ℝ → (Fin 1 → ℝ) → ℝ := fun w u => √k * recipCut δ (w - u 0)
  have hFrec_c : Continuous fun p : ℝ × (Fin 1 → ℝ) => Frec p.1 p.2 :=
    continuous_const.mul ((continuous_recipCut hδ).comp
      (continuous_fst.sub ((continuous_apply 0).comp continuous_snd)))
  have hFrec_b : ∀ w u, |Frec w u| ≤ √k * δ⁻¹ := fun w u => by
    simp only [Frec, abs_mul, abs_of_pos hsqk]
    exact mul_le_mul_of_nonneg_left (abs_recipCut_le hδ _) hsqk.le
  let ηMark (s : Side) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
    cutDrift τe ζ Frec Wp (fun (_ : Fin 1) t ω => sImg s (X ω).realDriver (s.sign * x) t)
  have hηMark_props : ∀ (s : Side) (x : ℝ), 0 < x →
      IsStronglyProgressive 𝓕 (ηMark s x) ∧
      (∀ t ω, |ηMark s x t ω| ≤ √k * δ⁻¹) ∧
      IsRiemannRegular P (ηMark s x) := by
    intro s x hx
    have hUab : ∀ _ : Fin 1, AdaptedBefore 𝓕 ζ (fun t ω => sImg s (X ω).realDriver (s.sign * x) t) :=
      fun _ => hImg_ab s x hx
    refine ⟨isStronglyProgressive_cutDrift hFrec_c hXa hUab hτe_st,
      abs_cutDrift_le hFrec_b,
      isRiemannRegular_cutDrift hFrec_c (fun ω => min_le_right _ _) (ae_of_all _ fun ω => ⟨(hXc ω).continuousOn, fun _ => ?_⟩)⟩
    have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
    cases s
    · exact (continuous_limg_nn hg _).continuousOn
    · exact (continuous_rightImg_nn hg _).continuousOn
  -- Helper: single-mark log-gap Itô identity using `log_abs_ito_ae`!
  have hmark_ito : ∀ (s : Side) (x : ℝ) (hx : 0 < x),
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω →
        sAlive s (X ω).realDriver (s.sign * x) t ∧
        δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * x) t|) →
      ∀ᵐ ω ∂P, Real.log |(X ω).realDriver (τ ω) - sImg s (X ω).realDriver (s.sign * x) (τ ω)| -
          Real.log |-(s.sign * x)| =
        stochIntegral P 𝓕 B (ηMark s x) T ω +
        (∫ u in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u)⁻¹ *
            (wdrift w₁ (X ω).realDriver u + 2 / ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u))) -
        (k / 2) * ∫ u in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u)⁻¹ ^ 2 := by
    intro s x hx hgap_s
    obtain ⟨hηp, hηb, hηreg⟩ := hηMark_props s x hx
    -- Set `Y t ω := (X ω).W t - √k * B t ω - sImg s (X ω).realDriver (s.sign * x) t`
    let Y : ℝ≥0 → Ω → ℝ := fun t ω =>
      if (t : ℝ≥0∞) < ζ ω then (X ω).W t - √k * B t ω - sImg s (X ω).realDriver (s.sign * x) t else 0
    let y : ℝ → Ω → ℝ := fun u ω =>
      wdrift w₁ (X ω).realDriver u + 2 / ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u)
    have hY_ad : StronglyAdapted 𝓕 Y := by
      intro t
      have hζ : MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := by
        simpa [ζ] using hXa t univ MeasurableSet.univ
      have h1 := measurable_killed hXa t
      have h2 := ((hB.stronglyAdapted t).measurable.const_mul √k)
      have h3 := measurable_killed (hImg_ab s x hx) t
      have hmeas : Measurable[𝓕 t] (Y t) := by
        have heq : Y t = fun ω => if (t : ℝ≥0∞) < ζ ω then
            killed ζ Wp t ω - √k * B t ω - killed ζ (fun t ω => sImg s (X ω).realDriver (s.sign * x) t) t ω
            else 0 := by
          funext ω; unfold Y; split_ifs with h
          · simp [killed, h, Wp]
          · rfl
        rw [heq]; exact Measurable.ite hζ ((h1.sub h2).sub h3) measurable_const
      exact hmeas.stronglyMeasurable
    have hY_int : ∀ᵐ ω ∂P, IntervalIntegrable (y · ω) volume 0 T ∧
        ∀ t : ℝ≥0, t ≤ τ ω → Y t ω = Y 0 ω + ∫ r in (0 : ℝ)..(t : ℝ), y r ω := by
      filter_upwards [hτ_lt, hW_eq, hgap_s] with ω hτl ⟨hW0, hp1, hsR, hsL⟩ hgs
      have hg : Continuous (X ω).realDriver :=
        N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
      have hg0 : (X ω).realDriver 0 = 0 := by show (X ω).W (0 : ℝ).toNNReal = 0; simp [hW0]
      have h1 : IntervalIntegrable (wdrift w₁ (X ω).realDriver) volume 0 T :=
        intervalIntegrable_wdrift hg w₁ T
      have h2 : IntervalIntegrable (fun u => 2 / ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u))
          volume 0 T := by
        have hinv : IntervalIntegrable (fun u => ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u)⁻¹)
            volume 0 T := by
          cases s
          · exact intervalIntegrable_limgInv hg _ T
          · exact intervalIntegrable_gapInv hg _ T
        simpa [div_eq_mul_inv] using hinv.const_mul 2
      refine ⟨h1.add h2, fun t ht => ?_⟩
      have htl : (t : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hτl
      have h0l : ((0 : ℝ≥0) : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 bot_le) htl
      have hw_up := hp1.isSLEPathUpTo le_rfl
      have hW_int := hw_up.w_eq htl
      have hWg : ∀ r : ℝ≥0, (X ω).W r = (X ω).realDriver r := fun r => (realDriver_coe (X ω) r).symm
      -- Rewrite `∑ ρL/(W - VL) + ∑ ρR/(W - VR)` as `∫ wdrift w₁` using `geom_path` + `sum_integral_eq_wdrift`!
      have hgeo := geom_path hw_up (hXc ω) (lt_of_le_of_lt bot_le htl)
      have hW_eq' := hgeo.w_eq htl
      have hW_fun : (fun s : ℝ => (X ω).W s.toNNReal) = (X ω).realDriver := rfl
      rw [add_assoc, hW_fun, sum_integral_eq_wdrift hg w₁ hWg t] at hW_eq'
      -- Also get `sImg s (X ω).realDriver (s.sign * x) t = s.sign * x + ∫ 2 / (V - W)` from `img_eq`/`limg_eq`!
      have hV_eq : sImg s (X ω).realDriver (s.sign * x) t =
          s.sign * x + ∫ r in (0 : ℝ)..(t : ℝ),
            2 / (sImg s (X ω).realDriver (s.sign * x) r - (X ω).realDriver r) := by
        cases s
        · simp only [sImg, Side.sign, neg_mul, one_mul]
          have h := limg_eq hg hg0 (show -x ≤ 0 by linarith) (fun u hu =>
            hsL u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) htl))
          refine h.trans ?_; congr 1
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le t.coe_nonneg]
          exact ae_of_all _ fun r hr => by rw [coe_toNNReal_of hr.1.le]
        · simp only [sImg, Side.sign, one_mul]
          have h := img_eq hg hg0 hx.le (fun u hu =>
            hsR u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) htl))
          refine h.trans ?_; congr 1
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le t.coe_nonneg]
          exact ae_of_all _ fun r hr => by rw [coe_toNNReal_of hr.1.le]
      have hY0 : Y 0 ω = -(s.sign * x) := by
        simp only [Y, ζ, if_pos h0l, hW0]
        have hB0 : B 0 ω = 0 := by
          have := hw_up.w_eq h0l; simp [hW0] at this; exact this.resolve_left hsqk.ne'
        have hV0 : sImg s (X ω).realDriver (s.sign * x) 0 = s.sign * x :=
          sImg_zero_eq hg hg0 s (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact hx.le)
        simp only [NNReal.coe_zero]
        rw [hB0, mul_zero, sub_zero, hV0]; ring
      have hYt : Y t ω = (X ω).W t - √k * B t ω - sImg s (X ω).realDriver (s.sign * x) t := if_pos htl
      rw [hYt, hY0, hW_eq', hV_eq]
      have h1t : IntervalIntegrable (wdrift w₁ (X ω).realDriver) volume 0 t :=
        h1.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨t.coe_nonneg, by exact_mod_cast ht.trans (hτT ω)⟩))
      have h2t : IntervalIntegrable (fun u => 2 / ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u))
          volume 0 t :=
        h2.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨t.coe_nonneg, by exact_mod_cast ht.trans (hτT ω)⟩))
      have hneg : (∫ r in (0 : ℝ)..(t : ℝ), 2 / (sImg s (X ω).realDriver (s.sign * x) r - (X ω).realDriver r)) =
          -(∫ r in (0 : ℝ)..(t : ℝ), 2 / ((X ω).realDriver r - sImg s (X ω).realDriver (s.sign * x) r)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r _ => by
          rw [show sImg s (X ω).realDriver (s.sign * x) r - (X ω).realDriver r =
            -((X ω).realDriver r - sImg s (X ω).realDriver (s.sign * x) r) by ring, div_neg]
      rw [hneg, show ∫ r in (0 : ℝ)..(t : ℝ), y r ω =
        (∫ r in (0 : ℝ)..(t : ℝ), wdrift w₁ (X ω).realDriver r) +
        (∫ r in (0 : ℝ)..(t : ℝ), 2 / ((X ω).realDriver r - sImg s (X ω).realDriver (s.sign * x) r)) from
        intervalIntegral.integral_add h1t h2t]
      ring
    have hgapY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → δ ≤ |√k * B t ω + Y t ω| := by
      filter_upwards [hτ_lt, hgap_s] with ω hτl hgs t ht
      have htl : (t : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hτl
      have h1 : √k * B t ω + Y t ω = (X ω).realDriver t - sImg s (X ω).realDriver (s.sign * x) t := by
        simp only [Y, if_pos htl, realDriver_coe]; ring
      rw [h1]; exact (hgs t ht).2
    have hη_lt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < τ ω → ηMark s x t ω = √k / (√k * B t ω + Y t ω) := by
      filter_upwards [hτ_lt, hgap_s] with ω hτl hgs t ht
      have htl : (t : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht.le) hτl
      have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
      have hUc : ∀ _ : Fin 1, ContinuousOn (fun r : ℝ≥0 => sImg s (X ω).realDriver (s.sign * x) r)
          {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := fun _ => by
        cases s
        · exact (continuous_limg_nn hg _).continuousOn
        · exact (continuous_rightImg_nn hg _).continuousOn
      have hcut := cutDrift_eq_of_lt (τ := τe) (ζ := ζ) (F := Frec) (W := Wp)
        (U := fun _ t ω => sImg s (X ω).realDriver (s.sign * x) t) hFrec_c (min_le_right _ _) (hXc ω).continuousOn hUc
        (lt_min (ENNReal.coe_lt_coe.2 ht) htl)
      have h1 : √k * B t ω + Y t ω = (X ω).W t - sImg s (X ω).realDriver (s.sign * x) t := by
        simp only [Y, if_pos htl]; ring
      rw [show ηMark s x t ω = _ from hcut, h1]
      simp only [Frec, Wp, recipCut_of_le hδ (by simpa [realDriver_coe] using (hgs t ht.le).2), div_eq_mul_inv]
    have hη_gt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω < t → ηMark s x t ω = 0 :=
      ae_of_all _ fun ω t ht => cutDrift_eq_zero (lt_of_le_of_lt (min_le_left _ _) (ENNReal.coe_lt_coe.2 ht))
    have hito := log_abs_ito_ae hB hBc hk hδ hτT hY_ad hτ_st hY_int hgapY hηp hηb hηreg hη_lt hη_gt
    filter_upwards [hito, hτ_lt, hW_eq] with ω h1 hτl ⟨hW0, hp1, _, _⟩
    have h0l : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := lt_of_le_of_lt (ENNReal.coe_le_coe.2 bot_le) hτl
    have hB0 : B 0 ω = 0 := by
      have := (hp1.isSLEPathUpTo le_rfl).w_eq h0l
      simp [hW0] at this; exact this.resolve_left hsqk.ne'
    have hg : Continuous (X ω).realDriver :=
      N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
    have hg0 : (X ω).realDriver 0 = 0 := by show (X ω).W (0 : ℝ).toNNReal = 0; simp [hW0]
    have hXτ : √k * B (τ ω) ω + Y (τ ω) ω = (X ω).realDriver (τ ω) - sImg s (X ω).realDriver (s.sign * x) (τ ω) := by
      dsimp only [Y]; rw [if_pos hτl]; simp only [realDriver_coe]; ring
    have hX0 : √k * B 0 ω + Y 0 ω = -(s.sign * x) := by
      have hV0 : sImg s (X ω).realDriver (s.sign * x) 0 = s.sign * x :=
        sImg_zero_eq hg hg0 s (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact hx.le)
      simp only [Y, if_pos h0l, hW0, hB0, NNReal.coe_zero, hV0]; ring
    rw [hXτ, hX0] at h1
    rw [h1]
    have hcongr1 : ∫ u in (0 : ℝ)..(τ ω : ℝ), (√k * B u.toNNReal ω + Y u.toNNReal ω)⁻¹ * y u ω =
        ∫ u in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u)⁻¹ * y u ω := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (τ ω).coe_nonneg]
      exact ae_of_all _ fun u hu => by
        have hul : (u.toNNReal : ℝ≥0∞) < ζ ω :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) hτl
        simp only [Y, if_pos hul]
        have heq : √k * B u.toNNReal ω + ((X ω).W u.toNNReal - √k * B u.toNNReal ω -
            sImg s (X ω).realDriver (s.sign * x) (u.toNNReal : ℝ)) =
            (X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u := by
          rw [coe_toNNReal_of hu.1.le]; show _ = (X ω).W u.toNNReal - _; ring
        rw [heq]
    have hcongr2 : ∫ u in (0 : ℝ)..(τ ω : ℝ), (√k * B u.toNNReal ω + Y u.toNNReal ω)⁻¹ ^ 2 =
        ∫ u in (0 : ℝ)..(τ ω : ℝ), ((X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u)⁻¹ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (τ ω).coe_nonneg]
      exact ae_of_all _ fun u hu => by
        have hul : (u.toNNReal : ℝ≥0∞) < ζ ω :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) hτl
        simp only [Y, if_pos hul]
        have heq : √k * B u.toNNReal ω + ((X ω).W u.toNNReal - √k * B u.toNNReal ω -
            sImg s (X ω).realDriver (s.sign * x) (u.toNNReal : ℝ)) =
            (X ω).realDriver u - sImg s (X ω).realDriver (s.sign * x) u := by
          rw [coe_toNNReal_of hu.1.le]; show _ = (X ω).W u.toNNReal - _; ring
        rw [heq]
    rw [hcongr1, hcongr2]
  -- Helper: single-wall `log (martVal p k u g (τ ω)) - log (martVal p k u g 0)` identity!
  -- Sum `hmark_ito` (weighted by `b_i / k`), `log_abs_integral_sub` (for pair/opening gaps), and `dflow` definition!
  let sepDrift (u : Side → Wall) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
    (if p.required .left then ∑ i : (u .left).Idx, (u .left).diff i / (g r - sImg .left g (-(u .left).pos i) r) else 0) +
    (if p.required .right then ∑ j : (u .right).Idx, (u .right).diff j / (g r - sImg .right g ((u .right).pos j) r) else 0)
  let wallStoch (u : Side → Wall) (t : ℝ≥0) (ω : Ω) : ℝ :=
    (if p.required .left then ∑ i : (u .left).Idx, ((u .left).diff i / k) * ηMark .left ((u .left).pos i) t ω else 0) +
    (if p.required .right then ∑ j : (u .right).Idx, ((u .right).diff j / k) * ηMark .right ((u .right).pos j) t ω else 0)
  have hsingle_wall : ∀ (u : Side → Wall) (hu : ∀ s, p.required s → (u s).valid)
      (hbot_u : ∀ s, p.required s → (u s).bottom = (u₁ s).bottom),
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω →
        (∀ s, p.required s → ∀ i : (u s).Idx,
          sAlive s (X ω).realDriver (s.sign * (u s).pos i) t ∧
          δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * (u s).pos i) t| ∧
          δ ≤ |sImg s (X ω).realDriver (s.sign * (u s).pos i) t - sImg s (X ω).realDriver 0 t| ∧
          δ ≤ |sImg s (X ω).realDriver (s.sign * (u s).pos i) t - sImg s.opp (X ω).realDriver 0 t|) ∧
        (∀ s, p.required s → ∀ i j : (u s).Idx, i < j →
          δ ≤ |sImg s (X ω).realDriver (s.sign * (u s).pos j) t -
               sImg s (X ω).realDriver (s.sign * (u s).pos i) t|) ∧
        (p.required .left → p.required .right →
          ∀ (i : (u .left).Idx) (j : (u .right).Idx),
            δ ≤ |sImg .right (X ω).realDriver ((u .right).pos j) t -
                 sImg .left (X ω).realDriver (-(u .left).pos i) t|)) →
      ∀ᵐ ω ∂P, Real.log (martVal p k u (X ω).realDriver (τ ω)) -
          Real.log (martVal p k u (X ω).realDriver 0) =
        stochIntegral P 𝓕 B (wallStoch u) T ω +
        ∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((1 / k) * sepDrift u (X ω).realDriver r * sepDrift u₁ (X ω).realDriver r -
           (1 / (2 * k)) * sepDrift u (X ω).realDriver r ^ 2) := by
    intro u hu hbot_u hgu
    -- Combine the finite number of `hmark_ito` events on `.left` and `.right`!
    have hitoL : p.required .left → ∀ᵐ ω ∂P, ∀ i : (u .left).Idx,
        Real.log |(X ω).realDriver (τ ω) - sImg .left (X ω).realDriver (-(u .left).pos i) (τ ω)| -
          Real.log |(u .left).pos i| =
        stochIntegral P 𝓕 B (ηMark .left ((u .left).pos i)) T ω +
        (∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r)⁻¹ *
            (wdrift w₁ (X ω).realDriver r + 2 / ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r))) -
        (k / 2) * ∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r)⁻¹ ^ 2 := fun hL =>
      ae_all_iff.2 fun i => by
        have h := hmark_ito .left ((u .left).pos i) ((hu .left hL).2 i)
          (hgu.mono fun ω hω t ht => ⟨(hω t ht).1 .left hL i |>.1, (hω t ht).1 .left hL i |>.2.1⟩)
        simpa [Side.sign] using h
    have hitoR : p.required .right → ∀ᵐ ω ∂P, ∀ j : (u .right).Idx,
        Real.log |(X ω).realDriver (τ ω) - sImg .right (X ω).realDriver ((u .right).pos j) (τ ω)| -
          Real.log |(u .right).pos j| =
        stochIntegral P 𝓕 B (ηMark .right ((u .right).pos j)) T ω +
        (∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r)⁻¹ *
            (wdrift w₁ (X ω).realDriver r + 2 / ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r))) -
        (k / 2) * ∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r)⁻¹ ^ 2 := fun hR =>
      ae_all_iff.2 fun j => by
        have h := hmark_ito .right ((u .right).pos j) ((hu .right hR).2 j)
          (hgu.mono fun ω hω t ht => ⟨(hω t ht).1 .right hR j |>.1, (hω t ht).1 .right hR j |>.2.1⟩)
        simpa [Side.sign, abs_neg] using h
    -- Linearity of `stochIntegral` for `wallStoch u`:
    have hstoch_u : stochIntegral P 𝓕 B (wallStoch u) T =ᵐ[P] fun ω =>
        (if p.required .left then ∑ i : (u .left).Idx, ((u .left).diff i / k) * stochIntegral P 𝓕 B (ηMark .left ((u .left).pos i)) T ω else 0) +
        (if p.required .right then ∑ j : (u .right).Idx, ((u .right).diff j / k) * stochIntegral P 𝓕 B (ηMark .right ((u .right).pos j)) T ω else 0) := by
      have hside_lin : ∀ s : Side,
          let f : ℝ≥0 → Ω → ℝ := fun t ω =>
            if p.required s then ∑ i : (u s).Idx, ((u s).diff i / k) * ηMark s ((u s).pos i) t ω else 0
          StronglyAdapted 𝓕 f ∧ (∃ C, ∀ t ω, |f t ω| ≤ C) ∧ IsRiemannRegular P f ∧
          stochIntegral P 𝓕 B f T =ᵐ[P] fun ω =>
            if p.required s then ∑ i : (u s).Idx, ((u s).diff i / k) * stochIntegral P 𝓕 B (ηMark s ((u s).pos i)) T ω else 0 := by
        intro s
        by_cases hs : p.required s
        · simp only [if_pos hs]
          set M : ℝ := (∑ i : (u s).Idx, |(u s).diff i / k|) * (√k * δ⁻¹) + 1
          have hM : 0 ≤ M := by positivity
          have hm : ∀ i : (u s).Idx, StronglyAdapted 𝓕 (fun t ω => ((u s).diff i / k) * ηMark s ((u s).pos i) t ω) :=
            fun i t => ((hηMark_props s _ ((hu s hs).2 i)).1.stronglyAdapted t).const_mul _
          have hb : ∀ i : (u s).Idx, ∀ t ω, |((u s).diff i / k) * ηMark s ((u s).pos i) t ω| ≤ M := fun i t ω => by
            rw [abs_mul]
            have h1 := (hηMark_props s _ ((hu s hs).2 i)).2.1 t ω
            have h2 : |(u s).diff i / k| ≤ ∑ r : (u s).Idx, |(u s).diff r / k| :=
              Finset.single_le_sum (f := fun r : (u s).Idx => |(u s).diff r / k|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            have := mul_le_mul h2 h1 (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            linarith
          have hr : ∀ i : (u s).Idx, IsRiemannRegular P (fun t ω => ((u s).diff i / k) * ηMark s ((u s).pos i) t ω) := fun i => by
            filter_upwards [(hηMark_props s _ ((hu s hs).2 i)).2.2] with ω hω
            filter_upwards [hω] with r hr using (continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt hr
          have hsum_lin := stochIntegral_finset_sum_ae_eq hB (Finset.univ : Finset (u s).Idx)
            (fun i _ => hm i) hM (fun i _ => hb i) (fun i _ => hr i) T
          have hmul_lin : ∀ᵐ ω ∂P, ∀ i : (u s).Idx,
              stochIntegral P 𝓕 B (fun t ω => ((u s).diff i / k) * ηMark s ((u s).pos i) t ω) T ω =
              ((u s).diff i / k) * stochIntegral P 𝓕 B (ηMark s ((u s).pos i)) T ω :=
            ae_all_iff.2 fun i => stochIntegral_const_mul_ae_eq hB _
              (hηMark_props s _ ((hu s hs).2 i)).1.stronglyAdapted
              (hηMark_props s _ ((hu s hs).2 i)).2.1
              (hηMark_props s _ ((hu s hs).2 i)).2.2 T
          refine ⟨fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ => hm i t,
            ⟨(u s).steps.length * M, fun t ω => (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ => hb i t ω).trans (by simp))⟩, ?_, ?_⟩
          · have hall : ∀ᵐ ω ∂P, ∀ i : (u s).Idx, ∀ᵐ r ∂(volume : Measure ℝ),
                ContinuousWithinAt (fun v : ℝ≥0 => ((u s).diff i / k) * ηMark s ((u s).pos i) v ω) (Iic r.toNNReal) r.toNNReal :=
              ae_all_iff.2 hr
            filter_upwards [hall] with ω hω
            filter_upwards [ae_all_iff.2 hω] with r hr
            exact tendsto_finset_sum _ fun i _ => hr i
          · filter_upwards [hsum_lin, hmul_lin] with ω h1 h2
            rw [h1]; exact Finset.sum_congr rfl fun i _ => h2 i
        · simp only [if_neg hs]
          refine ⟨fun _ => stronglyMeasurable_const, ⟨0, fun _ _ => by simp⟩,
            ae_of_all _ fun _ => ae_of_all _ fun _ => continuousWithinAt_const, ?_⟩
          have h0 := stochIntegral_finset_sum_ae_eq hB (∅ : Finset Unit) (θ := fun _ _ _ => 0)
            (fun _ h => by simp at h) le_rfl (fun _ h => by simp at h) (fun _ h => by simp at h) T
          simpa using h0
      obtain ⟨hmL, ⟨CL, hbL⟩, hrL, hlinL⟩ := hside_lin .left
      obtain ⟨hmR, ⟨CR, hbR⟩, hrR, hlinR⟩ := hside_lin .right
      have hadd := N6_1.stochIntegral_add_ae_eq hB hmL hmR hbL hbR hrL hrR T
      filter_upwards [hadd, hlinL, hlinR] with ω ha h1 h2
      show stochIntegral P 𝓕 B (fun t ω => _ + _) T ω = _
      rw [ha, h1, h2]
    have hL_ev : ∀ᵐ ω ∂P, p.required .left → ∀ i : (u .left).Idx,
        Real.log |(X ω).realDriver (τ ω) - sImg .left (X ω).realDriver (-(u .left).pos i) (τ ω)| -
          Real.log |(u .left).pos i| =
        stochIntegral P 𝓕 B (ηMark .left ((u .left).pos i)) T ω +
        (∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r)⁻¹ *
            (wdrift w₁ (X ω).realDriver r + 2 / ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r))) -
        (k / 2) * ∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r)⁻¹ ^ 2 := by
      by_cases hL : p.required .left
      · exact (hitoL hL).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h hL
    have hR_ev : ∀ᵐ ω ∂P, p.required .right → ∀ j : (u .right).Idx,
        Real.log |(X ω).realDriver (τ ω) - sImg .right (X ω).realDriver ((u .right).pos j) (τ ω)| -
          Real.log |(u .right).pos j| =
        stochIntegral P 𝓕 B (ηMark .right ((u .right).pos j)) T ω +
        (∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r)⁻¹ *
            (wdrift w₁ (X ω).realDriver r + 2 / ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r))) -
        (k / 2) * ∫ r in (0 : ℝ)..(τ ω : ℝ),
          ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r)⁻¹ ^ 2 := by
      by_cases hR : p.required .right
      · exact (hitoR hR).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => absurd h hR
    filter_upwards [hτ_lt, hW_eq, hgu, hstoch_u, hL_ev, hR_ev] with
      ω hτl ⟨hW0, hp1, hsR, hsL⟩ hguω hsu hLe hRe
    -- Now purely deterministic at this fixed `ω`!
    set g := (X ω).realDriver
    set τ₀ := τ ω
    have hg : Continuous g := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
    have hg0 : g 0 = 0 := by show (X ω).W (0 : ℝ).toNNReal = 0; simp [hW0]
    -- Helper: `log |V₁ τ₀ - V₂ τ₀| - log |V₁ 0 - V₂ 0| = ∫_0^{τ₀} (-2 / ((g r - V₁ r) * (g r - V₂ r))) dr`
    -- via `log_abs_integral_sub` for ANY two force images `V₁, V₂` staying `≥ δ` apart on `[0, τ₀]`!
    have hpair_log : ∀ (s₁ s₂ : Side) (x₁ x₂ : ℝ) (hx₁ : 0 ≤ s₁.sign * x₁) (hx₂ : 0 ≤ s₂.sign * x₂),
        (∀ r ∈ Icc (0 : ℝ) (τ₀ : ℝ), δ ≤ |sImg s₁ g x₁ r - sImg s₂ g x₂ r|) →
        Real.log |sImg s₁ g x₁ τ₀ - sImg s₂ g x₂ τ₀| - Real.log |sImg s₁ g x₁ 0 - sImg s₂ g x₂ 0| =
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), (-2) / ((g r - sImg s₁ g x₁ r) * (g r - sImg s₂ g x₂ r)) := by
      intro s₁ s₂ x₁ x₂ hx₁ hx₂ hdist
      have hInt : ∀ (s' : Side) (x' : ℝ) (hx' : 0 ≤ s'.sign * x'),
          IntervalIntegrable (fun r => 2 / (sImg s' g x' r - g r)) volume 0 (τ₀ : ℝ) ∧
          ∀ r ∈ Icc (0 : ℝ) (τ₀ : ℝ),
            sImg s' g x' r = sImg s' g x' 0 + ∫ v in (0 : ℝ)..r, 2 / (sImg s' g x' v - g v) := by
        intro s' x' hx'
        have hi : IntervalIntegrable (fun r => 2 / (sImg s' g x' r - g r)) volume 0 (τ₀ : ℝ) := by
          have h1 : IntervalIntegrable (fun r => (g r - sImg s' g x' r)⁻¹) volume 0 (τ₀ : ℝ) := by
            cases s'
            · exact intervalIntegrable_limgInv hg x' τ₀
            · exact intervalIntegrable_gapInv hg x' τ₀
          refine (h1.const_mul (-2)).congr_ae (ae_of_all _ fun r => ?_)
          dsimp only; rw [show sImg s' g x' r - g r = -(g r - sImg s' g x' r) by ring, div_neg, div_eq_mul_inv]; ring
        refine ⟨hi, fun r hr => ?_⟩
        have hrt : r.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
        have hrl : (r.toNNReal : ℝ≥0∞) < (X ω).life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrt) hτl
        rw [sImg_zero_eq hg hg0 s' hx']
        cases s'
        · have hx'0 : x' ≤ 0 := by simp [Side.sign] at hx'; linarith
          have h := limg_eq hg hg0 hx'0 fun u hu => hsL u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) hrl)
          rw [Real.coe_toNNReal r hr.1] at h
          refine h.trans ?_; congr 1
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hr.1]; exact ae_of_all _ fun v hv => by rw [coe_toNNReal_of hv.1.le]; rfl
        · have hx'0 : 0 ≤ x' := by simpa [Side.sign] using hx'
          have h := img_eq hg hg0 hx'0 fun u hu => hsR u (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) hrl)
          rw [Real.coe_toNNReal r hr.1] at h
          refine h.trans ?_; congr 1
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hr.1]; exact ae_of_all _ fun v hv => by rw [coe_toNNReal_of hv.1.le]; rfl
      obtain ⟨hi1, he1⟩ := hInt s₁ x₁ hx₁
      obtain ⟨hi2, he2⟩ := hInt s₂ x₂ hx₂
      have hlog := log_abs_integral_sub τ₀.coe_nonneg hδ (hi1.sub hi2)
        (Y := fun r => sImg s₁ g x₁ r - sImg s₂ g x₂ r)
        (fun r hr => by
          rw [he1 r hr, he2 r hr, intervalIntegral.integral_sub
            (hi1.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le τ₀.coe_nonneg]; exact hr)))
            (hi2.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le τ₀.coe_nonneg]; exact hr)))]; ring)
        hdist
      rw [hlog]
      -- Simplify `(V₁ - V₂)⁻¹ * (2/(V₁ - g) - 2/(V₂ - g)) = -2 / ((g - V₁) * (g - V₂))` a.e. (off the null collision set of `O_s`)!
      have hcoll1 : ∀ᵐ r : ℝ, 0 ≤ r → g r ≠ sImg s₁ g x₁ r := by
        cases s₁
        · have h0 := (isForcePath_limg hg x₁).2.2.2
          rw [ae_iff]; refine measure_mono_null (fun r hr => ?_) h0
          simp only [mem_ofPred_eq, not_imp, not_not] at hr
          refine ⟨hr.1, ?_⟩; dsimp only [sImg] at hr ⊢
          rw [Real.coe_toNNReal _ hr.1, hr.2]
        · have h0 := (isForcePath_rightImg hg x₁).2.2.2
          rw [ae_iff]; refine measure_mono_null (fun r hr => ?_) h0
          simp only [mem_ofPred_eq, not_imp, not_not] at hr
          refine ⟨hr.1, ?_⟩; dsimp only [sImg] at hr ⊢
          rw [Real.coe_toNNReal _ hr.1, hr.2]
      have hcoll2 : ∀ᵐ r : ℝ, 0 ≤ r → g r ≠ sImg s₂ g x₂ r := by
        cases s₂
        · have h0 := (isForcePath_limg hg x₂).2.2.2
          rw [ae_iff]; refine measure_mono_null (fun r hr => ?_) h0
          simp only [mem_ofPred_eq, not_imp, not_not] at hr
          refine ⟨hr.1, ?_⟩; dsimp only [sImg] at hr ⊢
          rw [Real.coe_toNNReal _ hr.1, hr.2]
        · have h0 := (isForcePath_rightImg hg x₂).2.2.2
          rw [ae_iff]; refine measure_mono_null (fun r hr => ?_) h0
          simp only [mem_ofPred_eq, not_imp, not_not] at hr
          refine ⟨hr.1, ?_⟩; dsimp only [sImg] at hr ⊢
          rw [Real.coe_toNNReal _ hr.1, hr.2]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le τ₀.coe_nonneg]
      filter_upwards [hcoll1, hcoll2] with r hc1 hc2 hr
      have hne1 : g r - sImg s₁ g x₁ r ≠ 0 := sub_ne_zero.2 (hc1 hr.1.le)
      have hne2 : g r - sImg s₂ g x₂ r ≠ 0 := sub_ne_zero.2 (hc2 hr.1.le)
      have hne1' : sImg s₁ g x₁ r - g r ≠ 0 := fun h => hne1 (by linarith)
      have hne2' : sImg s₂ g x₂ r - g r ≠ 0 := fun h => hne2 (by linarith)
      have hne12 : sImg s₁ g x₁ r - sImg s₂ g x₂ r ≠ 0 := by
        intro h0; have := hdist r ⟨hr.1.le, hr.2⟩; rw [h0, abs_zero] at this; linarith
      field_simp [hne1, hne2, hne1', hne2', hne12]; ring
    -- Helper: `log (sDflow s g (s.sign * x) τ₀) = ∫_0^{τ₀} (-2 / (g r - sImg s g (s.sign * x) r)^2) dr`!
    have hdflow_log : ∀ (s : Side) (x : ℝ) (hx : 0 < x),
        (∀ t : ℝ≥0, t ≤ τ₀ → sAlive s g (s.sign * x) t) →
        Real.log (sDflow s g (s.sign * x) τ₀) =
          ∫ r in (0 : ℝ)..(τ₀ : ℝ), (-2) / (g r - sImg s g (s.sign * x) r) ^ 2 := by
      intro s x hx hal
      cases s
      · simp only [sDflow, Side.sign, neg_mul, one_mul, neg_neg, dflow, Real.log_exp]
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le τ₀.coe_nonneg] at hr
        have halr : Alive (fun v => -g v) x τ₀ := by
          have := hal τ₀ le_rfl; simpa [sAlive, Side.sign] using this
        have h1 : sImg .left g (-x) r = -(gImg (fun v => -g v) x r) := by
          change -rightImg (fun s => -g s) (-(-x)) r = _
          have hneg_c : Continuous (fun v => -g v) := Continuous.neg hg
          rw [neg_neg, rightImg_eq_gImg hneg_c hr.1 (halr.mono hr.2)]
        rw [h1, show g r - -gImg (fun v => -g v) x r = cflow (fun v => -g v) x r by unfold gImg; ring]
        ring
      · simp only [sDflow, Side.sign, one_mul, dflow, Real.log_exp]
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le τ₀.coe_nonneg] at hr
        have halr : Alive g x τ₀ := by
          have := hal τ₀ le_rfl; simpa [sAlive, Side.sign] using this
        have h1 : sImg .right g x r = gImg g x r := rightImg_eq_gImg hg hr.1 (halr.mono hr.2)
        rw [h1, show g r - gImg g x r = -cflow g x r by unfold gImg; ring, neg_sq]
        ring
    -- Helper: split `wdrift w₁ g r = openWeight p u₁ .left / (g r - OL r) + openWeight p u₁ .right / (g r - OR r) + sepDrift u₁ g r`!
    have hwdrift_split : ∀ r : ℝ,
        wdrift w₁ g r =
          openWeight p u₁ .left / (g r - sImg .left g 0 r) +
          openWeight p u₁ .right / (g r - sImg .right g 0 r) +
          sepDrift u₁ g r := by
      intro r
      have hL : msum w₁.left (fun x => (g r - limg g x r)⁻¹) =
          openWeight p u₁ .left / (g r - sImg .left g 0 r) +
          (if p.required .left then ∑ i : (u₁ .left).Idx, (u₁ .left).diff i / (g r - sImg .left g (-(u₁ .left).pos i) r) else 0) := by
        unfold w₁ wallWord openWeight
        dsimp only
        by_cases hL : p.required .left
        · simp only [if_pos hL]; rw [msum_wall_marks]
          simp only [Side.sign, neg_mul, one_mul, sImg, div_eq_mul_inv]
        · simp [if_neg hL, msum, sImg, div_eq_mul_inv]
      have hR : msum w₁.right (fun x => gapInv g x r) =
          openWeight p u₁ .right / (g r - sImg .right g 0 r) +
          (if p.required .right then ∑ j : (u₁ .right).Idx, (u₁ .right).diff j / (g r - sImg .right g ((u₁ .right).pos j) r) else 0) := by
        unfold w₁ wallWord openWeight
        dsimp only
        by_cases hR : p.required .right
        · simp only [if_pos hR]; rw [msum_wall_marks]
          simp only [Side.sign, one_mul, gapInv, sImg, div_eq_mul_inv]
        · simp [if_neg hR, msum, gapInv, sImg, div_eq_mul_inv]
      unfold wdrift sepDrift
      rw [hL, hR]; ring
    -- Expand `log (martVal p k u g τ₀) - log (martVal p k u g 0)` by `Real.log_mul`, `Real.log_prod`, `Real.log_rpow`,
    -- substitute `hLe`, `hRe`, `hpair_log`, `hdflow_log`, and simplify the integrand a.e. using `single_wall_drift_eq`!
    -- Notice all `Real.log` terms are on positive factors by `hguω` and `martVal0_pos hu`!
    have hlog_pos : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log (a * b) = Real.log a + Real.log b :=
      fun ha hb => Real.log_mul ha.ne' hb.ne'
    -- Verify the integrand identity a.e. via `single_wall_drift_eq` (with empty index `Fin 0` on unrequired shores)!
    have hcollL : ∀ᵐ r : ℝ, 0 ≤ r → g r ≠ sImg .left g 0 r := by
      have h0 := (isForcePath_limg hg 0).2.2.2
      rw [ae_iff]; refine measure_mono_null (fun r hr => ?_) h0
      simp only [mem_ofPred_eq, not_imp, not_not] at hr
      refine ⟨hr.1, ?_⟩; show sImg .left g 0 ((r.toNNReal : ℝ≥0) : ℝ) = g ((r.toNNReal : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hr.1, hr.2]
    have hcollR : ∀ᵐ r : ℝ, 0 ≤ r → g r ≠ sImg .right g 0 r := by
      have h0 := (isForcePath_rightImg hg 0).2.2.2
      rw [ae_iff]; refine measure_mono_null (fun r hr => ?_) h0
      simp only [mem_ofPred_eq, not_imp, not_not] at hr
      refine ⟨hr.1, ?_⟩; show sImg .right g 0 ((r.toNNReal : ℝ≥0) : ℝ) = g ((r.toNNReal : ℝ≥0) : ℝ)
      rw [Real.coe_toNNReal _ hr.1, hr.2]
    -- Helper: expand `Real.log (shoreMart k (u s) s (openWeight p u s.opp) g τ₀) - Real.log (... 0)` for `p.required s`
    -- and simplify the integrand directly to `(1/k) * Ds * sepDrift u₁ - (1/(2k)) * Ds^2`!
    have hshore_log : ∀ (s : Side) (hs : p.required s),
        let Ds : ℝ → ℝ := fun r => ∑ i : (u s).Idx, (u s).diff i / (g r - sImg s g (s.sign * (u s).pos i) r)
        IntervalIntegrable (fun r => (1 / k) * Ds r * sepDrift u₁ g r - (1 / (2 * k)) * Ds r ^ 2) volume 0 (τ₀ : ℝ) ∧
        Real.log (shoreMart k (u s) s (openWeight p u s.opp) g τ₀) -
          Real.log (shoreMart k (u s) s (openWeight p u s.opp) g 0) =
        (∑ i : (u s).Idx, ((u s).diff i / k) * stochIntegral P 𝓕 B (ηMark s ((u s).pos i)) T ω) +
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), ((1 / k) * Ds r * sepDrift u₁ g r - (1 / (2 * k)) * Ds r ^ 2) := by
      intro s hs Ds
      let ρ : (u s).Idx → ℝ := (u s).diff
      let V : (u s).Idx → ℝ → ℝ := fun i r => sImg s g (s.sign * (u s).pos i) r
      let ρs := openWeight p u₁ s
      let ρo := openWeight p u₁ s.opp
      have hopen_s : (u s).bottom = ρs := hbot_u s hs |> fun h => by
        simp only [ρs, openWeight, if_pos hs, h]
      have hopen_o : openWeight p u s.opp = ρo := by
        simp only [ρo, openWeight]; split_ifs with ho; exact hbot_u s.opp ho; rfl
      rw [hopen_o]
      -- Expand `log (shoreMart ... τ₀) - log (shoreMart ... 0)` into its 5 products
      have hpos_at : ∀ t : ℝ≥0, t ≤ τ₀ →
          (∀ i : (u s).Idx, 0 < sDflow s g (s.sign * (u s).pos i) t) ∧
          (∀ i j : (u s).Idx, i < j → 0 < |V j t - V i t|) ∧
          (∀ i : (u s).Idx, 0 < |V i t - sImg s g 0 t|) ∧
          (∀ i : (u s).Idx, 0 < |g t - V i t|) ∧
          (∀ i : (u s).Idx, 0 < |V i t - sImg s.opp g 0 t|) := fun t ht =>
        ⟨fun i => sDflow_pos _ _ _ _,
         fun i j hij => lt_of_lt_of_le hδ ((hguω t ht).2.1 s hs i j hij),
         fun i => lt_of_lt_of_le hδ ((hguω t ht).1 s hs i).2.2.1,
         fun i => lt_of_lt_of_le hδ ((hguω t ht).1 s hs i).2.1,
         fun i => lt_of_lt_of_le hδ ((hguω t ht).1 s hs i).2.2.2⟩
      have hexp_t : ∀ t : ℝ≥0, t ≤ τ₀ →
          Real.log (shoreMart k (u s) s ρo g t) =
          (∑ i : (u s).Idx, hExponent k (ρ i) * Real.log (sDflow s g (s.sign * (u s).pos i) t)) +
          (∑ i : (u s).Idx, ∑ j : (u s).Idx, if i < j then
            (ρ i * ρ j / (2 * k)) * Real.log |V j t - V i t| else 0) +
          (∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * Real.log |V i t - sImg s g 0 t|) +
          (∑ i : (u s).Idx, (ρ i / k) * Real.log |g t - V i t|) +
          (∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * Real.log |V i t - sImg s.opp g 0 t|) := by
        intro t ht
        obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hpos_at t ht
        unfold shoreMart
        rw [hopen_s]
        have hP1 : 0 < ∏ i : (u s).Idx, sDflow s g (s.sign * (u s).pos i) t ^ hExponent k (ρ i) :=
          Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp1 i) _
        have hP2 : 0 < ∏ i : (u s).Idx, ∏ j : (u s).Idx,
            if i < j then |V j t - V i t| ^ (ρ i * ρ j / (2 * k)) else 1 :=
          Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
            split_ifs with hij; exact Real.rpow_pos_of_pos (hp2 i j hij) _; exact one_pos
        have hP3 : 0 < ∏ i : (u s).Idx, |V i t - sImg s g 0 t| ^ (ρ i * ρs / (2 * k)) :=
          Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp3 i) _
        have hP4 : 0 < ∏ i : (u s).Idx, |g t - V i t| ^ (ρ i / k) :=
          Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp4 i) _
        have hP5 : 0 < ∏ i : (u s).Idx, |V i t - sImg s.opp g 0 t| ^ (ρ i * ρo / (2 * k)) :=
          Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp5 i) _
        rw [hlog_pos (mul_pos (mul_pos (mul_pos hP1 hP2) hP3) hP4) hP5,
          hlog_pos (mul_pos (mul_pos hP1 hP2) hP3) hP4,
          hlog_pos (mul_pos hP1 hP2) hP3, hlog_pos hP1 hP2]
        rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hp1 i) _).ne',
          Real.log_prod fun i _ => (Finset.prod_pos fun j _ => by
            split_ifs with hij; exact Real.rpow_pos_of_pos (hp2 i j hij) _; exact one_pos).ne',
          Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hp3 i) _).ne',
          Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hp4 i) _).ne',
          Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hp5 i) _).ne']
        congr 1
        · congr 1
          · congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun i _ => by rw [Real.log_rpow (hp1 i)]
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Real.log_prod fun j _ => by
                  split_ifs with hij
                  · exact (Real.rpow_pos_of_pos (hp2 i j hij) _).ne'
                  · exact one_ne_zero]
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs with hij
                · rw [Real.log_rpow (hp2 i j hij)]
                · simp
            · refine Finset.sum_congr rfl fun i _ => by rw [Real.log_rpow (hp3 i)]
          · refine Finset.sum_congr rfl fun i _ => by rw [Real.log_rpow (hp4 i)]
        · refine Finset.sum_congr rfl fun i _ => by rw [Real.log_rpow (hp5 i)]
      have hexp0 := hexp_t 0 bot_le; rw [NNReal.coe_zero] at hexp0
      rw [hexp_t τ₀ le_rfl, hexp0]
      -- Each of the 5 terms is now an explicit integral (plus the stochastic integral for term 4)!
      have hterm1 : (∑ i : (u s).Idx, hExponent k (ρ i) * Real.log (sDflow s g (s.sign * (u s).pos i) τ₀)) -
          (∑ i : (u s).Idx, hExponent k (ρ i) * Real.log (sDflow s g (s.sign * (u s).pos i) 0)) =
          ∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sDflow_zero, Real.log_one, mul_zero, sub_zero,
          hdflow_log s ((u s).pos i) ((hu s hs).2 i) (fun t ht => ((hguω t ht).1 s hs i).1),
          ← intervalIntegral.integral_const_mul]
      have hterm2 : (∑ i : (u s).Idx, ∑ j : (u s).Idx, if i < j then (ρ i * ρ j / (2 * k)) * Real.log |V j τ₀ - V i τ₀| else 0) -
          (∑ i : (u s).Idx, ∑ j : (u s).Idx, if i < j then (ρ i * ρ j / (2 * k)) * Real.log |V j 0 - V i 0| else 0) =
          ∑ i : (u s).Idx, ∑ j : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [← mul_sub, hpair_log s s (s.sign * (u s).pos j) (s.sign * (u s).pos i)
            (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact ((hu s hs).2 j).le)
            (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact ((hu s hs).2 i).le)
            (fun r hr => by
              have hrt : r.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
              have := (hguω r.toNNReal hrt).2.1 s hs i j hij
              rwa [Real.coe_toNNReal r hr.1] at this),
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun r _ => by ring
        · simp
      have hterm3 : (∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * Real.log |V i τ₀ - sImg s g 0 τ₀|) -
          (∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * Real.log |V i 0 - sImg s g 0 0|) =
          ∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, hpair_log s s (s.sign * (u s).pos i) 0
          (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact ((hu s hs).2 i).le) (by simp)
          (fun r hr => by
            have hrt : r.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
            have := ((hguω r.toNNReal hrt).1 s hs i).2.2.1
            rwa [Real.coe_toNNReal r hr.1] at this),
          ← intervalIntegral.integral_const_mul]
      have hterm5 : (∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * Real.log |V i τ₀ - sImg s.opp g 0 τ₀|) -
          (∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * Real.log |V i 0 - sImg s.opp g 0 0|) =
          ∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, hpair_log s s.opp (s.sign * (u s).pos i) 0
          (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact ((hu s hs).2 i).le) (by simp)
          (fun r hr => by
            have hrt : r.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
            have := ((hguω r.toNNReal hrt).1 s hs i).2.2.2
            rwa [Real.coe_toNNReal r hr.1] at this),
          ← intervalIntegral.integral_const_mul]
      have hterm4 : (∑ i : (u s).Idx, (ρ i / k) * Real.log |g τ₀ - V i τ₀|) -
          (∑ i : (u s).Idx, (ρ i / k) * Real.log |g 0 - V i 0|) =
          (∑ i : (u s).Idx, (ρ i / k) * stochIntegral P 𝓕 B (ηMark s ((u s).pos i)) T ω) +
          (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) -
          (k / 2) * (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), (ρ i / k) * (g r - V i r)⁻¹ ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hV0 : |g 0 - V i 0| = |(u s).pos i| := by
          rw [hg0, zero_sub, abs_neg]
          have hpos_i : 0 ≤ s.sign * (s.sign * (u s).pos i) := by
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact ((hu s hs).2 i).le
          dsimp only [V]; rw [sImg_zero_eq hg hg0 s hpos_i, abs_mul, Side.abs_sign, one_mul]
        rw [← mul_sub, hV0]
        have hito_i : Real.log |g τ₀ - V i τ₀| - Real.log |(u s).pos i| =
            stochIntegral P 𝓕 B (ηMark s ((u s).pos i)) T ω +
            (∫ r in (0 : ℝ)..(τ₀ : ℝ), (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) -
            (k / 2) * ∫ r in (0 : ℝ)..(τ₀ : ℝ), (g r - V i r)⁻¹ ^ 2 := by
          cases s
          · simpa [V, g, Side.sign] using hLe hs i
          · simpa [V, g, Side.sign] using hRe hs i
        rw [hito_i, mul_sub, mul_add, ← intervalIntegral.integral_const_mul]
        have h1 : ∀ r, (ρ i / k) * ((g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) =
            (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r)) := fun _ => by ring
        have h2 : (ρ i / k) * ((k / 2) * ∫ r in (0 : ℝ)..(τ₀ : ℝ), (g r - V i r)⁻¹ ^ 2) =
            (k / 2) * ∫ r in (0 : ℝ)..(τ₀ : ℝ), (ρ i / k) * (g r - V i r)⁻¹ ^ 2 := by
          rw [intervalIntegral.integral_const_mul]; ring
        simp_rw [h1]; rw [h2]
      -- Pull all finite sums inside the single `intervalIntegral` (every term is `IntervalIntegrable` on `[0, τ₀]` because
      -- `|g r - V i r| ≥ δ` and `wdrift w₁` & `(g - O_s)⁻¹` are `IntervalIntegrable`!):
      have hVi_bdd : ∀ i : (u s).Idx, ∀ r ∈ Icc (0 : ℝ) (τ₀ : ℝ), δ ≤ |g r - V i r| := fun i r hr => by
        have hrt : r.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
        have := ((hguω r.toNNReal hrt).1 s hs i).2.1
        rwa [Real.coe_toNNReal r hr.1] at this
      have hVi_cont : ∀ i : (u s).Idx, ContinuousOn (fun r => (g r - V i r)⁻¹) (Icc 0 (τ₀ : ℝ)) := fun i => by
        have hcV : ContinuousOn (V i) (Icc 0 (τ₀ : ℝ)) := by
          cases s
          · exact (continuousOn_rightImg (Continuous.neg hg) _).neg.mono (fun r hr => hr.1)
          · exact (continuousOn_rightImg hg _).mono (fun r hr => hr.1)
        exact (hg.continuousOn.sub hcV).inv₀ fun r hr h0 => by
          have := hVi_bdd i r hr; change g r - V i r = 0 at h0; rw [h0, abs_zero] at this; linarith
      have hi_inv1 : ∀ i : (u s).Idx, IntervalIntegrable (fun r => (g r - V i r)⁻¹ * wdrift w₁ g r) volume 0 (τ₀ : ℝ) := by
        intro i
        have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg).1 (intervalIntegrable_wdrift hg w₁ τ₀)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg]
        refine (hw.norm.const_mul δ⁻¹).mono'
          (((hVi_cont i).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc |>.aestronglyMeasurable.mul
            hw.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => by
            rw [norm_mul, Real.norm_eq_abs, abs_inv]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hVi_bdd i r (Ioc_subset_Icc_self hr))) (norm_nonneg _))
      have hi_inv2 : ∀ i : (u s).Idx, IntervalIntegrable (fun r => (g r - V i r)⁻¹ ^ 2) volume 0 (τ₀ : ℝ) := fun i =>
        (((hVi_cont i).pow 2).intervalIntegrable_of_Icc τ₀.coe_nonneg)
      have hi_invO : ∀ (s' : Side) (i : (u s).Idx),
          IntervalIntegrable (fun r => (-2) / ((g r - V i r) * (g r - sImg s' g 0 r))) volume 0 (τ₀ : ℝ) := by
        intro s' i
        have hO : IntervalIntegrable (fun r => (g r - sImg s' g 0 r)⁻¹) volume 0 (τ₀ : ℝ) := by
          cases s'
          · exact intervalIntegrable_limgInv hg 0 τ₀
          · exact intervalIntegrable_gapInv hg 0 τ₀
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le τ₀.coe_nonneg] at hO ⊢
        refine (hO.norm.const_mul (2 * δ⁻¹)).mono' ?_ ?_
        · have hm : AEMeasurable (fun r => (-2 : ℝ) * (g r - V i r)⁻¹) (volume.restrict (Ioc 0 (τ₀ : ℝ))) :=
            (((hVi_cont i).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).const_mul (-2)
          refine (hm.aestronglyMeasurable.mul hO.aestronglyMeasurable).congr ?_
          exact ae_of_all _ fun r => by simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]; ring
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
          rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg, abs_two,
            Real.norm_eq_abs, abs_inv]
          have := inv_anti₀ hδ (hVi_bdd i r (Ioc_subset_Icc_self hr))
          nlinarith [norm_nonneg (g r - sImg s' g 0 r)⁻¹]
      have hi_t4 : ∀ i : (u s).Idx, IntervalIntegrable (fun r =>
          (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) volume 0 (τ₀ : ℝ) := fun i => by
        have hsum : IntervalIntegrable (fun r => (ρ i / k) * ((g r - V i r)⁻¹ * wdrift w₁ g r) +
            (2 * (ρ i / k)) * ((g r - V i r)⁻¹ ^ 2)) volume 0 (τ₀ : ℝ) :=
          ((hi_inv1 i).const_mul _).add ((hi_inv2 i).const_mul _)
        exact hsum.congr_ae (ae_of_all _ fun r => by dsimp only; rw [div_eq_mul_inv]; ring)
      have hi_t1 : ∀ i : (u s).Idx, IntervalIntegrable (fun r => hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) volume 0 (τ₀ : ℝ) := fun i =>
        ((hi_inv2 i).const_mul (hExponent k (ρ i) * (-2))).congr_ae (ae_of_all _ fun r => by dsimp only; rw [inv_pow, div_eq_mul_inv]; ring)
      have hi_t2 : ∀ i j : (u s).Idx, IntervalIntegrable (fun r =>
          if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) volume 0 (τ₀ : ℝ) := fun i j => by
        split_ifs
        · have hc : ContinuousOn (fun r => (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r)))) (Icc 0 (τ₀ : ℝ)) :=
            ((continuousOn_const (c := ρ i * ρ j / (2 * k))).mul
              ((continuousOn_const (c := (-2 : ℝ))).mul ((hVi_cont i).mul (hVi_cont j)))).congr fun r _ => by
              simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]
          exact hc.intervalIntegrable_of_Icc τ₀.coe_nonneg
        · exact intervalIntegrable_const
      -- Combine the 5 integrals cleanly!
      have hcomb :
          (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) -
          (k / 2) * (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), (ρ i / k) * (g r - V i r)⁻¹ ^ 2) +
          (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) +
          (∑ i : (u s).Idx, ∑ j : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) +
          (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r)))) +
          (∑ i : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r)))) =
          ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            ((∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) -
             (k / 2) * (∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ ^ 2) +
             (∑ i : (u s).Idx, hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) +
             (∑ i : (u s).Idx, ∑ j : (u s).Idx, if i < j then
               (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) +
             (∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r)))) +
             (∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r))))) := by
        have hI4 := intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => hi_t4 i)
        have hI4q := intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => (hi_inv2 i).const_mul (ρ i / k))
        have hI1 := intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => hi_t1 i)
        have hI2 := intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ =>
          intervalIntegrable_fun_sum Finset.univ fun j _ => hi_t2 i j)
        have hI2' : ∀ i : (u s).Idx, (∑ j : (u s).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) =
            ∫ r in (0 : ℝ)..(τ₀ : ℝ), ∑ j : (u s).Idx,
            if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0 :=
          fun i => (intervalIntegral.integral_finsetSum (s := Finset.univ) (fun j _ => hi_t2 i j)).symm
        have hI3 := intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => (hi_invO s i).const_mul (ρ i * ρs / (2 * k)))
        have hI5 := intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => (hi_invO s.opp i).const_mul (ρ i * ρo / (2 * k)))
        simp_rw [hI2']
        rw [← hI4, ← hI4q, ← intervalIntegral.integral_const_mul, ← hI1, ← hI2, ← hI3, ← hI5]
        have hiA : IntervalIntegrable (fun r => ∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) volume 0 (τ₀ : ℝ) :=
          intervalIntegrable_fun_sum Finset.univ fun i _ => hi_t4 i
        have hiB : IntervalIntegrable (fun r => (k / 2) * ∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ ^ 2) volume 0 (τ₀ : ℝ) :=
          (intervalIntegrable_fun_sum Finset.univ fun i _ => (hi_inv2 i).const_mul _).const_mul _
        have hiC : IntervalIntegrable (fun r => ∑ i : (u s).Idx, hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) volume 0 (τ₀ : ℝ) :=
          intervalIntegrable_fun_sum Finset.univ fun i _ => hi_t1 i
        have hiD : IntervalIntegrable (fun r => ∑ i : (u s).Idx, ∑ j : (u s).Idx,
            if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) volume 0 (τ₀ : ℝ) :=
          intervalIntegrable_fun_sum Finset.univ fun i _ =>
            intervalIntegrable_fun_sum Finset.univ fun j _ => hi_t2 i j
        have hiE : IntervalIntegrable (fun r => ∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r)))) volume 0 (τ₀ : ℝ) :=
          intervalIntegrable_fun_sum Finset.univ fun i _ => (hi_invO s i).const_mul _
        have hiF : IntervalIntegrable (fun r => ∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r)))) volume 0 (τ₀ : ℝ) :=
          intervalIntegrable_fun_sum Finset.univ fun i _ => (hi_invO s.opp i).const_mul _
        rw [← intervalIntegral.integral_sub hiA hiB,
          ← intervalIntegral.integral_add (hiA.sub hiB) hiC,
          ← intervalIntegral.integral_add ((hiA.sub hiB).add hiC) hiD,
          ← intervalIntegral.integral_add (((hiA.sub hiB).add hiC).add hiD) hiE,
          ← intervalIntegral.integral_add ((((hiA.sub hiB).add hiC).add hiD).add hiE) hiF]
      have hiA' : IntervalIntegrable (fun r => ∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) volume 0 (τ₀ : ℝ) :=
        intervalIntegrable_fun_sum Finset.univ fun i _ => hi_t4 i
      have hiB' : IntervalIntegrable (fun r => (k / 2) * ∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ ^ 2) volume 0 (τ₀ : ℝ) :=
        (intervalIntegrable_fun_sum Finset.univ fun i _ => (hi_inv2 i).const_mul _).const_mul (k / 2)
      have hiC' : IntervalIntegrable (fun r => ∑ i : (u s).Idx, hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) volume 0 (τ₀ : ℝ) :=
        intervalIntegrable_fun_sum Finset.univ fun i _ => hi_t1 i
      have hiD' : IntervalIntegrable (fun r => ∑ i : (u s).Idx, ∑ j : (u s).Idx,
          if i < j then (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) volume 0 (τ₀ : ℝ) :=
        intervalIntegrable_fun_sum Finset.univ fun i _ =>
          intervalIntegrable_fun_sum Finset.univ fun j _ => hi_t2 i j
      have hiE' : IntervalIntegrable (fun r => ∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r)))) volume 0 (τ₀ : ℝ) :=
        intervalIntegrable_fun_sum Finset.univ fun i _ => (hi_invO s i).const_mul _
      have hiF' : IntervalIntegrable (fun r => ∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r)))) volume 0 (τ₀ : ℝ) :=
        intervalIntegrable_fun_sum Finset.univ fun i _ => (hi_invO s.opp i).const_mul _
      have hiAll : IntervalIntegrable (fun r =>
          (∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) -
          (k / 2) * (∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ ^ 2) +
          (∑ i : (u s).Idx, hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) +
          (∑ i : (u s).Idx, ∑ j : (u s).Idx, if i < j then
            (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) +
          (∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r)))) +
          (∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r))))) volume 0 (τ₀ : ℝ) :=
        ((((hiA'.sub hiB').add hiC').add hiD').add hiE').add hiF'
      have hae_simpl : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) (τ₀ : ℝ) →
          (∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ * (wdrift w₁ g r + 2 / (g r - V i r))) -
          (k / 2) * (∑ i : (u s).Idx, (ρ i / k) * (g r - V i r)⁻¹ ^ 2) +
          (∑ i : (u s).Idx, hExponent k (ρ i) * (-2 / (g r - V i r) ^ 2)) +
          (∑ i : (u s).Idx, ∑ j : (u s).Idx, if i < j then
            (ρ i * ρ j / (2 * k)) * (-2 / ((g r - V i r) * (g r - V j r))) else 0) +
          (∑ i : (u s).Idx, (ρ i * ρs / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s g 0 r)))) +
          (∑ i : (u s).Idx, (ρ i * ρo / (2 * k)) * (-2 / ((g r - V i r) * (g r - sImg s.opp g 0 r)))) =
          (1 / k) * Ds r * sepDrift u₁ g r - (1 / (2 * k)) * Ds r ^ 2 := by
        rw [uIoc_of_le τ₀.coe_nonneg]
        filter_upwards [hcollL, hcollR] with r hcL hcR hr
        have hW_V : ∀ i : (u s).Idx, g r - V i r ≠ 0 := fun i h0 => by
          have := hVi_bdd i r ⟨hr.1.le, hr.2⟩; rw [h0, abs_zero] at this; linarith
        have hWOL : g r - sImg .left g 0 r ≠ 0 := sub_ne_zero.2 (hcL hr.1.le)
        have hWOR : g r - sImg .right g 0 r ≠ 0 := sub_ne_zero.2 (hcR hr.1.le)
        rw [hwdrift_split r]
        by_cases hsL : s = .left
        · subst hsL
          have h1 := single_wall_drift_eq hk (mL := (u .left).steps.length) (mR := 0)
            (u .left).diff Fin.elim0 (g r) (sImg .left g 0 r) (sImg .right g 0 r)
            (openWeight p u₁ .left) (openWeight p u₁ .right) (sepDrift u₁ g r)
            (fun i => sImg .left g (Side.left.sign * (u .left).pos i) r) Fin.elim0
            hW_V (fun i => i.elim0) hWOL hWOR
          simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero, add_zero] at h1
          simpa [ρ, V, ρs, ρo, Ds, Side.opp] using h1
        · have hsR : s = .right := by cases s <;> simp_all
          subst hsR
          have h1 := single_wall_drift_eq hk (mL := 0) (mR := (u .right).steps.length)
            Fin.elim0 (u .right).diff (g r) (sImg .left g 0 r) (sImg .right g 0 r)
            (openWeight p u₁ .left) (openWeight p u₁ .right) (sepDrift u₁ g r)
            Fin.elim0 (fun i => sImg .right g (Side.right.sign * (u .right).pos i) r)
            (fun i => i.elim0) hW_V hWOL hWOR
          simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero, zero_add, add_zero] at h1
          simpa [ρ, V, ρs, ρo, Ds, Side.opp] using h1
      refine ⟨hiAll.congr_ae (by rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; exact hae_simpl), ?_⟩
      rw [← intervalIntegral.integral_congr_ae hae_simpl, ← hcomb]
      dsimp only [ρ, V, ρs, ρo] at hterm1 hterm2 hterm3 hterm4 hterm5 ⊢
      linarith [hterm1, hterm2, hterm3, hterm4, hterm5]
    -- Also expand `crossMart` log difference when both sides are required!
    have hcross_log : p.required .left → p.required .right →
        IntervalIntegrable (fun r => -(1 / k) *
          ((∑ i : (u .left).Idx, (u .left).diff i / (g r - sImg .left g (-(u .left).pos i) r)) *
           (∑ j : (u .right).Idx, (u .right).diff j / (g r - sImg .right g ((u .right).pos j) r)))) volume 0 (τ₀ : ℝ) ∧
        Real.log (crossMart k (u .left) (u .right) g τ₀) - Real.log (crossMart k (u .left) (u .right) g 0) =
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), -(1 / k) *
          ((∑ i : (u .left).Idx, (u .left).diff i / (g r - sImg .left g (-(u .left).pos i) r)) *
           (∑ j : (u .right).Idx, (u .right).diff j / (g r - sImg .right g ((u .right).pos j) r))) := by
      intro hL hR
      have hct : ∀ t : ℝ≥0, t ≤ τ₀ →
          Real.log (crossMart k (u .left) (u .right) g t) =
          ∑ i : (u .left).Idx, ∑ j : (u .right).Idx,
            ((u .left).diff i * (u .right).diff j / (2 * k)) *
              Real.log |sImg .right g ((u .right).pos j) t - sImg .left g (-(u .left).pos i) t| := fun t ht => by
        unfold crossMart
        rw [Real.log_prod fun i _ => (Finset.prod_pos fun j _ =>
          Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).2.2 hL hR i j)) _).ne']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_prod fun j _ => (Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).2.2 hL hR i j)) _).ne']
        refine Finset.sum_congr rfl fun j _ => by
          rw [Real.log_rpow (lt_of_lt_of_le hδ ((hguω t ht).2.2 hL hR i j))]
      have hint_ij : ∀ (i : (u .left).Idx) (j : (u .right).Idx),
          IntervalIntegrable (fun r => ((u .left).diff i * (u .right).diff j / (2 * k)) *
            (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r))))
            volume 0 (τ₀ : ℝ) := fun i j => by
        have hcL : ContinuousOn (fun r => (g r - sImg .left g (-(u .left).pos i) r)⁻¹) (Icc 0 (τ₀ : ℝ)) :=
          (hg.continuousOn.sub ((continuousOn_rightImg (Continuous.neg hg) _).neg.mono fun r hr => hr.1)).inv₀ fun r hr h0 => by
            have h1 := ((hguω r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).1 .left hL i).2.1
            rw [Real.coe_toNNReal r hr.1] at h1
            have h0' : g r - sImg .left g (-(u .left).pos i) r = 0 := by
              change g r - -rightImg (fun s => -g s) (-(-(u .left).pos i)) r = 0
              rw [neg_neg, sub_neg_eq_add]
              exact (show g r + rightImg (fun s => -g s) ((u .left).pos i) r =
                (g - fun x => -rightImg (fun s => -g s) (-(-(u .left).pos i)) x) r by
                  simp [Pi.sub_apply, neg_neg]).trans h0
            simp only [Side.sign, neg_mul, one_mul] at h1
            rw [h0', abs_zero] at h1; linarith
        have hcR : ContinuousOn (fun r => (g r - sImg .right g ((u .right).pos j) r)⁻¹) (Icc 0 (τ₀ : ℝ)) :=
          (hg.continuousOn.sub ((continuousOn_rightImg hg _).mono fun r hr => hr.1)).inv₀ fun r hr h0 => by
            have h1 := ((hguω r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).1 .right hR j).2.1
            rw [Real.coe_toNNReal r hr.1] at h1
            have h0' : g r - sImg .right g ((u .right).pos j) r = 0 := by simpa [sImg] using h0
            simp only [Side.sign, one_mul] at h1; rw [h0', abs_zero] at h1; linarith
        have hc : ContinuousOn (fun r => ((u .left).diff i * (u .right).diff j / (2 * k)) *
            (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r)))) (Icc 0 (τ₀ : ℝ)) :=
          ((continuousOn_const (c := (u .left).diff i * (u .right).diff j / (2 * k))).mul
            ((continuousOn_const (c := (-2 : ℝ))).mul (hcL.mul hcR))).congr fun r _ => by
            simp only [Pi.mul_apply, div_eq_mul_inv, mul_inv]
        exact hc.intervalIntegrable_of_Icc τ₀.coe_nonneg
      have hpoint : ∀ r ∈ uIoc (0 : ℝ) (τ₀ : ℝ),
          (∑ i : (u .left).Idx, ∑ j : (u .right).Idx,
            ((u .left).diff i * (u .right).diff j / (2 * k)) *
              (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r)))) =
          -(1 / k) *
            ((∑ i : (u .left).Idx, (u .left).diff i / (g r - sImg .left g (-(u .left).pos i) r)) *
             (∑ j : (u .right).Idx, (u .right).diff j / (g r - sImg .right g ((u .right).pos j) r))) := by
        intro r hr
        rw [uIoc_of_le τ₀.coe_nonneg] at hr
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hWL : g r - sImg .left g (-(u .left).pos i) r ≠ 0 := fun h0 => by
          have := ((hguω r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).1 .left hL i).2.1
          rw [Real.coe_toNNReal r hr.1.le] at this; simp only [Side.sign, neg_mul, one_mul] at this
          rw [h0, abs_zero] at this; linarith
        have hWR : g r - sImg .right g ((u .right).pos j) r ≠ 0 := fun h0 => by
          have := ((hguω r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)).1 .right hR j).2.1
          rw [Real.coe_toNNReal r hr.1.le] at this; simp only [Side.sign, one_mul] at this
          rw [h0, abs_zero] at this; linarith
        field_simp [hk.ne', hWL, hWR]
      have hiSum := intervalIntegrable_fun_sum Finset.univ fun i _ =>
        intervalIntegrable_fun_sum Finset.univ fun j _ => hint_ij i j
      refine ⟨hiSum.congr_ae (by rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; exact ae_of_all _ hpoint), ?_⟩
      have hct0 := hct 0 bot_le; rw [NNReal.coe_zero] at hct0
      rw [hct τ₀ le_rfl, hct0, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : (u .left).Idx,
          (∑ j : (u .right).Idx, ((u .left).diff i * (u .right).diff j / (2 * k)) *
            Real.log |sImg .right g ((u .right).pos j) τ₀ - sImg .left g (-(u .left).pos i) τ₀|) -
          (∑ j : (u .right).Idx, ((u .left).diff i * (u .right).diff j / (2 * k)) *
            Real.log |sImg .right g ((u .right).pos j) 0 - sImg .left g (-(u .left).pos i) 0|) =
          ∑ j : (u .right).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
            ((u .left).diff i * (u .right).diff j / (2 * k)) *
              (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r))) := by
        intro i
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_sub, hpair_log .right .left ((u .right).pos j) (-(u .left).pos i)
          (by simp [Side.sign, ((hu .right hR).2 j).le])
          (by simp [Side.sign, ((hu .left hL).2 i).le])
          (fun r hr => by
            have hrt : r.toNNReal ≤ τ₀ := Real.toNNReal_le_iff_le_coe.2 hr.2
            have := (hguω r.toNNReal hrt).2.2 hL hR i j
            rwa [Real.coe_toNNReal r hr.1] at this),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ => by ring
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      have h1 : ∀ i : (u .left).Idx, (∑ j : (u .right).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
          ((u .left).diff i * (u .right).diff j / (2 * k)) *
            (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r)))) =
          ∫ r in (0 : ℝ)..(τ₀ : ℝ), ∑ j : (u .right).Idx,
          ((u .left).diff i * (u .right).diff j / (2 * k)) *
            (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r))) :=
        fun i => (intervalIntegral.integral_finsetSum (s := Finset.univ) fun j _ => hint_ij i j).symm
      rw [show (∑ i : (u .left).Idx, ∑ j : (u .right).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ),
          ((u .left).diff i * (u .right).diff j / (2 * k)) *
            (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r)))) =
        ∑ i : (u .left).Idx, ∫ r in (0 : ℝ)..(τ₀ : ℝ), ∑ j : (u .right).Idx,
          ((u .left).diff i * (u .right).diff j / (2 * k)) *
            (-2 / ((g r - sImg .left g (-(u .left).pos i) r) * (g r - sImg .right g ((u .right).pos j) r)))
        from Finset.sum_congr rfl fun i _ => h1 i]
      rw [← intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ => intervalIntegrable_fun_sum Finset.univ fun j _ => hint_ij i j]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ hpoint)
    -- Positivity of `martVal p k u g t` for `t ∈ {0, τ₀}`:
    have hmv_pos : ∀ t : ℝ≥0, t ≤ τ₀ →
        0 < (if p.required .left then shoreMart k (u .left) .left (openWeight p u .right) g t else 1) ∧
        0 < (if p.required .right then shoreMart k (u .right) .right (openWeight p u .left) g t else 1) ∧
        0 < (if p.required .left ∧ p.required .right then crossMart k (u .left) (u .right) g t else 1) := by
      intro t ht
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with hL
        · unfold shoreMart
          refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sDflow_pos _ _ _ _) _
          · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
              split_ifs with hij; exact Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).2.1 .left hL i j hij)) _; exact one_pos
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).1 .left hL i).2.2.1) _
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).1 .left hL i).2.1) _
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).1 .left hL i).2.2.2) _
        · exact one_pos
      · split_ifs with hR
        · unfold shoreMart
          refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sDflow_pos _ _ _ _) _
          · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
              split_ifs with hij; exact Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).2.1 .right hR i j hij)) _; exact one_pos
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).1 .right hR i).2.2.1) _
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).1 .right hR i).2.1) _
          · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).1 .right hR i).2.2.2) _
        · exact one_pos
      · split_ifs with hLR
        · unfold crossMart
          exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
            Real.rpow_pos_of_pos (lt_of_lt_of_le hδ ((hguω t ht).2.2 hLR.1 hLR.2 i j)) _
        · exact one_pos
    obtain ⟨hLτ, hRτ, hCτ⟩ := hmv_pos τ₀ le_rfl
    obtain ⟨hL0, hR0, hC0⟩ := hmv_pos 0 bot_le
    unfold martVal
    have hlog0 : Real.log (((if p.required .left then shoreMart k (u .left) .left (openWeight p u .right) g 0 else 1) *
        (if p.required .right then shoreMart k (u .right) .right (openWeight p u .left) g 0 else 1)) *
        (if p.required .left ∧ p.required .right then crossMart k (u .left) (u .right) g 0 else 1)) =
      Real.log (if p.required .left then shoreMart k (u .left) .left (openWeight p u .right) g 0 else 1) +
      Real.log (if p.required .right then shoreMart k (u .right) .right (openWeight p u .left) g 0 else 1) +
      Real.log (if p.required .left ∧ p.required .right then crossMart k (u .left) (u .right) g 0 else 1) := by
      have := Real.log_mul (mul_pos hL0 hR0).ne' hC0.ne'
      have h2 := Real.log_mul hL0.ne' hR0.ne'
      simp only [NNReal.coe_zero] at this h2; linarith
    rw [Real.log_mul (mul_pos hLτ hRτ).ne' hCτ.ne', Real.log_mul hLτ.ne' hRτ.ne', hlog0, hsu]
    let DL : ℝ → ℝ := fun r => if p.required .left then
      ∑ i : (u .left).Idx, (u .left).diff i / (g r - sImg .left g (-(u .left).pos i) r) else 0
    let DR : ℝ → ℝ := fun r => if p.required .right then
      ∑ j : (u .right).Idx, (u .right).diff j / (g r - sImg .right g ((u .right).pos j) r) else 0
    have hL_part : IntervalIntegrable (fun r => (1 / k) * DL r * sepDrift u₁ g r - (1 / (2 * k)) * DL r ^ 2) volume 0 (τ₀ : ℝ) ∧
        Real.log (if p.required .left then shoreMart k (u .left) .left (openWeight p u .right) g τ₀ else 1) -
        Real.log (if p.required .left then shoreMart k (u .left) .left (openWeight p u .right) g 0 else 1) =
        (if p.required .left then ∑ i : (u .left).Idx, ((u .left).diff i / k) * stochIntegral P 𝓕 B (ηMark .left ((u .left).pos i)) T ω else 0) +
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), ((1 / k) * DL r * sepDrift u₁ g r - (1 / (2 * k)) * DL r ^ 2) := by
      by_cases hL : p.required .left
      · simpa only [DL, if_pos hL, Side.sign, Side.opp, neg_mul, one_mul] using hshore_log .left hL
      · simp [DL, if_neg hL]
    have hR_part : IntervalIntegrable (fun r => (1 / k) * DR r * sepDrift u₁ g r - (1 / (2 * k)) * DR r ^ 2) volume 0 (τ₀ : ℝ) ∧
        Real.log (if p.required .right then shoreMart k (u .right) .right (openWeight p u .left) g τ₀ else 1) -
        Real.log (if p.required .right then shoreMart k (u .right) .right (openWeight p u .left) g 0 else 1) =
        (if p.required .right then ∑ j : (u .right).Idx, ((u .right).diff j / k) * stochIntegral P 𝓕 B (ηMark .right ((u .right).pos j)) T ω else 0) +
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), ((1 / k) * DR r * sepDrift u₁ g r - (1 / (2 * k)) * DR r ^ 2) := by
      by_cases hR : p.required .right
      · simpa only [DR, if_pos hR, Side.sign, Side.opp, one_mul] using hshore_log .right hR
      · simp [DR, if_neg hR]
    have hC_part : IntervalIntegrable (fun r => -(1 / k) * (DL r * DR r)) volume 0 (τ₀ : ℝ) ∧
        Real.log (if p.required .left ∧ p.required .right then crossMart k (u .left) (u .right) g τ₀ else 1) -
        Real.log (if p.required .left ∧ p.required .right then crossMart k (u .left) (u .right) g 0 else 1) =
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), -(1 / k) * (DL r * DR r) := by
      by_cases hLR : p.required .left ∧ p.required .right
      · simpa only [DL, DR, if_pos hLR, if_pos hLR.1, if_pos hLR.2] using hcross_log hLR.1 hLR.2
      · have h0 : ∀ r, DL r * DR r = 0 := fun r => by
          by_cases hL : p.required .left
          · have hR : ¬ p.required .right := fun h => hLR ⟨hL, h⟩
            simp [DR, if_neg hR]
          · simp [DL, if_neg hL]
        simp [if_neg hLR, h0]
    have hcomb_int :
        (∫ r in (0 : ℝ)..(τ₀ : ℝ), ((1 / k) * DL r * sepDrift u₁ g r - (1 / (2 * k)) * DL r ^ 2)) +
        (∫ r in (0 : ℝ)..(τ₀ : ℝ), ((1 / k) * DR r * sepDrift u₁ g r - (1 / (2 * k)) * DR r ^ 2)) +
        (∫ r in (0 : ℝ)..(τ₀ : ℝ), -(1 / k) * (DL r * DR r)) =
        ∫ r in (0 : ℝ)..(τ₀ : ℝ), ((1 / k) * sepDrift u g r * sepDrift u₁ g r - (1 / (2 * k)) * sepDrift u g r ^ 2) := by
      rw [← intervalIntegral.integral_add hL_part.1 hR_part.1,
        ← intervalIntegral.integral_add (hL_part.1.add hR_part.1) hC_part.1]
      refine intervalIntegral.integral_congr fun r _ => ?_
      have hsep : sepDrift u g r = DL r + DR r := rfl
      rw [hsep]; ring
    linarith [hL_part.2, hR_part.2, hC_part.2, hcomb_int]
  -- Apply `hsingle_wall` to `u₂` and `u₁`!
  have hW1 := hsingle_wall u₁ hu₁ (fun _ _ => rfl)
    (hgood_gap.mono fun ω hω t ht => ⟨(hω t ht).1, (hω t ht).2.2.1, fun hL hR => ((hω t ht).2.2.2.2 hL hR).1⟩)
  have hW2 := hsingle_wall u₂ hu₂ (fun s hs => (hbot s hs).symm)
    (hgood_gap.mono fun ω hω t ht => ⟨(hω t ht).2.1, (hω t ht).2.2.2.1, fun hL hR => ((hω t ht).2.2.2.2 hL hR).2⟩)
  -- Identify `stochIntegral P 𝓕 B (wallStoch u₂) T - stochIntegral P 𝓕 B (wallStoch u₁) T = -stochIntegral P 𝓕 B θ T`!
  -- Because `wallStoch u₂ t ω - wallStoch u₁ t ω = -θ t ω` for all `t ≠ τ ω` (hence `riemannSum` converges to the same limit a.s.)!
  have hws_props : ∀ (u : Side → Wall) (hu : ∀ s, p.required s → (u s).valid),
      StronglyAdapted 𝓕 (wallStoch u) ∧ (∃ C, ∀ t ω, |wallStoch u t ω| ≤ C) ∧ IsRiemannRegular P (wallStoch u) := by
    intro u hu
    have hside : ∀ s : Side,
        let f : ℝ≥0 → Ω → ℝ := fun t ω =>
          if p.required s then ∑ i : (u s).Idx, ((u s).diff i / k) * ηMark s ((u s).pos i) t ω else 0
        StronglyAdapted 𝓕 f ∧ (∃ C, ∀ t ω, |f t ω| ≤ C) ∧ IsRiemannRegular P f := by
      intro s
      by_cases hs : p.required s
      · simp only [if_pos hs]
        refine ⟨fun t => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
            ((hηMark_props s _ ((hu s hs).2 i)).1.stronglyAdapted t).const_mul _,
          ⟨(∑ i : (u s).Idx, |(u s).diff i / k|) * (√k * δ⁻¹), fun t ω => by
            calc |∑ i : (u s).Idx, ((u s).diff i / k) * ηMark s ((u s).pos i) t ω|
                ≤ ∑ i : (u s).Idx, |((u s).diff i / k) * ηMark s ((u s).pos i) t ω| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : (u s).Idx, |(u s).diff i / k| * (√k * δ⁻¹) :=
                  Finset.sum_le_sum fun i _ => by
                    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hηMark_props s _ ((hu s hs).2 i)).2.1 t ω) (abs_nonneg _)
              _ = _ := by rw [← Finset.sum_mul]⟩, ?_⟩
        have hall : ∀ᵐ ω ∂P, ∀ i : (u s).Idx, ∀ᵐ r ∂(volume : Measure ℝ),
            ContinuousWithinAt (fun v : ℝ≥0 => ((u s).diff i / k) * ηMark s ((u s).pos i) v ω) (Iic r.toNNReal) r.toNNReal :=
          ae_all_iff.2 fun i => by
            filter_upwards [(hηMark_props s _ ((hu s hs).2 i)).2.2] with ω hω
            filter_upwards [hω] with r hr using (continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt hr
        filter_upwards [hall] with ω hω
        filter_upwards [ae_all_iff.2 hω] with r hr
        exact tendsto_finset_sum _ fun i _ => hr i
      · simp only [if_neg hs]
        exact ⟨fun _ => stronglyMeasurable_const, ⟨0, fun _ _ => by simp⟩,
          ae_of_all _ fun _ => ae_of_all _ fun _ => continuousWithinAt_const⟩
    obtain ⟨hmL, ⟨CL, hbL⟩, hrL⟩ := hside .left
    obtain ⟨hmR, ⟨CR, hbR⟩, hrR⟩ := hside .right
    refine ⟨fun t => (hmL t).add (hmR t), ⟨CL + CR, fun t ω => (abs_add_le _ _).trans (add_le_add (hbL t ω) (hbR t ω))⟩, ?_⟩
    filter_upwards [hrL, hrR] with ω hL hR
    filter_upwards [hL, hR] with r hrL' hrR' using hrL'.add hrR'
  obtain ⟨hm1, ⟨C1, hb1⟩, hr1⟩ := hws_props u₁ hu₁
  obtain ⟨hm2, ⟨C2, hb2⟩, hr2⟩ := hws_props u₂ hu₂
  -- `wallStoch u₂ + (-1) * wallStoch u₁ + θ` vanishes a.e. in time (`t ≠ τ ω`), so its `stochIntegral` is `0` a.s.!
  let diffθ : ℝ≥0 → Ω → ℝ := fun t ω => wallStoch u₂ t ω + (-1) * wallStoch u₁ t ω + θ t ω
  have hdiff_m : StronglyAdapted 𝓕 diffθ := fun t => ((hm2 t).add ((hm1 t).const_mul (-1))).add (hθp.stronglyAdapted t)
  have hdiff_b : ∀ t ω, |diffθ t ω| ≤ C2 + C1 + Cθ := fun t ω => by
    have h1 : |wallStoch u₂ t ω + (-1) * wallStoch u₁ t ω| ≤ C2 + C1 :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hb2 t ω) (hb1 t ω))
    exact (abs_add_le _ _).trans (add_le_add h1 (hθb t ω))
  have hdiff_r : IsRiemannRegular P diffθ := by
    filter_upwards [hr2, hr1, hθreg] with ω h2 h1 hθr
    filter_upwards [h2, h1, hθr] with r hr2' hr1' hrθ'
    exact (hr2'.add ((continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt hr1')).add hrθ'
  have hdiff_zero_int : stochIntegral P 𝓕 B diffθ T =ᵐ[P] fun _ => (0 : ℝ) := by
    -- By Itô isometry (`integral_sq_riemannSum_le` / `quadInt diffθ T = 0` a.s.):
    -- `E[(stochIntegral diffθ T)^2] = E[∫_0^T diffθ^2] = 0`!
    -- Even simpler: `doleansDensity` or `exists_subseq_ae_tendsto` + `L²` isometry from `GirsanovRiemann`!
    have hq0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≠ τ ω → diffθ t ω = 0 := by
      filter_upwards [hτ_lt, hgood_gap, hθ_lt, hθ_gt] with ω hτl hgg hθlt hθgt t hne
      have hη_lt' : ∀ (s : Side) (x : ℝ), 0 < x → t < τ ω →
          δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * x) t| →
          ηMark s x t ω = √k / ((X ω).realDriver t - sImg s (X ω).realDriver (s.sign * x) t) := by
        intro s x hx ht hgapx
        have hg := N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
        have hUc : ∀ _ : Fin 1, ContinuousOn (fun r : ℝ≥0 => sImg s (X ω).realDriver (s.sign * x) r)
            {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω} := fun _ => by
          cases s
          · exact (continuous_limg_nn hg _).continuousOn
          · exact (continuous_rightImg_nn hg _).continuousOn
        have hcut := cutDrift_eq_of_lt (τ := τe) (ζ := ζ) (F := Frec) (W := Wp)
          (U := fun _ t ω => sImg s (X ω).realDriver (s.sign * x) t) hFrec_c (min_le_right _ _) (hXc ω).continuousOn hUc
          (lt_min (ENNReal.coe_lt_coe.2 ht) (lt_trans (ENNReal.coe_lt_coe.2 ht) hτl))
        rw [show ηMark s x t ω = _ from hcut]
        simp only [Frec, Wp, realDriver_coe, recipCut_of_le hδ (by simpa [realDriver_coe] using hgapx), div_eq_mul_inv]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hw1_eq : wallStoch u₁ t ω = sepDrift u₁ (X ω).realDriver t / √k := by
          unfold wallStoch sepDrift
          have hL : (if p.required .left then ∑ i : (u₁ .left).Idx, ((u₁ .left).diff i / k) * ηMark .left ((u₁ .left).pos i) t ω else 0) =
              (if p.required .left then ∑ i : (u₁ .left).Idx, (u₁ .left).diff i / ((X ω).realDriver t - sImg .left (X ω).realDriver (-(u₁ .left).pos i) t) else 0) / √k := by
            by_cases hL : p.required .left
            · simp only [if_pos hL, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hη := hη_lt' .left ((u₁ .left).pos i) ((hu₁ .left hL).2 i) hlt ((hgg t hlt.le).1 .left hL i).2.1
              have hden : (X ω).realDriver t - sImg .left (X ω).realDriver (-(u₁ .left).pos i) t ≠ 0 := fun h0 => by
                have hg0 := ((hgg t hlt.le).1 .left hL i).2.1
                simp only [Side.sign, neg_mul, one_mul] at hg0; rw [h0, abs_zero] at hg0; linarith
              simp only [Side.sign, neg_mul, one_mul] at hη
              rw [hη]
              have hk_eq : k = √k * √k := (Real.mul_self_sqrt hk.le).symm
              conv_lhs => rw [hk_eq]
              field_simp [hsqk.ne', hden]; rw [Real.sqrt_sq hsqk.le]
            · simp [if_neg hL]
          have hR : (if p.required .right then ∑ j : (u₁ .right).Idx, ((u₁ .right).diff j / k) * ηMark .right ((u₁ .right).pos j) t ω else 0) =
              (if p.required .right then ∑ j : (u₁ .right).Idx, (u₁ .right).diff j / ((X ω).realDriver t - sImg .right (X ω).realDriver ((u₁ .right).pos j) t) else 0) / √k := by
            by_cases hR : p.required .right
            · simp only [if_pos hR, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hη := hη_lt' .right ((u₁ .right).pos j) ((hu₁ .right hR).2 j) hlt ((hgg t hlt.le).1 .right hR j).2.1
              have hden : (X ω).realDriver t - sImg .right (X ω).realDriver ((u₁ .right).pos j) t ≠ 0 := fun h0 => by
                have hg0 := ((hgg t hlt.le).1 .right hR j).2.1
                simp only [Side.sign, one_mul] at hg0; rw [h0, abs_zero] at hg0; linarith
              simp only [Side.sign, one_mul] at hη
              rw [hη]
              have hk_eq : k = √k * √k := (Real.mul_self_sqrt hk.le).symm
              conv_lhs => rw [hk_eq]
              field_simp [hsqk.ne', hden]; rw [Real.sqrt_sq hsqk.le]
            · simp [if_neg hR]
          rw [hL, hR, add_div]
        have hw2_eq : wallStoch u₂ t ω = sepDrift u₂ (X ω).realDriver t / √k := by
          unfold wallStoch sepDrift
          have hL : (if p.required .left then ∑ i : (u₂ .left).Idx, ((u₂ .left).diff i / k) * ηMark .left ((u₂ .left).pos i) t ω else 0) =
              (if p.required .left then ∑ i : (u₂ .left).Idx, (u₂ .left).diff i / ((X ω).realDriver t - sImg .left (X ω).realDriver (-(u₂ .left).pos i) t) else 0) / √k := by
            by_cases hL : p.required .left
            · simp only [if_pos hL, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hη := hη_lt' .left ((u₂ .left).pos i) ((hu₂ .left hL).2 i) hlt ((hgg t hlt.le).2.1 .left hL i).2.1
              have hden : (X ω).realDriver t - sImg .left (X ω).realDriver (-(u₂ .left).pos i) t ≠ 0 := fun h0 => by
                have hg0 := ((hgg t hlt.le).2.1 .left hL i).2.1
                simp only [Side.sign, neg_mul, one_mul] at hg0; rw [h0, abs_zero] at hg0; linarith
              simp only [Side.sign, neg_mul, one_mul] at hη
              rw [hη]
              have hk_eq : k = √k * √k := (Real.mul_self_sqrt hk.le).symm
              conv_lhs => rw [hk_eq]
              field_simp [hsqk.ne', hden]; rw [Real.sqrt_sq hsqk.le]
            · simp [if_neg hL]
          have hR : (if p.required .right then ∑ j : (u₂ .right).Idx, ((u₂ .right).diff j / k) * ηMark .right ((u₂ .right).pos j) t ω else 0) =
              (if p.required .right then ∑ j : (u₂ .right).Idx, (u₂ .right).diff j / ((X ω).realDriver t - sImg .right (X ω).realDriver ((u₂ .right).pos j) t) else 0) / √k := by
            by_cases hR : p.required .right
            · simp only [if_pos hR, Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hη := hη_lt' .right ((u₂ .right).pos j) ((hu₂ .right hR).2 j) hlt ((hgg t hlt.le).2.1 .right hR j).2.1
              have hden : (X ω).realDriver t - sImg .right (X ω).realDriver ((u₂ .right).pos j) t ≠ 0 := fun h0 => by
                have hg0 := ((hgg t hlt.le).2.1 .right hR j).2.1
                simp only [Side.sign, one_mul] at hg0; rw [h0, abs_zero] at hg0; linarith
              simp only [Side.sign, one_mul] at hη
              rw [hη]
              have hk_eq : k = √k * √k := (Real.mul_self_sqrt hk.le).symm
              conv_lhs => rw [hk_eq]
              field_simp [hsqk.ne', hden]; rw [Real.sqrt_sq hsqk.le]
            · simp [if_neg hR]
          rw [hL, hR, add_div]
        have hθ_sep : thetaRaw k w₁ w₂ (X ω).realDriver t =
            (sepDrift u₁ (X ω).realDriver t - sepDrift u₂ (X ω).realDriver t) / √k := by
          unfold thetaRaw
          congr 1
          have hw_split : ∀ (u : Side → Wall),
              wdrift (wallWord p u) (X ω).realDriver t =
              openWeight p u .left / ((X ω).realDriver t - sImg .left (X ω).realDriver 0 t) +
              openWeight p u .right / ((X ω).realDriver t - sImg .right (X ω).realDriver 0 t) +
              sepDrift u (X ω).realDriver t := fun u => by
            have hL : msum (wallWord p u).left (fun x => ((X ω).realDriver t - limg (X ω).realDriver x t)⁻¹) =
                openWeight p u .left / ((X ω).realDriver t - sImg .left (X ω).realDriver 0 t) +
                (if p.required .left then ∑ i : (u .left).Idx, (u .left).diff i / ((X ω).realDriver t - sImg .left (X ω).realDriver (-(u .left).pos i) t) else 0) := by
              unfold wallWord openWeight; dsimp only
              by_cases hL : p.required .left
              · simp only [if_pos hL]; rw [msum_wall_marks]
                simp only [Side.sign, neg_mul, one_mul, sImg, div_eq_mul_inv]
              · simp [if_neg hL, msum, sImg, div_eq_mul_inv]
            have hR : msum (wallWord p u).right (fun x => gapInv (X ω).realDriver x t) =
                openWeight p u .right / ((X ω).realDriver t - sImg .right (X ω).realDriver 0 t) +
                (if p.required .right then ∑ j : (u .right).Idx, (u .right).diff j / ((X ω).realDriver t - sImg .right (X ω).realDriver ((u .right).pos j) t) else 0) := by
              unfold wallWord openWeight; dsimp only
              by_cases hR : p.required .right
              · simp only [if_pos hR]; rw [msum_wall_marks]
                simp only [Side.sign, one_mul, gapInv, sImg, div_eq_mul_inv]
              · simp [if_neg hR, msum, gapInv, sImg, div_eq_mul_inv]
            unfold wdrift sepDrift; rw [hL, hR]; ring
          have hoL : openWeight p u₁ .left = openWeight p u₂ .left := by
            unfold openWeight; split_ifs with h; exact hbot .left h; rfl
          have hoR : openWeight p u₁ .right = openWeight p u₂ .right := by
            unfold openWeight; split_ifs with h; exact hbot .right h; rfl
          rw [hw_split u₁, hw_split u₂, hoL, hoR]; ring
        simp only [diffθ, hw1_eq, hw2_eq, hθlt t hlt, hθ_sep]; ring
      · have hη0 : ∀ s x, ηMark s x t ω = 0 := fun s x =>
          cutDrift_eq_zero (lt_of_le_of_lt (min_le_left _ _) (ENNReal.coe_lt_coe.2 hgt))
        simp only [diffθ, wallStoch, hη0, hθgt t hgt, mul_zero, Finset.sum_const_zero, ite_self, add_zero]
    -- Since `diffθ t ω = 0` for all `t ≠ τ ω`, `∫_0^T (stepFun diffθ n)^2 → 0` a.s., so by discrete Itô isometry
    -- `E[(riemannSum B diffθ n T)^2] → 0`, hence `stochIntegral P 𝓕 B diffθ T = 0` a.s.!
    have hL2_zero : Tendsto (fun n : ℕ => ∫ ω, riemannSum B diffθ (n + ⌈(T : ℝ)⌉₊) T ω ^ 2 ∂P) atTop (𝓝 0) := by
      have hiso : ∀ n : ℕ, ∫ ω, riemannSum B diffθ (n + ⌈(T : ℝ)⌉₊) T ω ^ 2 ∂P =
          ∫ ω, (∫ u in (0 : ℝ)..(T : ℝ), stepFun diffθ (n + ⌈(T : ℝ)⌉₊) u ω ^ 2) ∂P := fun n => by
        set m := n + ⌈(T : ℝ)⌉₊
        have hTm : T ≤ (m : ℝ≥0) := le_shift T n
        have hvm : ∀ j, Measurable[𝓕 (grid m j)] (diffθ (grid m j)) := fun j => (hdiff_m _).measurable
        have hvL2 : ∀ j, MemLp (diffθ (grid m j)) 2 P := fun j =>
          InteractingSLE.Girsanov.memLp_two_of_bdd ((hvm j).mono (𝓕.le _) le_rfl).aestronglyMeasurable (hdiff_b _)
        have hsum := InteractingSLE.Girsanov.integral_sq_sum_clamp hB (grid_mono m) hvm hvL2 0 T (cells m)
        have hr_eq : ∀ ω, riemannSum B diffθ m T ω =
            ∑ j ∈ Finset.range (cells m), diffθ (grid m j) ω *
              (B (InteractingSLE.Girsanov.clamp 0 T (grid m (j + 1))) ω -
               B (InteractingSLE.Girsanov.clamp 0 T (grid m j)) ω) := fun ω => by
          unfold riemannSum; simp only [InteractingSLE.Girsanov.clamp_zero_left]
        simp_rw [hr_eq]; rw [hsum]
        have hint : ∀ j ∈ Finset.range (cells m), Integrable (fun ω => diffθ (grid m j) ω ^ 2 *
            (((InteractingSLE.Girsanov.clamp 0 T (grid m (j + 1)) : ℝ≥0) : ℝ) -
              InteractingSLE.Girsanov.clamp 0 T (grid m j))) P := fun j _ =>
          (hvL2 j).integrable_sq.mul_const _
        simp_rw [← integral_mul_const]; rw [← integral_finsetSum _ hint]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        have hstep := InteractingSLE.Girsanov.integral_step_eq_sum'
          (fun j => diffθ (grid m j) ω ^ 2) (m := m) (N := cells m) (t := T)
          (by rw [grid_cells]; exact hTm)
        simp only [InteractingSLE.Girsanov.clamp_zero_left] at hstep ⊢
        rw [← hstep]; rfl
      simp_rw [hiso]
      have h0 : (0 : ℝ) = ∫ _ω : Ω, (0 : ℝ) ∂P := (integral_zero _ _).symm
      conv_rhs => rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ => (C2 + C1 + Cθ) ^ 2 * (T : ℝ))
        (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
      · have hTn : T ≤ ((n + ⌈(T : ℝ)⌉₊ : ℕ) : ℝ≥0) := le_shift T n
        have heq : (fun ω => ∫ u in (0 : ℝ)..(T : ℝ), stepFun diffθ (n + ⌈(T : ℝ)⌉₊) u ω ^ 2) =
            fun ω => dtSum (fun t ω => diffθ t ω ^ 2) (n + ⌈(T : ℝ)⌉₊) T ω := funext fun ω => by
          simpa [dtSum, stepFun] using InteractingSLE.Girsanov.integral_step_eq_sum'
            (fun i => diffθ (grid (n + ⌈(T : ℝ)⌉₊) i) ω ^ 2) (m := n + ⌈(T : ℝ)⌉₊)
            (N := cells (n + ⌈(T : ℝ)⌉₊)) (t := T) (by rw [grid_cells]; exact hTn)
        rw [heq]
        exact (Finset.measurable_sum _ fun i _ =>
          (((hdiff_m _).measurable.mono (𝓕.le _) le_rfl).pow_const 2).mul measurable_const).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ => sq_nonneg _)]
        calc ∫ u in (0 : ℝ)..(T : ℝ), stepFun diffθ (n + ⌈(T : ℝ)⌉₊) u ω ^ 2
            ≤ ∫ _u in (0 : ℝ)..(T : ℝ), (C2 + C1 + Cθ) ^ 2 := by
              refine intervalIntegral.integral_mono_on T.coe_nonneg ?_ intervalIntegrable_const fun u _ => ?_
              · exact intervalIntegrable_of_bdd (by
                  unfold stepFun
                  exact ((measurable_from_nat (f := fun k => diffθ (grid (n + ⌈(T : ℝ)⌉₊) k) ω)).comp
                    (measurable_stepIdx _)).pow_const 2)
                  (C := (C2 + C1 + Cθ) ^ 2) (fun u => by
                    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_b _ _) 2) _ _
              · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_b _ _) 2
          _ = (C2 + C1 + Cθ) ^ 2 * (T : ℝ) := by simp [mul_comm]
      · filter_upwards [hdiff_r, hq0] with ω hrω hqω
        have hstep := (InteractingSLE.Girsanov.tendsto_integral_stepFun hdiff_b hrω T (fun x => x ^ 2)
          (continuous_pow 2)).comp (tendsto_shift T)
        have hzero_q : ∫ u in (0 : ℝ)..(T : ℝ), diffθ u.toNNReal ω ^ 2 = 0 := by
          rw [intervalIntegral.integral_of_le T.coe_nonneg]
          refine setIntegral_eq_zero_of_ae_eq_zero ?_
          filter_upwards [ae_ne_real (τ ω : ℝ)] with u hne hu
          have hne' : u.toNNReal ≠ τ ω := fun h => hne (by rw [← h, Real.coe_toNNReal u hu.1.le])
          simp [hqω u.toNNReal hne']
        rwa [hzero_q] at hstep
    obtain ⟨ns, hns, hlim_st⟩ := InteractingSLE.Girsanov.exists_subseq_ae_tendsto hB hdiff_m hdiff_b hdiff_r
      T (fun n => n + ⌈(T : ℝ)⌉₊) (tendsto_shift T)
    -- Also `riemannSum B diffθ (ns k + ⌈T⌉) T → 0` in measure, hence a.e. along a further subsequence!
    have hm_zero : TendstoInMeasure P (fun k ω => riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have h0 : Tendsto (fun k => (∫ ω, riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω ^ 2 ∂P) / ε ^ 2) atTop (𝓝 0) := by
        simpa [zero_div] using (hL2_zero.comp hns.tendsto_atTop).div_const (ε ^ 2)
      have h0' : Tendsto (fun k => ENNReal.ofReal ((∫ ω, riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω ^ 2 ∂P) / ε ^ 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0' (fun _ => bot_le) fun k => ?_
      have hint : Integrable (fun ω => riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω ^ 2) P :=
        (InteractingSLE.Girsanov.memLp_riemannSum hB hdiff_m hdiff_b (ns k + ⌈(T : ℝ)⌉₊) T).integrable_sq
      have hsub : {ω | ε ≤ ‖riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω - 0‖} ⊆
          {ω | ε ^ 2 ≤ riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω ^ 2} := fun ω hω => by
        simp only [mem_setOf_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
        have := pow_le_pow_left₀ hε.le hω 2; rwa [sq_abs] at this
      calc P {ω | ε ≤ ‖riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω - 0‖}
          ≤ P {ω | ε ^ 2 ≤ riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω ^ 2} := measure_mono hsub
        _ ≤ ENNReal.ofReal ((∫ ω, riemannSum B diffθ (ns k + ⌈(T : ℝ)⌉₊) T ω ^ 2 ∂P) / ε ^ 2) := by
            have := mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal (ENNReal.ofReal (ε ^ 2))
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)] at this
            rw [ENNReal.ofReal_div_of_pos (pow_pos hε 2), ENNReal.le_div_iff_mul_le
              (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hε 2)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
            exact le_trans (mul_le_mul_of_nonneg_left (measure_mono fun ω hω => ENNReal.ofReal_le_ofReal hω) bot_le) this
    obtain ⟨ms, hms, hlim0⟩ := hm_zero.exists_seq_tendsto_ae
    filter_upwards [hlim_st, hlim0] with ω ⟨hl1, _, _⟩ hl0
    exact tendsto_nhds_unique (hl1.comp hms.tendsto_atTop) hl0
  -- Combine `hdiff_zero_int` with linearity of `stochIntegral`!
  have hst_add1 := N6_1.stochIntegral_add_ae_eq hB hm2 (fun t => (hm1 t).const_mul (-1)) hb2
    (fun t ω => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact hb1 t ω) hr2
    (by
      filter_upwards [hr1] with ω hω
      filter_upwards [hω] with r hr using (continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt hr) T
  have hst_neg1 := stochIntegral_const_mul_ae_eq hB (-1) hm1 hb1 hr1 T
  have hst_add2 := N6_1.stochIntegral_add_ae_eq hB
    (fun t => (hm2 t).add ((hm1 t).const_mul (-1))) hθp.stronglyAdapted
    (fun t ω => (abs_add_le _ _).trans (by rw [abs_mul, abs_neg, abs_one, one_mul]; exact add_le_add (hb2 t ω) (hb1 t ω)))
    hθb
    (by
      filter_upwards [hr2, hr1] with ω h2 h1
      filter_upwards [h2, h1] with r hr2' hr1' using
        hr2'.add ((continuous_const.mul continuous_id).continuousAt.comp_continuousWithinAt hr1'))
    hθreg T
  -- Finally, combine `hW1`, `hW2`, `hdiff_zero_int`, and exponentiate!
  filter_upwards [hW1, hW2, hdiff_zero_int, hst_add1, hst_neg1, hst_add2, hgood_gap, hθ_lt, hθ_gt, hW_eq] with
    ω hw1 hw2 hdz ha1 hn1 ha2 hgg hθlt hθgt ⟨hW0, _, _, _⟩
  have hg : Continuous (X ω).realDriver :=
    N6_1.continuous_realDriver (a := { toDrive := X ω, η := fun _ => 0 }) (hXc ω)
  have hg0 : (X ω).realDriver 0 = 0 := by show (X ω).W (0 : ℝ).toNNReal = 0; simp [hW0]
  have hst_eq : stochIntegral P 𝓕 B (wallStoch u₂) T ω - stochIntegral P 𝓕 B (wallStoch u₁) T ω =
      -stochIntegral P 𝓕 B θ T ω := by
    have h1 : stochIntegral P 𝓕 B diffθ T ω = 0 := hdz
    have h2 : stochIntegral P 𝓕 B diffθ T ω =
        stochIntegral P 𝓕 B (fun t ω => wallStoch u₂ t ω + (-1) * wallStoch u₁ t ω) T ω +
        stochIntegral P 𝓕 B θ T ω := ha2
    have h3 : stochIntegral P 𝓕 B (fun t ω => wallStoch u₂ t ω + (-1) * wallStoch u₁ t ω) T ω =
        stochIntegral P 𝓕 B (wallStoch u₂) T ω + stochIntegral P 𝓕 B (fun t ω => (-1) * wallStoch u₁ t ω) T ω := ha1
    have h4 : stochIntegral P 𝓕 B (fun t ω => (-1) * wallStoch u₁ t ω) T ω =
        (-1) * stochIntegral P 𝓕 B (wallStoch u₁) T ω := hn1
    linarith
  -- Identify `quadInt θ T ω` with `(1/k) * ∫_0^{τ ω} (sepDrift u₁ - sepDrift u₂)^2`!
  have hquad_eq : quadInt θ T ω / 2 =
      ∫ r in (0 : ℝ)..(τ ω : ℝ), (1 / (2 * k)) * (sepDrift u₁ (X ω).realDriver r - sepDrift u₂ (X ω).realDriver r) ^ 2 := by
    have hsub : IntervalIntegrable (fun r => θ r.toNNReal ω ^ 2) volume 0 T :=
      intervalIntegrable_of_bdd ((measurable_time_of_progressive hθp ω).pow_const 2)
        (C := Cθ ^ 2) (fun r => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθb _ _) 2) 0 T
    unfold quadInt
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hsub.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(τ ω).coe_nonneg, by exact_mod_cast hτT ω⟩)))
      (hsub.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le T.coe_nonneg]; exact ⟨(τ ω).coe_nonneg, by exact_mod_cast hτT ω⟩)))
    have hzero : ∫ r in (τ ω : ℝ)..(T : ℝ), θ r.toNNReal ω ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hτT ω)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hgt : τ ω < r.toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ((τ ω).coe_nonneg.trans hr.1.le)]; exact hr.1
      simp [hθgt _ hgt]
    rw [← hsplit, hzero, add_zero, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le (τ ω).coe_nonneg]
    filter_upwards [ae_ne_real (τ ω : ℝ)] with r hne hr
    have hlt : r.toNNReal < τ ω := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.1.le]; exact lt_of_le_of_ne hr.2 hne
    rw [hθlt _ hlt, Real.coe_toNNReal r hr.1.le]
    unfold thetaRaw
    have hwd : wdrift w₁ (X ω).realDriver r - wdrift w₂ (X ω).realDriver r =
        sepDrift u₁ (X ω).realDriver r - sepDrift u₂ (X ω).realDriver r := by
      have hw_split : ∀ (u : Side → Wall),
          wdrift (wallWord p u) (X ω).realDriver r =
          openWeight p u .left / ((X ω).realDriver r - sImg .left (X ω).realDriver 0 r) +
          openWeight p u .right / ((X ω).realDriver r - sImg .right (X ω).realDriver 0 r) +
          sepDrift u (X ω).realDriver r := fun u => by
        have hL : msum (wallWord p u).left (fun x => ((X ω).realDriver r - limg (X ω).realDriver x r)⁻¹) =
            openWeight p u .left / ((X ω).realDriver r - sImg .left (X ω).realDriver 0 r) +
            (if p.required .left then ∑ i : (u .left).Idx, (u .left).diff i / ((X ω).realDriver r - sImg .left (X ω).realDriver (-(u .left).pos i) r) else 0) := by
          unfold wallWord openWeight; dsimp only
          by_cases hL : p.required .left
          · simp only [if_pos hL]; rw [msum_wall_marks]
            simp only [Side.sign, neg_mul, one_mul, sImg, div_eq_mul_inv]
          · simp [if_neg hL, msum, sImg, div_eq_mul_inv]
        have hR : msum (wallWord p u).right (fun x => gapInv (X ω).realDriver x r) =
            openWeight p u .right / ((X ω).realDriver r - sImg .right (X ω).realDriver 0 r) +
            (if p.required .right then ∑ j : (u .right).Idx, (u .right).diff j / ((X ω).realDriver r - sImg .right (X ω).realDriver ((u .right).pos j) r) else 0) := by
          unfold wallWord openWeight; dsimp only
          by_cases hR : p.required .right
          · simp only [if_pos hR]; rw [msum_wall_marks]
            simp only [Side.sign, one_mul, gapInv, sImg, div_eq_mul_inv]
          · simp [if_neg hR, msum, gapInv, sImg, div_eq_mul_inv]
        unfold wdrift sepDrift; rw [hL, hR]; ring
      have hoL : openWeight p u₁ .left = openWeight p u₂ .left := by
        unfold openWeight; split_ifs with h; exact hbot .left h; rfl
      have hoR : openWeight p u₁ .right = openWeight p u₂ .right := by
        unfold openWeight; split_ifs with h; exact hbot .right h; rfl
      rw [hw_split u₁, hw_split u₂, hoL, hoR]; ring
    rw [hwd, div_pow, Real.sq_sqrt hk.le]; ring
  -- Subtract `hw1` from `hw2` and exponentiate!
  have hmv_pos_all : ∀ (u : Side → Wall) (hu : ∀ s, p.required s → (u s).valid) (t : ℝ≥0),
      t ≤ τ ω →
      (∀ s, p.required s → ∀ i : (u s).Idx,
        δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * (u s).pos i) t| ∧
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u s).pos i) t - sImg s (X ω).realDriver 0 t| ∧
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u s).pos i) t - sImg s.opp (X ω).realDriver 0 t|) →
      (∀ s, p.required s → ∀ i j : (u s).Idx, i < j →
        δ ≤ |sImg s (X ω).realDriver (s.sign * (u s).pos j) t -
             sImg s (X ω).realDriver (s.sign * (u s).pos i) t|) →
      (p.required .left → p.required .right →
        ∀ (i : (u .left).Idx) (j : (u .right).Idx),
          δ ≤ |sImg .right (X ω).realDriver ((u .right).pos j) t -
               sImg .left (X ω).realDriver (-(u .left).pos i) t|) →
      0 < martVal p k u (X ω).realDriver t := by
    intro u hu t ht h1 h2 h3
    unfold martVal
    refine mul_pos (mul_pos ?_ ?_) ?_
    · split_ifs with hL
      · unfold shoreMart
        refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sDflow_pos _ _ _ _) _
        · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
            split_ifs with hij; exact Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h2 .left hL i j hij)) _; exact one_pos
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h1 .left hL i).2.1) _
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h1 .left hL i).1) _
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h1 .left hL i).2.2) _
      · exact one_pos
    · split_ifs with hR
      · unfold shoreMart
        refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) ?_
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (sDflow_pos _ _ _ _) _
        · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
            split_ifs with hij; exact Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h2 .right hR i j hij)) _; exact one_pos
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h1 .right hR i).2.1) _
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h1 .right hR i).1) _
        · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h1 .right hR i).2.2) _
      · exact one_pos
    · split_ifs with hLR
      · unfold crossMart
        exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
          Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (h3 hLR.1 hLR.2 i j)) _
      · exact one_pos
  have hp1τ : 0 < martVal p k u₁ (X ω).realDriver (τ ω) :=
    hmv_pos_all u₁ hu₁ (τ ω) le_rfl (fun s hs i => ((hgg (τ ω) le_rfl).1 s hs i).2)
      (hgg (τ ω) le_rfl).2.2.1 (fun hL hR => ((hgg (τ ω) le_rfl).2.2.2.2 hL hR).1)
  have hp2τ : 0 < martVal p k u₂ (X ω).realDriver (τ ω) :=
    hmv_pos_all u₂ hu₂ (τ ω) le_rfl (fun s hs i => ((hgg (τ ω) le_rfl).2.1 s hs i).2)
      (hgg (τ ω) le_rfl).2.2.2.1 (fun hL hR => ((hgg (τ ω) le_rfl).2.2.2.2 hL hR).2)
  have hp10 : 0 < martVal p k u₁ (X ω).realDriver 0 := by rw [martVal_zero_eq hu₁ hg hg0]; exact martVal0_pos hu₁
  have hp20 : 0 < martVal p k u₂ (X ω).realDriver 0 := by rw [martVal_zero_eq hu₂ hg hg0]; exact martVal0_pos hu₂
  have hmr_pos : 0 < martRatio p k u₁ u₂ (X ω).realDriver (τ ω) :=
    div_pos (div_pos hp2τ hp1τ) (div_pos hp20 hp10)
  have hlog_mr : Real.log (martRatio p k u₁ u₂ (X ω).realDriver (τ ω)) =
      (Real.log (martVal p k u₂ (X ω).realDriver (τ ω)) - Real.log (martVal p k u₂ (X ω).realDriver 0)) -
      (Real.log (martVal p k u₁ (X ω).realDriver (τ ω)) - Real.log (martVal p k u₁ (X ω).realDriver 0)) := by
    unfold martRatio
    rw [Real.log_div (div_pos hp2τ hp1τ).ne' (div_pos hp20 hp10).ne',
      Real.log_div hp2τ.ne' hp1τ.ne', Real.log_div hp20.ne' hp10.ne']
    ring
  have hsep_cont : ∀ (u : Side → Wall) (hu : ∀ s, p.required s → (u s).valid)
      (hg_u : ∀ t : ℝ≥0, t ≤ τ ω → ∀ s, p.required s → ∀ i : (u s).Idx,
        δ ≤ |(X ω).realDriver t - sImg s (X ω).realDriver (s.sign * (u s).pos i) t|),
      ContinuousOn (sepDrift u (X ω).realDriver) (Icc 0 (τ ω : ℝ)) := by
    intro u hu hg_u
    unfold sepDrift
    refine ContinuousOn.add ?_ ?_
    · by_cases hL : p.required .left
      · simp only [if_pos hL]
        refine continuousOn_finset_sum _ fun i _ => continuousOn_const.div
          (hg.continuousOn.sub ((continuousOn_rightImg (Continuous.neg hg) _).neg.mono fun r hr => hr.1)) fun r hr h0 => by
            have := hg_u r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2) .left hL i
            rw [Real.coe_toNNReal r hr.1] at this; simp only [Side.sign, neg_mul, one_mul] at this
            rw [h0, abs_zero] at this; linarith
      · simp only [if_neg hL]; exact continuousOn_const
    · by_cases hR : p.required .right
      · simp only [if_pos hR]
        refine continuousOn_finset_sum _ fun j _ => continuousOn_const.div
          (hg.continuousOn.sub ((continuousOn_rightImg hg _).mono fun r hr => hr.1)) fun r hr h0 => by
            have := hg_u r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2) .right hR j
            rw [Real.coe_toNNReal r hr.1] at this; simp only [Side.sign, one_mul] at this
            rw [h0, abs_zero] at this; linarith
      · simp only [if_neg hR]; exact continuousOn_const
  have hc1 := hsep_cont u₁ hu₁ fun t ht s hs i => ((hgg t ht).1 s hs i).2.1
  have hc2 := hsep_cont u₂ hu₂ fun t ht s hs i => ((hgg t ht).2.1 s hs i).2.1
  have hi1 : IntervalIntegrable (fun r => (1 / k) * sepDrift u₁ (X ω).realDriver r * sepDrift u₁ (X ω).realDriver r -
      (1 / (2 * k)) * sepDrift u₁ (X ω).realDriver r ^ 2) volume 0 (τ ω : ℝ) :=
    (((continuousOn_const.mul hc1).mul hc1).sub (continuousOn_const.mul (hc1.pow 2))).intervalIntegrable_of_Icc (τ ω).coe_nonneg
  have hi2 : IntervalIntegrable (fun r => (1 / k) * sepDrift u₂ (X ω).realDriver r * sepDrift u₁ (X ω).realDriver r -
      (1 / (2 * k)) * sepDrift u₂ (X ω).realDriver r ^ 2) volume 0 (τ ω : ℝ) :=
    (((continuousOn_const.mul hc2).mul hc1).sub (continuousOn_const.mul (hc2.pow 2))).intervalIntegrable_of_Icc (τ ω).coe_nonneg
  have hint_sub : (∫ r in (0 : ℝ)..(τ ω : ℝ),
        ((1 / k) * sepDrift u₂ (X ω).realDriver r * sepDrift u₁ (X ω).realDriver r -
         (1 / (2 * k)) * sepDrift u₂ (X ω).realDriver r ^ 2)) -
      (∫ r in (0 : ℝ)..(τ ω : ℝ),
        ((1 / k) * sepDrift u₁ (X ω).realDriver r * sepDrift u₁ (X ω).realDriver r -
         (1 / (2 * k)) * sepDrift u₁ (X ω).realDriver r ^ 2)) =
      -(quadInt θ T ω / 2) := by
    rw [← intervalIntegral.integral_sub hi2 hi1, hquad_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ => by ring
  have hlog_final : Real.log (martRatio p k u₁ u₂ (X ω).realDriver (τ ω)) =
      -stochIntegral P 𝓕 B θ T ω - quadInt θ T ω / 2 := by
    rw [hlog_mr, hw2, hw1]
    linarith [hst_eq, hint_sub]
  unfold doleansDensity
  rw [← hlog_final, Real.exp_log hmr_pos]

end QV

end IGBlueprint.Lib.N7_2ItoLog
