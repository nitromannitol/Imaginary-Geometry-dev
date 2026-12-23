import IGBlueprint.Lib.N79_1CmnRngRad
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Node 79.1, `RingZero`

With weak boundary values 0 the mode `n` is `α (ρ^n - ρ^{-n})`, the mode 0 is `b log ρ`. The bound of the modes on one circle
then gives `‖mode n ρ‖ ≤ D (n+1) q^n (1-ρ)` with `q < 1`, and the Fourier series gives `|w z| ≤ K (1 - ‖z‖)` near the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex IGBlueprint Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Cmn

section

variable {r : ℝ} {w : ℂ → ℝ}

theorem near_one (hr1 : r < 1) : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), r < ρ ∧ ρ < 1 :=
  Ioo_mem_nhdsLT hr1

/-- A mode with a limit in `ℂ` has limit 0. -/
theorem mode_limC (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w) {n : ℕ}
    (ht : ∀ b : Bool, Tendsto (fun k : ℕ => ∫ z, w z * ringTest k n b z) atTop (𝓝 0)) {L : ℂ}
    (hL : Tendsto (mode w n) (𝓝[<] 1) (𝓝 L)) : L = 0 := by
  have h : ∀ b, part b L = 0 := fun b =>
    mode_lim hr hr1 hw (ht b) (((part_cont b).tendsto L).comp hL)
  exact Complex.ext (by simpa [part] using h false) (by simpa [part] using h true)

theorem mode_pos_eq (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w) {n : ℕ} (hn : n ≠ 0)
    (ht : ∀ b : Bool, Tendsto (fun k : ℕ => ∫ z, w z * ringTest k n b z) atTop (𝓝 0)) :
    ∃ α : ℂ, ∀ ρ : ℝ, r < ρ → ρ < 1 → mode w n ρ = -α * (((ρ ^ n)⁻¹ - ρ ^ n : ℝ) : ℂ) := by
  obtain ⟨α, β, h⟩ := mode_pos hr hw hn
  have hc : ContinuousAt (fun ρ : ℝ => α * (ρ : ℂ) ^ n + β * ((ρ : ℂ) ^ n)⁻¹) 1 := by
    have h1 : ContinuousAt (fun ρ : ℝ => (ρ : ℂ) ^ n) 1 := (Complex.continuous_ofReal.pow n).continuousAt
    exact (continuousAt_const.mul h1).add (continuousAt_const.mul (h1.inv₀ (by simp)))
  have hl : Tendsto (mode w n) (𝓝[<] 1) (𝓝 (α * ((1 : ℝ) : ℂ) ^ n + β * (((1 : ℝ) : ℂ) ^ n)⁻¹)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ((near_one hr1).mono fun ρ hρ => (h ρ hρ.1 hρ.2).symm)
  have h0 := mode_limC hr hr1 hw ht hl
  simp only [Complex.ofReal_one, one_pow, mul_one, inv_one] at h0
  refine ⟨α, fun ρ h1 h2 => ?_⟩
  rw [h ρ h1 h2, eq_neg_of_add_eq_zero_right h0]
  push_cast
  ring

theorem mode_zero_eq (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w)
    (ht : ∀ b : Bool, Tendsto (fun k : ℕ => ∫ z, w z * ringTest k 0 b z) atTop (𝓝 0)) :
    ∃ b : ℝ, ∀ ρ : ℝ, r < ρ → ρ < 1 → mode w 0 ρ = ((b * Real.log ρ : ℝ) : ℂ) := by
  obtain ⟨a, b, h⟩ := mode_zero hr hw
  have hc : ContinuousAt (fun ρ : ℝ => ((a + b * Real.log ρ : ℝ) : ℂ)) 1 :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_log one_ne_zero)))
  have hl : Tendsto (mode w 0) (𝓝[<] 1) (𝓝 ((a + b * Real.log 1 : ℝ) : ℂ)) :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ((near_one hr1).mono fun ρ hρ => (h ρ hρ.1 hρ.2).symm)
  have h0 := mode_limC hr hr1 hw ht hl
  rw [Real.log_one, mul_zero, add_zero, Complex.ofReal_eq_zero] at h0
  exact ⟨b, fun ρ h1 h2 => by rw [h ρ h1 h2, h0, zero_add]⟩

theorem mode_bound (hr : 0 < r) (hw : Harmonic (Rg r) w) {s : ℝ} (h1 : r < s) (h2 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖mode w n s‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    (circ_cont hr (w_cont hw) h1 h2).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  refine ⟨C * |2 * π - 0|, by positivity, fun n => ?_⟩
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
  rw [uIoc_of_le Real.two_pi_pos.le] at hθ
  have he : ‖cexp (n * θ * I)‖ = 1 := by
    rw [show (n : ℂ) * θ * I = ((n * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, he, mul_one, Complex.norm_real]
  exact hC θ (Ioc_subset_Icc_self hθ)

/-- The modes decay in `n` and vanish at the circle to first order. -/
theorem mode_decay (hr : 0 < r) (hr1 : r < 1) (hw : Harmonic (Rg r) w)
    (ht : ∀ (n : ℕ) (b : Bool), Tendsto (fun k : ℕ => ∫ z, w z * ringTest k n b z) atTop (𝓝 0)) :
    ∃ t D q : ℝ, r < t ∧ t < 1 ∧ 0 ≤ D ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (n : ℕ) (ρ : ℝ), t ≤ ρ → ρ < 1 →
      ‖mode w n ρ‖ ≤ D * (1 - ρ) * ((n + 1) * q ^ n) := by
  let s := (r + 1) / 2
  let t := (s + 1) / 2
  have hs1 : r < s := by simp only [s]; linarith
  have hs2 : s < 1 := by simp only [s]; linarith
  have ht1 : s < t := by simp only [t]; linarith
  have ht2 : t < 1 := by simp only [t]; linarith
  clear_value t
  clear_value s
  have hs0 : 0 < s := hr.trans hs1
  have ht0 : 0 < t := hs0.trans ht1
  obtain ⟨M, hM0, hM⟩ := mode_bound hr hw hs1 hs2
  obtain ⟨b, hb⟩ := mode_zero_eq hr hr1 hw (ht 0)
  have h1s : 0 < 1 - s := by linarith
  refine ⟨t, 2 * M / (1 - s) + |b| / t, s / t, hs1.trans ht1, ht2, by positivity, by positivity, (div_lt_one ht0).2 ht1,
    fun n ρ h1 h2 => ?_⟩
  have hρ0 : 0 < ρ := ht0.trans_le h1
  have h3 : 0 < 1 - ρ := by linarith
  have hrρ : r < ρ := (hs1.trans ht1).trans_le h1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hb ρ hrρ h2, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h4 : |Real.log ρ| ≤ (1 - ρ) / t := by
      rw [abs_of_nonpos (Real.log_nonpos hρ0.le h2.le)]
      have h5 := Real.one_sub_inv_le_log_of_pos hρ0
      have h6 : ρ⁻¹ - 1 = (1 - ρ) / ρ := by field_simp
      have h7 : (1 - ρ) / ρ ≤ (1 - ρ) / t := div_le_div_of_nonneg_left h3.le ht0 h1
      linarith
    have h8 : 0 ≤ 2 * M / (1 - s) * (1 - ρ) := by positivity
    have h9 := mul_le_mul_of_nonneg_left h4 (abs_nonneg b)
    have h10 : |b| * ((1 - ρ) / t) = |b| / t * (1 - ρ) := by ring
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    linarith
  · obtain ⟨α, hα⟩ := mode_pos_eq hr hr1 hw hn.ne' (ht n)
    have key : ∀ x : ℝ, 0 < x → (x ^ n)⁻¹ - x ^ n = (x ^ n)⁻¹ * (1 - x ^ (2 * n)) := by
      intro x hx
      have : x ^ n ≠ 0 := by positivity
      rw [two_mul, pow_add]; field_simp
    have hA : ‖α‖ * (1 - s) ≤ M * s ^ n := by
      have h4 := hM n
      rw [hα s hs1 hs2, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, key s hs0] at h4
      have h5 : s ^ (2 * n) ≤ s := by
        calc s ^ (2 * n) ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs2.le (by omega)
          _ = s := pow_one s
      have h6 : (s ^ n)⁻¹ * (1 - s) ≤ |(s ^ n)⁻¹ * (1 - s ^ (2 * n))| :=
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (le_abs_self _)
      have h7 := (mul_le_mul_of_nonneg_left h6 (norm_nonneg α)).trans h4
      have h8 : 0 < s ^ n := by positivity
      calc ‖α‖ * (1 - s) = ‖α‖ * ((s ^ n)⁻¹ * (1 - s)) * s ^ n := by field_simp
        _ ≤ M * s ^ n := mul_le_mul_of_nonneg_right h7 h8.le
    have hB : |(ρ ^ n)⁻¹ - ρ ^ n| ≤ (t ^ n)⁻¹ * (2 * n * (1 - ρ)) := by
      rw [key ρ hρ0]
      have h5 : ρ ^ (2 * n) ≤ 1 := pow_le_one₀ hρ0.le h2.le
      have h6 := one_add_mul_le_pow (a := ρ - 1) (by linarith) (2 * n)
      rw [add_sub_cancel] at h6
      push_cast at h6
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ ht0.le h1 n)) (by linarith) (by linarith)
        (by positivity)
    have hA' : ‖α‖ ≤ M * s ^ n / (1 - s) := (le_div_iff₀ h1s).2 hA
    rw [hα ρ hrρ h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc ‖α‖ * |(ρ ^ n)⁻¹ - ρ ^ n| ≤ M * s ^ n / (1 - s) * ((t ^ n)⁻¹ * (2 * n * (1 - ρ))) :=
          mul_le_mul hA' hB (abs_nonneg _) (by positivity)
      _ = 2 * M / (1 - s) * (1 - ρ) * (n * (s / t) ^ n) := by rw [div_pow]; field_simp
      _ ≤ (2 * M / (1 - s) + |b| / t) * (1 - ρ) * ((n + 1) * (s / t) ^ n) := by
          have : 0 ≤ |b| / t := by positivity
          gcongr <;> linarith

/-- A function on a circle is bounded by the sum of its modes. -/
theorem sum_modes (hr : 0 < r) (hw : Harmonic (Rg r) w) {ρ : ℝ} (h1 : r < ρ) (h2 : ρ < 1) {B : ℕ → ℝ}
    (hB : ∀ n, ‖mode w n ρ‖ ≤ B n) (hS : Summable fun m : ℤ => B m.natAbs) (θ : ℝ) :
    |w (circleMap 0 ρ θ)| ≤ ∑' m : ℤ, B m.natAbs := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hcirc : ∀ x : ℝ, (ρ : ℂ) * (AddCircle.toCircle (x : AddCircle (2 * π)) : ℂ) = circleMap 0 ρ x := by
    intro x
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap_zero, div_self Real.two_pi_pos.ne', one_mul]
  let f : C(AddCircle (2 * π), ℂ) := ⟨fun x => (w ((ρ : ℂ) * (AddCircle.toCircle x : ℂ)) : ℂ), by
    refine Complex.continuous_ofReal.comp ((w_cont hw).comp_continuous
      (continuous_const.mul (continuous_induced_dom.comp AddCircle.continuous_toCircle)) fun x => ?_)
    have : ‖(ρ : ℂ) * (AddCircle.toCircle x : ℂ)‖ = ρ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans h1)]
    exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩⟩
  have hfx : ∀ x : ℝ, f (x : AddCircle (2 * π)) = (w (circleMap 0 ρ x) : ℂ) := fun x => by
    simp only [f, ContinuousMap.coe_mk, hcirc]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hco : ∀ m : ℤ, ‖fourierCoeff f m‖ ≤ B m.natAbs := by
    intro m
    have hn : ‖∫ x in (0 : ℝ)..0 + 2 * π, fourier (-m) (x : AddCircle (2 * π)) • f (x : AddCircle (2 * π))‖ =
        ‖mode w m.natAbs ρ‖ := by
      rw [zero_add]
      rcases Int.natAbs_eq m with h | h
      · rw [← Complex.norm_conj (mode w m.natAbs ρ), mode, ← intervalIntegral.intervalIntegral_conj]
        congr 1
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [hfx, fourier_coe_apply, map_mul, Complex.conj_ofReal, conj_exp, smul_eq_mul]
        rw [mul_comm, ← Complex.exp_neg]
        congr 2
        generalize m.natAbs = N at h
        subst h
        push_cast
        field_simp
      · rw [mode]
        congr 1
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [hfx, fourier_coe_apply, smul_eq_mul]
        rw [mul_comm]
        congr 2
        generalize m.natAbs = N at h
        subst h
        push_cast
        field_simp
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, norm_smul, hn]
    refine le_trans ?_ (hB m.natAbs)
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one Real.two_pi_pos]
    linarith [Real.pi_gt_three]
  have hsum := has_pointwise_sum_fourier_series_of_summable (hS.of_norm_bounded hco) (θ : AddCircle (2 * π))
  rw [hfx] at hsum
  have := hsum.norm_le_of_bounded hS.hasSum fun m => by
    rw [norm_smul]
    have h3 : ‖fourier m (θ : AddCircle (2 * π))‖ = 1 := Circle.norm_coe _
    rw [h3, mul_one]
    exact hco m
  rwa [Complex.norm_real] at this

theorem summable_modes {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : Summable fun m : ℤ => ((m.natAbs : ℝ) + 1) * q ^ m.natAbs := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have h : Summable fun n : ℕ => ((n : ℝ) + 1) * q ^ n := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1 hq
    have b := summable_geometric_of_norm_lt_one hq
    refine (a.add b).congr fun n => ?_
    ring
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

end

/-- PART 4 of `CutMean`. -/
theorem ringZero : RingZero := by
  intro r w hr hr1 hw ht ε hε
  have hw' : Harmonic (Rg r) w := hw
  obtain ⟨t, D, q, h1, h2, hD, hq0, hq1, hdec⟩ := mode_decay hr hr1 hw' ht
  have hS := summable_modes hq0 hq1
  let S : ℝ := ∑' m : ℤ, ((m.natAbs : ℝ) + 1) * q ^ m.natAbs
  have hS0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  have hK : 0 < D * S + 1 := by positivity
  refine ⟨max t (1 - ε / (D * S + 1)), max_lt h2 (by linarith [div_pos hε hK]), fun z hz hz1 => ?_⟩
  have h3 : t < ‖z‖ := (le_max_left _ _).trans_lt hz
  have h4 : 1 - ‖z‖ < ε / (D * S + 1) := by linarith [(le_max_right t (1 - ε / (D * S + 1))).trans_lt hz]
  have h5 : circleMap 0 ‖z‖ (arg z) = z := by rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
  have h6 := sum_modes hr hw' (h1.trans h3) hz1 (B := fun n => D * (1 - ‖z‖) * (((n : ℝ) + 1) * q ^ n))
    (fun n => hdec n ‖z‖ h3.le hz1) (hS.mul_left _) (arg z)
  rw [h5, tsum_mul_left] at h6
  have h7 : 0 < 1 - ‖z‖ := by linarith
  calc |w z| ≤ D * (1 - ‖z‖) * S := h6
    _ ≤ (1 - ‖z‖) * (D * S + 1) := by linarith
    _ < ε := (lt_div_iff₀ hK).1 h4

end IGBlueprint.Lib.N79_1Cmn
