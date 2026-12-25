import MoT.S10Cj

/-!
# A1b, part M: a mean rate gives a limit, and almost sure convergence of the averages over `[2^j, 2^{j+1}]`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The constant of `rate_lim`. -/
def cR (C r : ℝ) : ℝ := C * (1 - Real.exp (-r))⁻¹ + C

theorem gap_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - Real.exp (-r) := by
  have : Real.exp (-r) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

theorem cR_nonneg {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) : 0 ≤ cR C r := by
  have := gap_pos hr; unfold cR; positivity

theorem lint_tri {f g k : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, ‖f ω - k ω‖ₑ ∂P ≤ ∫⁻ ω, ‖f ω - g ω‖ₑ ∂P + ∫⁻ ω, ‖g ω - k ω‖ₑ ∂P := by
  have hm : Measurable fun ω => ‖f ω - g ω‖ₑ := (hf.sub hg).enorm
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun ω => ?_
  have : f ω - k ω = (f ω - g ω) + (g ω - k ω) := by ring
  rw [this]; exact enorm_add_le _ _

variable {Z : ℝ × Ω → ℝ} {s₀ C r : ℝ}

theorem chain (hZ : Measurable Z) (hC : 0 ≤ C)
    (h : ∀ s ≥ s₀, ∀ τ, 0 ≤ τ → τ ≤ 1 → ∫⁻ ω, ‖Z (s + τ, ω) - Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s))))
    {s : ℝ} (hs : s₀ ≤ s) (m : ℕ) :
    ∫⁻ ω, ‖Z (s + m, ω) - Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s)) * ∑ i ∈ Finset.range m, Real.exp (-r) ^ i) := by
  have hm : ∀ s, Measurable fun ω => Z (s, ω) := fun s => hZ.comp measurable_prodMk_left
  induction m with
  | zero => simp
  | succ m ih =>
    refine (lint_tri (g := fun ω => Z (s + m, ω)) (hm _) (hm _)).trans ?_
    have h1 := h (s + m) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) 1 zero_le_one le_rfl
    have e : s + ((m + 1 : ℕ) : ℝ) = s + m + 1 := by push_cast; ring
    rw [e, Finset.sum_range_succ, mul_add, add_comm (C * Real.exp (-(r * s)) * _),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))) ih
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring

theorem chain' (hZ : Measurable Z) (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ s ≥ s₀, ∀ τ, 0 ≤ τ → τ ≤ 1 → ∫⁻ ω, ‖Z (s + τ, ω) - Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s))))
    {s u : ℝ} (hs : s₀ ≤ s) (hu : s ≤ u) :
    ∫⁻ ω, ‖Z (u, ω) - Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal (cR C r * Real.exp (-(r * s))) := by
  have hm : ∀ s, Measurable fun ω => Z (s, ω) := fun s => hZ.comp measurable_prodMk_left
  set m := ⌊u - s⌋₊ with hmd
  have h1 := Nat.floor_le (sub_nonneg.2 hu)
  have h2 := Nat.lt_floor_add_one (u - s)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k1 := chain hZ hC h hs m
  have k2 := h (s + m) (by linarith) (u - (s + m)) (by linarith) (by linarith)
  rw [add_sub_cancel] at k2
  refine (lint_tri (hm _) (hm (s + m))).trans ((add_le_add k2 k1).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg := gap_pos hr
  have k3 : ∑ i ∈ Finset.range m, Real.exp (-r) ^ i ≤ (1 - Real.exp (-r))⁻¹ :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq
      (tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith))
  have k4 : Real.exp (-(r * (s + m))) ≤ Real.exp (-(r * s)) := Real.exp_le_exp.2 (by nlinarith)
  have e0 : 0 ≤ C * Real.exp (-(r * s)) := by positivity
  have k5 := mul_le_mul_of_nonneg_left k3 e0
  have k6 := mul_le_mul_of_nonneg_left k4 hC
  unfold cR; linarith

theorem rate_lim [IsProbabilityMeasure P] (hZ : Measurable Z) (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ s ≥ s₀, ∀ τ, 0 ≤ τ → τ ≤ 1 → ∫⁻ ω, ‖Z (s + τ, ω) - Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s)))) :
    ∃ V : Ω → ℝ, Measurable V ∧ ∀ s ≥ s₀, ∫⁻ ω, ‖Z (s, ω) - V ω‖ₑ ∂P ≤ ENNReal.ofReal (cR C r * Real.exp (-(r * s))) := by
  have hm : ∀ s, Measurable fun ω => Z (s, ω) := fun s => hZ.comp measurable_prodMk_left
  have hg := gap_pos hr
  have h1 : ∀ n : ℕ, ∫⁻ ω, ‖Z (s₀ + (n + 1 : ℕ), ω) - Z (s₀ + n, ω)‖ₑ ∂P ≤
      ENNReal.ofReal (C * Real.exp (-(r * s₀)) * Real.exp (-r) ^ n) := fun n => by
    have k := h (s₀ + n) (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) 1 zero_le_one le_rfl
    have e : s₀ + ((n + 1 : ℕ) : ℝ) = s₀ + n + 1 := by push_cast; ring
    rw [e]
    refine k.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  have hsum : ∑' n : ℕ, ∫⁻ ω, ‖Z (s₀ + (n + 1 : ℕ), ω) - Z (s₀ + n, ω)‖ₑ ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hme : ∀ n : ℕ, Measurable fun ω => ‖Z (s₀ + (n + 1 : ℕ), ω) - Z (s₀ + n, ω)‖ₑ := fun n => ((hm _).sub (hm _)).enorm
  rw [← lintegral_tsum fun n => (hme n).aemeasurable] at hsum
  have hc : ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n : ℕ => Z (s₀ + n, ω)) atTop (𝓝 l) := by
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum hme) hsum] with ω hω
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun n => ?_) hω.ne)
    rw [edist_comm, edist_eq_enorm_sub]
  obtain ⟨V, hV, hl⟩ := measurable_limit_of_tendsto_metrizable_ae (fun n : ℕ => (hm (s₀ + n)).aemeasurable) hc
  refine ⟨V, hV, fun s hs => ?_⟩
  have hF : ∫⁻ ω, ‖Z (s, ω) - V ω‖ₑ ∂P ≤ ∫⁻ ω, liminf (fun n : ℕ => ‖Z (s₀ + n, ω) - Z (s, ω)‖ₑ) atTop ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hl] with ω hω
    have k : Tendsto (fun n : ℕ => ‖Z (s₀ + n, ω) - Z (s, ω)‖ₑ) atTop (𝓝 ‖V ω - Z (s, ω)‖ₑ) := (hω.sub_const _).enorm
    rw [k.liminf_eq, ← enorm_neg, neg_sub]
  refine hF.trans ((lintegral_liminf_le fun n => ((hm _).sub (hm _)).enorm).trans ?_)
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (s - s₀)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hb
  have h3 : s ≤ s₀ + (max M N : ℕ) := by
    have : (N : ℝ) ≤ (max M N : ℕ) := Nat.cast_le.2 (le_max_right _ _)
    linarith
  exact (hM _ (le_max_left _ _)).trans (chain' hZ hC hr h hs h3)

/-- Interval integrability of a trajectory with bounded means. -/
theorem ae_ii (hZ : Measurable Z) {N : ℝ} (hN : ∀ s ≥ s₀, ∫⁻ ω, ‖Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal N) [SFinite P] :
    ∀ᵐ ω ∂P, ∀ n : ℕ, s₀ ≤ n → IntervalIntegrable (fun s => Z (s, ω)) volume n (2 * n) := by
  rw [ae_all_iff]; intro n
  by_cases hn : s₀ ≤ n
  swap
  · exact ae_of_all _ fun ω h => absurd h hn
  have h1 : ∫⁻ ω, (∫⁻ s in Ioc (n : ℝ) (2 * n), ‖Z (s, ω)‖ₑ) ∂P < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun ω s => ‖Z (s, ω)‖ₑ) (hZ.enorm.comp measurable_swap).aemeasurable]
    refine (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal N) fun s hs => hN s (hn.trans hs.1.le)).trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hZ.enorm.lintegral_prod_left' h1.ne] with ω hω _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
  exact ⟨(hZ.comp measurable_prodMk_right).aestronglyMeasurable, hω⟩

/-- **The averages over the scale converge almost surely.** -/
theorem avg_lim [IsProbabilityMeasure P] (hZ : Measurable Z) (hC : 0 ≤ C) (hr : 0 < r) {N : ℝ} {V : Ω → ℝ} (hV : Measurable V)
    (hN : ∀ s ≥ s₀, ∫⁻ ω, ‖Z (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal N)
    (h : ∀ s ≥ s₀, ∫⁻ ω, ‖Z (s, ω) - V ω‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s)))) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), Z (s, ω)) atTop
      (𝓝 (V ω)) := by
  classical
  have hF : Measurable fun p : ℝ × Ω => if s₀ ≤ p.1 then Z p - V p.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst) (hZ.sub (hV.comp measurable_snd)) measurable_const
  have h1 := MoT.S10.ae_avg (P := P) hF hr (C := C) fun s _ => by
    by_cases hs : s₀ ≤ s
    · simp only [hs, ite_true]; exact h s hs
    · simp only [hs, ite_false, enorm_zero, lintegral_zero]; exact zero_le
  filter_upwards [h1, ae_ii hZ hN] with ω h2 h3
  have h4 := h2.add_const (V ω)
  rw [zero_add] at h4
  refine h4.congr' ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge s₀
  filter_upwards [eventually_ge_atTop N₀] with j hj
  have hj1 : s₀ ≤ ((2 ^ j : ℕ) : ℝ) := hN₀.trans (Nat.cast_le.2 (hj.trans (Nat.lt_two_pow_self).le))
  have hp : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith
  have e : ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), (if s₀ ≤ s then Z (s, ω) - V ω else 0) =
      (∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), Z (s, ω)) - ((2 ^ j : ℕ) : ℝ) * V ω := by
    have e1 : ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), (if s₀ ≤ s then Z (s, ω) - V ω else 0) =
        ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), (Z (s, ω) - V ω) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hle] at hs
        exact ite_eq_left (hj1.trans hs.1)
    rw [e1, intervalIntegral.integral_sub (h3 _ hj1) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    ring
  show _ * (∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), (if s₀ ≤ s then Z (s, ω) - V ω else 0)) + _ = _
  rw [e, mul_sub, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul, sub_add_cancel]

end MoT.S03A1B
