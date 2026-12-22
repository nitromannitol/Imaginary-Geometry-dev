import IGBlueprint.Lib.ExtMillerWuLow

/-!
# Miller–Wu, boundary dimension: two hits, summed over a shell
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

section det

theorem min_one_le_log {u : ℝ} (hu : 0 ≤ u) : min 1 u ≤ Real.log (1 + u) / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ h2]
  rcases le_total u 1 with h | h
  · rw [min_eq_right h, ← Real.log_rpow two_pos]
    refine Real.log_le_log (Real.rpow_pos_of_pos two_pos _) ?_
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hu h
    norm_num at this
    exact this
  · rw [min_eq_left h, one_mul]
    exact Real.log_le_log two_pos (by linarith)

theorem sum_rpow_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : ∑ i ∈ s, a i ^ p ≤ (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, a i) ^ p := by
  have h1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s h1 (f := fun i => a i ^ p)
    fun i hi => Real.rpow_nonneg (ha i hi) _
  have e : ∑ i ∈ s, (a i ^ p) ^ (1 / p) = ∑ i ∈ s, a i := Finset.sum_congr rfl fun i hi => by
    rw [← Real.rpow_mul (ha i hi), mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [e] at h
  have hS : 0 ≤ ∑ i ∈ s, a i ^ p := Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h hp.le
  rw [← Real.rpow_mul hS, one_div_mul_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg ha),
    ← Real.rpow_mul (Nat.cast_nonneg _)] at h3
  convert h3 using 3
  field_simp

variable {w T V : ℝ → ℝ} {δ z h t s : ℝ}

/-- The derivative ratio at `z + j h` against the increments of the distances from `z`. -/
theorem Reg.ratio_le (hp : Pth w T V) (hδ : 0 < δ) (hz : 0 < z) (hh : 0 < h) (hr : Reg w δ z t)
    (hs : s ∈ Icc 0 t) {j : ℕ} (hj : 1 ≤ j) :
    min 1 (h * qq w T δ (z + j * h) s) ≤ (Real.log (dd w δ z (z + ((j + 1 : ℕ) : ℝ) * h) s) -
      Real.log (dd w δ z (z + j * h) s)) / Real.log 2 := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : z < z + j * h := by have := mul_pos hj0 hh; linarith
  have h2 : z + j * h < z + ((j + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
  have hy : 0 < z + j * h := hz.trans h1
  have hR := hr.up hp.wc hδ h1.le
  have k1 := hR.le_dd hp.wc hδ h2 hs
  have e1 : z + ((j + 1 : ℕ) : ℝ) * h - (z + j * h) = h := by push_cast; ring
  rw [e1, hR.dd_eq hp.wc hδ h2.le hs] at k1
  have k2 := hr.dd_eq hp.wc hδ h1.le hs
  have k3 := hr.dd_eq hp.wc hδ (h1.trans h2).le hs
  have k4 := hR.cc_eq hp hδ hs
  have k5 := (hr.T_lt hp hδ hz hs).le
  have d1 := dd_pos w δ s h1
  have d2 := dd_pos w δ s (h1.trans h2)
  have hq := qq_pos w T δ s hy
  have hc := cc_pos w T δ s hy
  set D := dd w δ z (z + j * h) s
  set D' := dd w δ z (z + ((j + 1 : ℕ) : ℝ) * h) s
  have hu : h * qq w T δ (z + j * h) s ≤ D' / D - 1 := by
    rw [div_sub_one d1.ne', qq, ← mul_div_assoc]
    exact div_le_div₀ (by nlinarith [gp_pos w δ (z + j * h) s]) (by linarith) d1 (by linarith)
  have hu0 := (mul_pos hh hq).le
  refine (min_le_min_left 1 hu).trans ((min_one_le_log (hu0.trans hu)).trans (le_of_eq ?_))
  rw [add_sub_cancel, Real.log_div d2.ne' d1.ne']

/-- The powers of the derivative ratios over a shell. -/
theorem Reg.shell_le (hp : Pth w T V) (hδ : 0 < δ) (hz : 0 < z) (hh : 0 < h) (hr : Reg w δ z t)
    (hs : s ∈ Icc 0 t) {m : ℕ} (hm : 1 ≤ m) {p η : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) :
    ∑ j ∈ Finset.Ico m (2 * m), min 1 (h * qq w T δ (z + j * h) s) ^ p ≤
      (m : ℝ) ^ (1 - p) * ((1 / (η / p) / Real.log 2) ^ p *
        (dd w δ z (z + 2 * (m * h)) s / dd w δ z (z + m * h) s) ^ η) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hz1 : z < z + m * h := by have := mul_pos hm0 hh; linarith
  have hz2 : z + m * h < z + 2 * (m * h) := by have := mul_pos hm0 hh; linarith
  have d1 := dd_pos w δ s hz1
  have d2 := dd_pos w δ s (hz1.trans hz2)
  have hle : dd w δ z (z + m * h) s ≤ dd w δ z (z + 2 * (m * h)) s := by
    rw [hr.dd_eq hp.wc hδ hz1.le hs, hr.dd_eq hp.wc hδ (hz1.trans hz2).le hs]
    have := (hr.up hp.wc hδ hz1.le).fl_lt hp.wc hδ hz2 hs
    linarith
  have hnn : ∀ j ∈ Finset.Ico m (2 * m), 0 ≤ min 1 (h * qq w T δ (z + j * h) s) := fun j _ =>
    le_min zero_le_one (mul_pos hh (qq_pos _ _ _ _ (by positivity))).le
  refine (sum_rpow_le _ hnn hp0 hp1).trans ?_
  rw [Nat.card_Ico, show 2 * m - m = m by omega]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hm0.le _)
  set R := dd w δ z (z + 2 * (m * h)) s / dd w δ z (z + m * h) s with hR
  have hR1 : 1 ≤ R := (one_le_div d1).2 hle
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hsum : ∑ j ∈ Finset.Ico m (2 * m), min 1 (h * qq w T δ (z + j * h) s) ≤
      Real.log R / Real.log 2 := by
    refine (Finset.sum_le_sum fun j hj => hr.ratio_le hp hδ hz hh hs
      (hm.trans (Finset.mem_Ico.1 hj).1)).trans (le_of_eq ?_)
    rw [← Finset.sum_div, Finset.sum_Ico_sub (fun j : ℕ => Real.log (dd w δ z (z + j * h) s))
      (by omega), hR, Real.log_div d2.ne' d1.ne']
    push_cast; ring_nf
  have hlog : Real.log R / Real.log 2 ≤ 1 / (η / p) / Real.log 2 * R ^ (η / p) := by
    have := Real.log_le_rpow_div hR0.le (div_pos hη hp0)
    calc Real.log R / Real.log 2 ≤ R ^ (η / p) / (η / p) / Real.log 2 :=
          div_le_div_of_nonneg_right this h2.le
      _ = _ := by ring
  refine (Real.rpow_le_rpow (Finset.sum_nonneg hnn) (hsum.trans hlog) hp0.le).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
    div_mul_cancel₀ _ hp0.ne']

end det

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ} {x y : ℝ}

/-- One later hit, weighted by the martingale of an earlier point. -/
theorem Sys.hit_weight (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) {δ : ℝ} {N : ℝ≥0} {z : ℝ}
    {τ : Ω → ℝ≥0} (hδ : 0 < δ) (hz : 0 < z) (hzx : z ≤ x) (hxy : x < y) (hτ : Loc 𝓕 B T V δ N z τ) :
    Integrable (fun ω => MM κ ρ (dr T V ω) (rd T ω) δ z (τ ω) *
      min 1 ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ al κ ρ) P ∧
    ∫⁻ ω in Hv T V x y, ENNReal.ofReal (MM κ ρ (dr T V ω) (rd T ω) δ z (τ ω)) ∂P ≤
      ENNReal.ofReal (∫ ω, MM κ ρ (dr T V ω) (rd T ω) δ z (τ ω) *
        min 1 ((y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω)) ^ al κ ρ ∂P) := by
  have hα := al_pos h.hκ h.hρ hn
  have hβ := be_pos h.hκ hn
  have hx := hz.trans_le hzx
  have hy := hx.trans hxy
  have hd := sub_pos.2 hxy
  have hτx := Loc.up h hδ hτ hzx
  have hτy := Loc.up h hδ hτx hxy.le
  obtain ⟨C, hC⟩ := h.UU_bdd hδ hz (lt_add_one z) hτ (mX κ ρ)
  have hC' : ∀ ω, MM κ ρ (dr T V ω) (rd T ω) δ z (τ ω) ≤ C := fun ω => by
    have := hC ω (τ ω) le_rfl
    rwa [(h.pth _).UU_mX hδ hz (lt_add_one z) (NNReal.coe_nonneg _)] at this
  set M : Ω → ℝ := fun ω => MM κ ρ (dr T V ω) (rd T ω) δ z (τ ω) with hM
  set q : Ω → ℝ := fun ω => (y - x) * qq (dr T V ω) (rd T ω) δ y (τ ω) with hq
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => (MM_pos κ ρ _ _ hδ hz _).le
  have hq0 : ∀ ω, 0 < q ω := fun ω => mul_pos hd (qq_pos _ _ _ _ hy)
  have hMm : Measurable[hτ.st.measurableSpace] M := h.MM_meas hδ hz hτ.st
  have hqm : Measurable[hτ.st.measurableSpace] q := (h.qq_stop hδ hy hτ.st).const_mul _
  have hle := hτ.st.measurableSpace_le
  have hMm' : Measurable M := hMm.mono hle le_rfl
  have hqm' : Measurable q := hqm.mono hle le_rfl
  have hu1 : ∀ ω, min 1 (q ω) ^ al κ ρ ≤ 1 := fun ω =>
    Real.rpow_le_one (le_min zero_le_one (hq0 ω).le) (min_le_left _ _) hα.le
  have hu0 : ∀ ω, 0 ≤ min 1 (q ω) ^ al κ ρ := fun ω =>
    Real.rpow_nonneg (le_min zero_le_one (hq0 ω).le) _
  have hPp := h.bm.isProbabilityMeasure'
  have hint : Integrable (fun ω => M ω * min 1 (q ω) ^ al κ ρ) P := by
    refine Integrable.of_bound ((hMm'.mul ((measurable_const.min hqm').pow_const _)).aestronglyMeasurable)
      C (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hM0 ω) (hu0 ω))]
    exact (mul_le_of_le_one_right (hM0 ω) (hu1 ω)).trans (hC' ω)
  refine ⟨hint, ?_⟩
  set A : Set Ω := {ω | q ω ≤ 1} with hA
  have hAm : MeasurableSet[hτ.st.measurableSpace] A := measurableSet_le hqm measurable_const
  have hAm' : MeasurableSet A := hle _ hAm
  have hC0 : ∀ ω : Ω, 0 ≤ C := fun ω => (hM0 ω).trans (hC' ω)
  have p1 := h.hit_le hn hδ hx hxy hτx (Z := A.indicator M) (hMm.indicator hAm) (C := C)
    (fun ω => indicator_nonneg (fun ω _ => hM0 ω) ω)
    (fun ω => indicator_le' (fun ω _ => hC' ω) (fun ω _ => hC0 ω) ω)
  have p2 : ∫⁻ ω in Hv T V x y, ENNReal.ofReal (Aᶜ.indicator M ω) ∂P ≤
      ENNReal.ofReal (∫ ω, Aᶜ.indicator (fun ω => M ω * min 1 (q ω) ^ al κ ρ) ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint.indicator hAm'.compl)
      (ae_of_all _ fun ω => indicator_nonneg (fun ω _ => mul_nonneg (hM0 ω) (hu0 ω)) ω)]
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_)
    by_cases hω : ω ∈ A
    · simp [hω]
    · have h1 : 1 < q ω := not_le.1 hω
      rw [indicator_of_mem (show ω ∈ Aᶜ from hω), indicator_of_mem (show ω ∈ Aᶜ from hω),
        min_eq_left h1.le, Real.one_rpow, mul_one]
  have p3 : (y - x) ^ al κ ρ * ∫ ω, A.indicator M ω * MM κ ρ (dr T V ω) (rd T ω) δ y (τ ω) ∂P ≤
      ∫ ω, A.indicator (fun ω => M ω * min 1 (q ω) ^ al κ ρ) ω ∂P := by
    rw [← integral_const_mul]
    refine integral_mono ((h.MZ_int hδ hy hτy hτ.st (fun _ => le_rfl) (hMm'.indicator hAm') (C := C)
      fun ω => ?_).const_mul _) (hint.indicator hAm') fun ω => ?_
    · rw [abs_of_nonneg (indicator_nonneg (fun ω _ => hM0 ω) ω)]
      exact indicator_le' (fun ω _ => hC' ω) (fun ω _ => hC0 ω) ω
    · by_cases hω : ω ∈ A
      · have h1 : q ω ≤ 1 := hω
        show _ * (A.indicator M ω * _) ≤ _
        rw [indicator_of_mem hω, indicator_of_mem hω, min_eq_right h1, MM_eq κ ρ _ _ hδ hy]
        have hqq := qq_pos (dr T V ω) (rd T ω) δ (τ ω) hy
        have hψ := Real.rpow_le_one (ps_pos (dr T V ω) (rd T ω) hδ hy (τ ω)).le
          ((hτy.reg ω).ps_le (h.pth ω) hδ ⟨NNReal.coe_nonneg _, le_rfl⟩) hβ.le
        have e : q ω ^ al κ ρ = (y - x) ^ al κ ρ * qq (dr T V ω) (rd T ω) δ y (τ ω) ^ al κ ρ :=
          Real.mul_rpow hd.le hqq.le
        rw [e]
        have := mul_le_mul_of_nonneg_left hψ (show 0 ≤ (y - x) ^ al κ ρ * (M ω *
          qq (dr T V ω) (rd T ω) δ y (τ ω) ^ al κ ρ) by have := hM0 ω; positivity)
        linarith
      · simp [hω]
  have e1 : ∀ ω, ENNReal.ofReal (M ω) = ENNReal.ofReal (A.indicator M ω) +
      ENNReal.ofReal (Aᶜ.indicator M ω) := fun ω => by
    by_cases hω : ω ∈ A <;> simp [hω]
  calc ∫⁻ ω in Hv T V x y, ENNReal.ofReal (M ω) ∂P
      = ∫⁻ ω in Hv T V x y, ENNReal.ofReal (A.indicator M ω) ∂P +
        ∫⁻ ω in Hv T V x y, ENNReal.ofReal (Aᶜ.indicator M ω) ∂P := by
        rw [← lintegral_add_left (hMm'.indicator hAm').ennreal_ofReal]
        exact lintegral_congr fun ω => e1 ω
    _ ≤ _ := add_le_add (p1.trans (ENNReal.ofReal_le_ofReal p3)) p2
    _ = ENNReal.ofReal (∫ ω, M ω * min 1 (q ω) ^ al κ ρ ∂P) := by
        rw [← ENNReal.ofReal_add
          (integral_nonneg fun ω => indicator_nonneg (fun ω _ => mul_nonneg (hM0 ω) (hu0 ω)) ω)
          (integral_nonneg fun ω => indicator_nonneg (fun ω _ => mul_nonneg (hM0 ω) (hu0 ω)) ω),
          ← integral_add (hint.indicator hAm') (hint.indicator hAm'.compl)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        exact indicator_self_add_compl_apply A _ ω

end IGBlueprint.Lib.ExtMillerWu
