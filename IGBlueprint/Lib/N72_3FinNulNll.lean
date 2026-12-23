import IGBlueprint.Lib.N72_3FinNulSum

/-!
# Node 72.3, `NullStep`: the values of the gaps which open on the two sides are a null set

`zm_cell`: on a Hölder path, such a value is in the image of the starts of one of the first `n` cells, for all large `n`. `vol_Zn`: the null set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {κ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The image of the starts of one cell. -/
def cA (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (τ : ℝ≥0) (η β : ℝ) (n i k : ℕ) (ω : Ω) : Set ℝ :=
  (fun x => Ys (1 / ((k : ℝ) + 1)) x (wm κ (Bs B (cT τ n i)) ω) (τ - cT τ n i : ℝ≥0)) ''
    Sx (1 / ((k : ℝ) + 1)) η (((τ : ℝ) / (n + 1)) ^ β) (wm κ (Bs B (cT τ n i)) ω) (wp κ (Bs B (cT τ n i)) ω) (τ - cT τ n i : ℝ≥0)

omit mΩ in
theorem vol_cA (hBc : ∀ ω, Continuous (B · ω)) (τ : ℝ≥0) (η β : ℝ) (n i : ℕ) (ω : Ω) :
    volume {y | ∀ᶠ k in atTop, y ∈ cA κ B τ η β n i k ω} ≤ cV κ B τ η β n i ω :=
  (vol_liminf volume _).trans (liminf_le_liminf (Eventually.of_forall fun k =>
    vol_Sx (eps_mem k).1 (eps_mem k).2 (wm_cont (Bs_cont hBc _) ω) (wp_cont (Bs_cont hBc _) ω) _))

/-- The cell of a time. -/
theorem cell_of {τ : ℝ≥0} (hτ : 0 < τ) {s : ℝ} (hs0 : 0 < s) {n : ℕ} (hn : (τ : ℝ) / (n + 1) < τ - s) :
    ∃ i ∈ Finset.range n, s < cT τ n i ∧ cT τ n i < τ ∧ (cT τ n i : ℝ) - s ≤ (τ : ℝ) / (n + 1) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set i := ⌊s * (n + 1) / τ⌋₊
  have h1 : (i : ℝ) ≤ s * (n + 1) / τ := Nat.floor_le (by positivity)
  have h2 : s * (n + 1) / τ < i + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hτ'] at h1
  rw [div_lt_iff₀ hτ'] at h2
  have h3 : (cT τ n i : ℝ) = (i + 1) * τ / (n + 1) := by simp only [cT]; push_cast; ring
  rw [div_lt_iff₀ hn1] at hn
  have h4 : ((i : ℝ) + 1) * τ < (n + 1) * τ := by nlinarith
  have h5 : (i : ℝ) < n := by linarith [lt_of_mul_lt_mul_right h4 hτ'.le]
  refine ⟨i, Finset.mem_range.2 (by exact_mod_cast h5), ?_, ?_, ?_⟩
  · rw [h3, lt_div_iff₀ hn1]; linarith
  · rw [← NNReal.coe_lt_coe, h3, div_lt_iff₀ hn1]; linarith
  · rw [h3, sub_le_iff_le_add, div_add' _ _ _ hn1.ne', div_le_div_iff_of_pos_right hn1]; linarith

/-- **The osc of a Hölder path is small against the size of the cell.** -/
theorem small_osc (C : ℝ) {α β τ : ℝ} (hαβ : β < α) (hβ : β < 1 / 2) (hβ0 : 0 < β) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, C * (τ / (n + 1)) ^ α + 3 * √(τ / (n + 1)) ≤ (τ / (n + 1)) ^ β ∧ (τ / (n + 1)) ^ β ≤ η := by
  have hδ : Tendsto (fun n : ℕ => τ / (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ
    simpa [div_eq_mul_inv] using this
  have hp : ∀ e : ℝ, 0 < e → Tendsto (fun n : ℕ => (τ / (n + 1)) ^ e) atTop (𝓝 0) := fun e he => by
    have h2 := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp hδ
    rwa [Real.zero_rpow he.ne'] at h2
  have h1 : Tendsto (fun n : ℕ => C * (τ / (n + 1)) ^ (α - β) + 3 * (τ / (n + 1)) ^ (1 / 2 - β)) atTop (𝓝 0) := by
    simpa using ((hp _ (sub_pos.2 hαβ)).const_mul C).add ((hp _ (sub_pos.2 hβ)).const_mul 3)
  filter_upwards [h1.eventually_le_const one_pos, (hp β hβ0).eventually_le_const hη] with n h2 h3
  refine ⟨?_, h3⟩
  have hd : (0 : ℝ) < τ / (n + 1) := by positivity
  have h4 : 0 < (τ / (n + 1)) ^ β := Real.rpow_pos_of_pos hd β
  have h5 := mul_le_mul_of_nonneg_right h2 h4.le
  rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hd, ← Real.rpow_add hd, sub_add_cancel, sub_add_cancel, ← Real.sqrt_eq_rpow, one_mul] at h5
  exact h5

omit mΩ in
/-- **The value is in the image of one of the cells.** -/
theorem zm_cell (hBc : ∀ ω, Continuous (B · ω)) {τ : ℝ≥0} (hτ : 0 < τ) {α β η : ℝ} (hα : 0 < α) (hαβ : β < α) (hβ : β < 1 / 2) (hβ0 : 0 < β) (hη : 0 < η)
    {ω : Ω} (hH : ∃ C : ℝ, ∀ t ≤ τ, ∀ s : ℝ≥0, 0 < s → s ≤ 1 / 2 → |B (t + s) ω - B t ω| ≤ C * (s : ℝ) ^ α) {y : ℝ} (hy : y ∈ Zm (wm κ B ω) τ η) :
    ∀ᶠ n in atTop, ∃ i ∈ Finset.range n, ∀ᶠ k in atTop, y ∈ cA κ B τ η β n i k ω := by
  obtain ⟨s, hs, g, h, hg, hh, hgh, rfl, hgη, hhη, hsη⟩ := hy
  obtain ⟨C, hC⟩ := hH
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hδ : Tendsto (fun n : ℕ => (τ : ℝ) / (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ : ℝ)
    simpa [div_eq_mul_inv] using this
  filter_upwards [hδ.eventually_lt_const (sub_pos.2 hs.2), hδ.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    small_osc (√κ * |C|) hαβ hβ hβ0 hτ' hη] with n h1 h2 h3
  obtain ⟨i, hi, hsi, hiτ, hiδ⟩ := cell_of hτ hs.1 h1
  refine ⟨i, hi, ?_⟩
  set a := cT τ n i
  have hd : (0 : ℝ) < (τ : ℝ) / (n + 1) := by positivity
  have ha : (a : ℝ) ∈ Ioo s τ := ⟨hsi, NNReal.coe_lt_coe.2 hiτ⟩
  have hosc : ∀ b ∈ Icc s (a : ℝ), |wm κ B ω a - wm κ B ω b| ≤ √κ * |C| * ((τ : ℝ) / (n + 1)) ^ α := fun b hb => by
    have hb0 : 0 ≤ b := hs.1.le.trans hb.1
    lift b to ℝ≥0 using hb0
    have hba : b ≤ a := NNReal.coe_le_coe.1 hb.2
    have e : wm κ B ω a - wm κ B ω b = -(√κ * (B a ω - B b ω)) := by simp only [wm, Real.toNNReal_coe]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg κ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg κ)
    rcases hba.eq_or_lt with hh | hh
    · rw [hh, sub_self, abs_zero]; positivity
    have h5 := hC b (hba.trans hiτ.le) (a - b) (tsub_pos_of_lt hh) (by
      rw [← NNReal.coe_le_coe, NNReal.coe_sub hba]; push_cast; linarith [hb.1])
    rw [add_tsub_cancel_of_le hba] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)))
    refine Real.rpow_le_rpow (NNReal.coe_nonneg _) ?_ hα.le
    rw [NNReal.coe_sub hba]; linarith [hb.1]
  have hga := (gz_up hg ⟨ha.1, ha.2.le⟩ hd hiδ fun b hb => (le_abs_self _).trans (hosc b hb)).trans h3.1
  have hha := (gz_up hh ⟨ha.1, ha.2.le⟩ hd hiδ fun b hb => by
    have := neg_abs_le (wm κ B ω a - wm κ B ω b)
    linarith [hosc b hb]).trans h3.1
  have hr : ∀ u : ℝ, 0 ≤ u → ((a : ℝ) + u).toNNReal = a + u.toNNReal := fun u hu => by
    rw [Real.toNNReal_add (NNReal.coe_nonneg a) hu, Real.toNNReal_coe]
  obtain ⟨e, he, hE⟩ := stay_of (w1 := wm κ (Bs B a) ω) (w2 := wp κ (Bs B a) ω) (wm_cont hBc ω) hg hh hgh hη hgη hhη hsη ha hga hha h3.2
    (wm_cont (Bs_cont hBc a) ω) (wp_cont (Bs_cont hBc a) ω)
    (fun u hu => by simp only [wm, Bs, hr u hu, Real.toNNReal_coe]; ring) (fun u hu => by simp only [wm, wp, Bs, hr u hu, Real.toNNReal_coe]; ring)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he] with k hk
  have h6 := hE _ ⟨(eps_mem k).1, hk⟩
  rw [← NNReal.coe_sub hiτ.le] at h6
  exact ⟨g a, h6.1, h6.2⟩

theorem nθ_gt (hκ : 4 < κ) : 2 < nθ κ := by unfold nθ; linarith [nα_pos hκ, nγ_pos hκ]

/-- **The values of the gaps which open on the two sides at the same time are a null set.** -/
theorem vol_Zn (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hκ : 4 < κ) (τ : ℝ≥0) :
    ∀ᵐ ω ∂P, volume (Zn (wm κ B ω) τ) = 0 := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rcases eq_or_ne τ 0 with rfl | h0
  · refine Eventually.of_forall fun ω => ?_
    have : Zn (wm κ B ω) (0 : ℝ≥0) = ∅ := by
      ext y; simp only [mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, -⟩
      exact absurd (hs.1.trans hs.2) (by simp)
    rw [this, measure_empty]
  have hτ : 0 < τ := pos_iff_ne_zero.2 h0
  have hθ := nθ_gt hκ
  set β : ℝ := (1 / 2 + 1 / nθ κ) / 2 with hβd
  have hi : 1 / nθ κ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hθ
  have hi0 : 0 < 1 / nθ κ := by positivity
  have hβθ : 1 < β * nθ κ := by
    have : 1 / nθ κ * nθ κ = 1 := by field_simp
    nlinarith
  have hβ : β < 1 / 2 := by linarith
  have hβ0 : 0 < β := by linarith
  have hcont : IsBrownianReal B P := { hB with cont := Eventually.of_forall hBc }
  have hη : ∀ m : ℕ, ∀ᵐ ω ∂P, liminf (fun n => ∑ i ∈ Finset.range n, cV κ B τ (1 / ((m : ℝ) + 1)) β n i ω) atTop = 0 := fun m => by
    have hm : ∀ n, Measurable fun ω => ∑ i ∈ Finset.range n, cV κ B τ (1 / ((m : ℝ) + 1)) β n i ω := fun n =>
      Finset.measurable_sum _ fun i _ => meas_cV (P := P) hBm hBc τ _ β n i
    refine (lintegral_eq_zero_iff (Measurable.liminf hm)).1 (nonpos_iff_eq_zero.1 ((lintegral_liminf_le hm).trans ?_))
    have hle : ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ∑ i ∈ Finset.range n, cV κ B τ (1 / ((m : ℝ) + 1)) β n i ω ∂P ≤
        (n : ℝ≥0∞) * ENNReal.ofReal ((((τ : ℝ) / (n + 1)) ^ β) ^ nθ κ / nuc κ (1 / ((m : ℝ) + 1))) := by
      have hδ : Tendsto (fun n : ℕ => (τ : ℝ) / (n + 1)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (τ : ℝ)
        simpa [div_eq_mul_inv] using this
      filter_upwards [hδ.eventually_le_const one_pos] with n hn
      rw [lintegral_finsetSum _ fun i _ => meas_cV (P := P) hBm hBc τ _ β n i]
      refine (Finset.sum_le_sum fun i _ => int_cV hB hBm hBc hκ hτ (eps_mem m).1 (eps_mem m).2.le hβ0 hn i).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (liminf_le_liminf hle).trans (lim_cV hτ hβθ).liminf_eq.le
  filter_upwards [ae_all_iff.2 hη, bm_holder hcont (a := (β + 1 / 2) / 2) (by linarith)] with ω h1 h2
  refine measure_mono_null (Zn_sub _ _) (measure_iUnion_null fun m => ?_)
  have hsub : Zm (wm κ B ω) τ (1 / ((m : ℝ) + 1)) ⊆
      {y | ∀ᶠ n in atTop, y ∈ ⋃ i ∈ Finset.range n, {y | ∀ᶠ k in atTop, y ∈ cA κ B τ (1 / ((m : ℝ) + 1)) β n i k ω}} := fun y hy => by
    filter_upwards [zm_cell hBc hτ (α := (β + 1 / 2) / 2) (β := β) (by linarith) (by linarith) hβ hβ0 (eps_mem m).1 (h2 τ) hy] with n hn
    simpa only [mem_iUnion, exists_prop, mem_ofPred_eq] using hn
  refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((vol_liminf volume _).trans (le_of_le_of_eq (liminf_le_liminf (Eventually.of_forall fun n => ?_)) (h1 m))))
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => vol_cA hBc τ _ β n i ω)

end IGBlueprint.Lib.N72_3Fin
