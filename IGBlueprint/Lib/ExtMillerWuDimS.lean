import IGBlueprint.Lib.ExtMillerWuUnif

/-!
# Miller–Wu, boundary dimension: dimension of a set read by the swallowing events
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B T V : ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- The good event gives the finite set of hits asked by the deterministic lemma. -/
theorem Gd_spec {α γ c L : ℝ} (hL : 0 < L) {H : ℕ → Set Ω} {N : ℕ} (hN : 1 ≤ N) {ω : Ω}
    (h : ω ∈ Gd α γ c L H N) :
    ∃ (X : ℝ) (S : Finset ℕ), 0 < X ∧ S ⊆ Finset.Icc 1 N ∧ (∀ i ∈ S, ω ∈ H i) ∧ c * X ≤ S.card ∧
      ∑ i ∈ S, ∑ k ∈ Finset.range (N + 1), (if i + k ∈ S then wt γ N k else 0) ≤ L * X ^ 2 := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set X := (N : ℝ) ^ (1 - α) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hN0 _
  set S := (Finset.Icc 1 N).filter fun i => ω ∈ H i with hS
  have hwt0 : ∀ k, 0 ≤ wt γ N k := fun k => Real.rpow_nonneg (by positivity) _
  refine ⟨X, S, hX0, Finset.filter_subset _ _, fun i hi => (Finset.mem_filter.1 hi).2, ?_, ?_⟩
  · have := h.1
    rw [cnt_eq, ← ENNReal.ofReal_natCast] at this
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 this
  · have h2 := h.2
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    refine le_trans ?_ h2
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => by
      split_ifs; exacts [hwt0 k, le_rfl], enr, hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with h3
    · rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs; exacts [hwt0 k, le_rfl]]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with h4
      · rw [indicator_of_mem (Set.mem_inter h3 (Finset.mem_filter.1 h4).2), Pi.one_apply, mul_one]
      · rw [ENNReal.ofReal_zero]; exact zero_le
    · exact zero_le

/-- **Lower bound for the dimension.** -/
theorem Sys.ae_dim_ge (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hn2 : ρ + 4 - κ / 2 < 2)
    (hfin : ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ t : ℝ≥0, ¬ Alive (dr T V ω) x t)
    (hgerm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (dr T V ω) x t)
    (h01 : ∀ E : Set Ω, (∀ t : ℝ≥0, 0 < t → MeasurableSet[𝓕 t] E) → P E = 0 ∨ P E = 1) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ, (∀ a b : ℝ, 0 < a → IsCompact (A ∩ Icc a b)) →
      (∀ x y : ℝ, 0 < x → x < y → ω ∈ Hv T V x y → (A ∩ Icc x y).Nonempty) →
      ENNReal.ofReal (1 - al κ ρ) ≤ dimH (A ∩ Ioi 0) := by
  rcases le_or_gt (1 - al κ ρ) 0 with hneg | hpos
  · refine ae_of_all _ fun ω A _ _ => ?_
    rw [ENNReal.ofReal_of_nonpos hneg]; exact zero_le
  have hev : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ A : Set ℝ, (∀ a b : ℝ, 0 < a → IsCompact (A ∩ Icc a b)) →
      (∀ x y : ℝ, 0 < x → x < y → ω ∈ Hv T V x y → (A ∩ Icc x y).Nonempty) →
      ENNReal.ofReal ((1 - al κ ρ) * (1 - 1 / ((k : ℝ) + 2))) ≤ dimH (A ∩ Ioi 0) := by
    rw [ae_all_iff]
    intro k
    have hk1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have hk2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    set γ := (1 - al κ ρ) * (1 - 1 / ((k : ℝ) + 2)) with hγ
    have hγ0 : 0 < γ := mul_pos hpos hk1
    have hγ1 : γ < 1 - al κ ρ := mul_lt_of_lt_one_right hpos (by linarith)
    obtain ⟨c, L, hc, hL, hae⟩ := h.ae_good hn hn2 hfin hgerm h01 hγ0 hγ1
    filter_upwards [hae] with ω hω A hAc hAh
    obtain ⟨R, hR, hgood⟩ := hω
    refine (dimH_ge_of_grid (hAc R (2 * R) hR) hR hγ0 hc hL fun N₀ => ?_).trans
      (dimH_mono fun a ha => ⟨ha.1, hR.trans_le ha.2.1⟩)
    obtain ⟨N, hNN, hN1, hG⟩ := hgood N₀
    obtain ⟨X, S, hX, hSN, hhit, hcard, hen⟩ := Gd_spec hL hN1 hG
    refine ⟨N, hNN, hN1, X, S, hX, hSN, fun i hi => ?_, hcard, hen⟩
    have hi1 := (Finset.mem_Icc.1 (hSN hi))
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1.1
    have h2 : (i : ℝ) ≤ N := by exact_mod_cast hi1.2
    set s := R / (8 * N) with hs
    have hs0 : 0 < s := by positivity
    have hsN : N * s = R / 8 := by rw [hs]; field_simp
    have h3 := mul_le_mul_of_nonneg_right h2 hs0.le
    have h4 := mul_nonneg (sub_nonneg.2 h1) hs0.le
    obtain ⟨a, haA, ha⟩ := hAh _ _ (gr_pred hR N hi1.1) (by unfold gr; rw [← hs]; linarith)
      (hhit i hi)
    exact ⟨a, ⟨haA, by have := ha.1; unfold gr at this; rw [← hs] at this; linarith,
      by have := ha.2; unfold gr at this; rw [← hs] at this; linarith⟩, ha⟩
  filter_upwards [hev] with ω hω A hAc hAh
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - al κ ρ) * (1 - 1 / ((k : ℝ) + 2)))) atTop
      (𝓝 (ENNReal.ofReal (1 - al κ ρ))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp]; push_cast; ring
    have := (h1.const_sub 1).const_mul (1 - al κ ρ)
    simpa using this
  exact le_of_tendsto' ht fun k => hω k A hAc hAh

/-- The upper bound in one dyadic interval, away from the rationals. -/
theorem Sys.ae_haus_zero (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : 1 - al κ ρ < γ) {R : ℚ} (hR : 0 < R) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ, (∀ a ∈ A, ∀ x y : ℝ, 0 < x → x < a → a < y → ω ∈ Hv T V x y) →
      μH[γ] ((A ∩ Icc (R : ℝ) (2 * R)) \ range ((↑) : ℚ → ℝ)) = 0 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hα := al_pos h.hκ h.hρ hn
  set g : ℕ → ℕ → ℝ := fun n i => R + i * (R / ((n : ℝ) + 1)) with hg
  have hs0 : ∀ n : ℕ, 0 < (R : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
  have hg0 : ∀ n i, 0 < g n i := fun n i => by have := hs0 n; simp only [hg]; positivity
  have hgs : ∀ n i, g n (i + 1) = g n i + R / ((n : ℝ) + 1) := fun n i => by
    simp only [hg]; push_cast; ring
  have hglt : ∀ n i, g n i < g n (i + 1) := fun n i => by rw [hgs]; linarith [hs0 n]
  have hHm := fun n i => h.meas_Hv (hg0 n i) (hg0 n (i + 1))
  set f : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑ i : Fin (n + 1),
    (Hv T V (g n i) (g n (i + 1))).indicator (fun _ => ENNReal.ofReal ((R / ((n : ℝ) + 1)) ^ γ)) ω
    with hf
  have hfm : ∀ n, Measurable (f n) := fun n =>
    Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hHm n i)
  have hfi : ∀ n, ∫⁻ ω, f n ω ∂P ≤
      ENNReal.ofReal ((R : ℝ) ^ γ * ((n : ℝ) + 1) ^ (1 - al κ ρ - γ)) := fun n => by
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ∫⁻ ω, f n ω ∂P = ∑ i : Fin (n + 1), ∫⁻ ω, (Hv T V (g n i) (g n (i + 1))).indicator
        (fun _ => ENNReal.ofReal ((R / ((n : ℝ) + 1)) ^ γ)) ω ∂P from
      lintegral_finsetSum _ fun i _ => measurable_const.indicator (hHm n i)]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), ∫⁻ ω, (Hv T V (g n i) (g n (i + 1))).indicator
        (fun _ => ENNReal.ofReal ((R / ((n : ℝ) + 1)) ^ γ)) ω ∂P ≤
        ENNReal.ofReal ((R / ((n : ℝ) + 1)) ^ γ * ((n : ℝ) + 1) ^ (-al κ ρ)) := fun i _ => by
      rw [lintegral_indicator_const (hHm n i), ENNReal.ofReal_mul (by have := hs0 n; positivity)]
      refine mul_le_mul_right ((h.prob_le hn (hg0 n i) (hglt n i)).trans
        (ENNReal.ofReal_le_ofReal ?_)) _
      have e : g n (i + 1) - g n i = R / ((n : ℝ) + 1) := by rw [hgs]; ring
      rw [e]
      have h2 : (g n (i + 1)) ^ (-al κ ρ) ≤ (R : ℝ) ^ (-al κ ρ) := by
        refine Real.rpow_le_rpow_of_nonpos hR0 ?_ (neg_nonpos.2 hα.le)
        have := hs0 n
        simp only [hg]
        have : 0 ≤ ((i + 1 : ℕ) : ℝ) * (R / ((n : ℝ) + 1)) := by positivity
        linarith
      refine (mul_le_mul_of_nonneg_left h2 (by have := hs0 n; positivity)).trans (le_of_eq ?_)
      rw [Real.div_rpow hR0.le hn0.le, Real.rpow_neg hR0.le, Real.rpow_neg hn0.le]
      have := (Real.rpow_pos_of_pos hR0 (al κ ρ)).ne'
      field_simp
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Real.div_rpow hR0.le hn0.le, show 1 - al κ ρ - γ = 1 + -al κ ρ + -γ by ring,
      Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le γ]
    push_cast
    ring
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((R : ℝ) ^ γ * ((n : ℝ) + 1) ^ (1 - al κ ρ - γ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - al κ ρ - γ)) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop (show 0 < γ - (1 - al κ ρ) by linarith)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      refine h2.congr fun n => ?_
      simp only [Function.comp]; congr 1; ring
    have := (ENNReal.continuous_ofReal.tendsto _).comp (h1.const_mul ((R : ℝ) ^ γ))
    simpa [Function.comp_def] using this
  have h0 : ∀ᵐ ω ∂P, liminf (fun n => f n ω) atTop = 0 := by
    have : ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P = 0 := by
      refine le_antisymm ((lintegral_liminf_le hfm).trans ?_) zero_le
      refine (liminf_le_liminf (Eventually.of_forall hfi)).trans (le_of_eq hlim.liminf_eq)
    exact (lintegral_eq_zero_iff (Measurable.liminf hfm)).1 this
  filter_upwards [h0] with ω hω A hA
  classical
  set t : (n : ℕ) → Fin (n + 1) → Set ℝ := fun n i =>
    if ω ∈ Hv T V (g n i) (g n (i + 1)) then Icc (g n i) (g n (i + 1)) else ∅ with ht
  have hdiam : ∀ n i, Metric.ediam (t n i) ≤ ENNReal.ofReal (R / ((n : ℝ) + 1)) := fun n i => by
    simp only [ht]
    split_ifs
    · rw [Real.ediam_Icc, hgs]; simp
    · simp
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal ((R : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R : ℝ)
    have := (ENNReal.continuous_ofReal.tendsto _).comp h1
    simp only [mul_zero, ENNReal.ofReal_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, mul_one_div]
  refine le_antisymm ?_ zero_le
  refine (Measure.hausdorffMeasure_le_liminf_sum γ _ _ hr t (Eventually.of_forall hdiam)
    (Eventually.of_forall fun n a ha => ?_)).trans ?_
  · obtain ⟨⟨haA, ha1, ha2⟩, haQ⟩ := ha
    have hs := hs0 n
    have hne : ∀ i : ℕ, a ≠ g n i := fun i he => haQ ⟨R + i * (R / ((n : ℚ) + 1)), by
      rw [he]; simp only [hg]; push_cast; ring⟩
    set i := ⌊(a - R) / (R / ((n : ℝ) + 1))⌋₊ with hi
    have hq0 : 0 ≤ (a - R) / (R / ((n : ℝ) + 1)) := div_nonneg (by linarith) hs.le
    have k1 := Nat.floor_le hq0
    have k2 := Nat.lt_floor_add_one ((a - R) / (R / ((n : ℝ) + 1)))
    rw [← hi] at k1 k2
    rw [le_div_iff₀ hs] at k1
    rw [div_lt_iff₀ hs] at k2
    have l1 : g n i ≤ a := by simp only [hg]; linarith
    have l1' := lt_of_le_of_ne l1 (hne i).symm
    have l2 : a < g n (i + 1) := by simp only [hg]; push_cast; linarith
    have hin : i < n + 1 := by
      have : (i : ℝ) * (R / ((n : ℝ) + 1)) < ((n : ℝ) + 1) * (R / ((n : ℝ) + 1)) := by
        have e : ((n : ℝ) + 1) * (R / ((n : ℝ) + 1)) = R := by field_simp
        rw [e]
        have := lt_of_le_of_ne ha2 (fun he => haQ ⟨2 * R, by rw [he]; push_cast; ring⟩)
        simp only [hg] at l1'; linarith
      exact_mod_cast lt_of_mul_lt_mul_right this hs.le
    refine mem_iUnion.2 ⟨⟨i, hin⟩, ?_⟩
    simp only [ht]
    rw [ite_eq_left (hA a haA _ _ (hg0 n i) l1' l2)]
    exact ⟨l1, l2.le⟩
  · rw [← hω]
    refine liminf_le_liminf (Eventually.of_forall fun n => Finset.sum_le_sum fun i _ => ?_)
    by_cases hh : ω ∈ Hv T V (g n i) (g n (i + 1))
    · rw [indicator_of_mem hh, ← ENNReal.ofReal_rpow_of_nonneg (hs0 n).le hγ0.le]
      exact ENNReal.rpow_le_rpow (hdiam n i) hγ0.le
    · simp only [ht]
      rw [ite_eq_right hh, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hγ0]; exact zero_le

/-- **Upper bound for the dimension.** -/
theorem Sys.ae_dim_le (h : Sys κ ρ P 𝓕 B T V) (hn : 0 < ρ + 4 - κ / 2) (hα1 : al κ ρ ≤ 1) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ, (∀ a ∈ A, ∀ x y : ℝ, 0 < x → x < a → a < y → ω ∈ Hv T V x y) →
      dimH (A ∩ Ioi 0) ≤ ENNReal.ofReal (1 - al κ ρ) := by
  have hev : ∀ᵐ ω ∂P, ∀ (k : ℕ) (R : ℚ), 0 < R → ∀ A : Set ℝ,
      (∀ a ∈ A, ∀ x y : ℝ, 0 < x → x < a → a < y → ω ∈ Hv T V x y) →
      μH[1 - al κ ρ + 1 / ((k : ℝ) + 1)] ((A ∩ Icc (R : ℝ) (2 * R)) \ range ((↑) : ℚ → ℝ)) = 0 := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro R
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    by_cases hR : 0 < R
    · filter_upwards [h.ae_haus_zero hn (γ := 1 - al κ ρ + 1 / ((k : ℝ) + 1)) (by linarith)
        (by linarith) hR] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hR
  filter_upwards [hev] with ω hω A hA
  have hcov : A ∩ Ioi 0 ⊆ range ((↑) : ℚ → ℝ) ∪
      ⋃ R : {R : ℚ // 0 < R}, (A ∩ Icc ((R : ℚ) : ℝ) (2 * (R : ℚ))) \ range ((↑) : ℚ → ℝ) := by
    rintro a ⟨haA, ha0⟩
    by_cases haQ : a ∈ range ((↑) : ℚ → ℝ)
    · exact Or.inl haQ
    · obtain ⟨R, h1, h2⟩ := exists_rat_btwn (show a / 2 < a from half_lt_self ha0)
      have hR : 0 < R := by
        have : (0 : ℝ) < R := (half_pos ha0).trans h1
        exact_mod_cast this
      exact Or.inr (mem_iUnion.2 ⟨⟨R, hR⟩, ⟨haA, h2.le, by show a ≤ 2 * (R : ℝ); linarith⟩, haQ⟩)
  refine (dimH_mono hcov).trans ?_
  rw [dimH_union, dimH_countable (countable_range _), dimH_iUnion]
  refine max_le zero_le (iSup_le fun R => ?_)
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (1 - al κ ρ + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (1 - al κ ρ))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 - al κ ρ)
    simpa using this
  refine ge_of_tendsto' ht fun k => ?_
  have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have h0 : 0 ≤ 1 - al κ ρ + 1 / ((k : ℝ) + 1) := by linarith
  refine dimH_le_of_hausdorffMeasure_ne_top (d := (1 - al κ ρ + 1 / ((k : ℝ) + 1)).toNNReal) ?_
  rw [Real.coe_toNNReal _ h0, hω k R R.2 A hA]
  exact ENNReal.zero_ne_top

end IGBlueprint.Lib.ExtMillerWu
