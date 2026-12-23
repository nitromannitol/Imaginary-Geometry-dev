import IGBlueprint.Lib.N4_1DiffAct2

/-! # Node 4.1, fact 5: the integral up to an earlier stop as the integral of the cut integrand

`cutG g T` is the integrand `g` cut at the time `T`. At a protected stop `T ≤ σ` of the test `ψ`, the
limit of the predictable sums of the cut integrand against the noise stopped at `σ` is the limit of the
sums of the whole integrand against the noise stopped at `T` (`ilimF_eq_cut`). The two sums differ in at
most two blocks around `T`, where the integrand is bounded and the noise is continuous
(`tendsto_cut_sums`). So integrals up to different stops become integrals of different integrands
against one martingale, which are linear in the integrand (`SI.add`, `SI.sum`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

/-! ### Two blocks around the cut -/

theorem abs_avgB_le_of_bdd {n i : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ u, N2_2Avg.grid n (i - 1) < u → u ≤ N2_2Avg.grid n i → |f u| ≤ C) (hC : 0 ≤ C) :
    |N2_2Avg.avgB n f i| ≤ C := by
  have hm := N2_2Avg.mesh_pos n
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := N2_2Avg.grid_mono n (Nat.sub_le i 1)
  have hlen : N2_2Avg.grid n i - N2_2Avg.grid n (i - 1) ≤ N2_2Avg.mesh n := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [N2_2Avg.grid, hm.le]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel, N2_2Avg.grid_succ]; linarith
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := N2_2Avg.grid n (i - 1))
    (b := N2_2Avg.grid n i) (f := f) (C := C) (fun u hu => by
      rw [uIoc_of_le hle] at hu
      exact h u hu.1 hu.2)
  rw [abs_of_nonneg (sub_nonneg.2 hle), Real.norm_eq_abs] at h1
  rw [N2_2Avg.avgB, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  exact h1.trans (mul_le_mul_of_nonneg_left hlen hC)

theorem avgB_congr {n i : ℕ} {f g : ℝ → ℝ}
    (h : ∀ u, N2_2Avg.grid n (i - 1) < u → u ≤ N2_2Avg.grid n i → f u = g u) :
    N2_2Avg.avgB n f i = N2_2Avg.avgB n g i := by
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := N2_2Avg.grid_mono n (Nat.sub_le i 1)
  unfold N2_2Avg.avgB
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [uIoc_of_le hle] at hu
  exact h u hu.1 hu.2

/-- **The sums of the cut integrand up to `S` and of the whole integrand up to `T ≤ S` have the same
limit** along a continuous path, when the integrand is bounded before `T`. -/
theorem tendsto_cut_sums {f : ℝ → ℝ} {b : ℝ≥0 → ℝ} (hb : Continuous b) {T S : ℝ≥0} (hTS : T ≤ S)
    {C : ℝ} (hf : ∀ u : ℝ, 0 ≤ u → u < T → |f u| ≤ C) :
    Tendsto (fun n => ∑ i ∈ Finset.range ((n + 1) ^ 2),
        N2_2Avg.avgB n ((Iio (T : ℝ)).indicator f) i *
          (b (min (gridT n (i + 1)) S) - b (min (gridT n i) S)) -
      ∑ i ∈ Finset.range ((n + 1) ^ 2),
        N2_2Avg.avgB n f i * (b (min (gridT n (i + 1)) T) - b (min (gridT n i) T))) atTop (𝓝 0) := by
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hf' : ∀ u : ℝ, 0 ≤ u → u < T → |f u| ≤ C' := fun u h1 h2 => (hf u h1 h2).trans (le_max_left _ _)
  have hcut : ∀ u : ℝ, 0 ≤ u → |(Iio (T : ℝ)).indicator f u| ≤ C' := fun u h1 => by
    by_cases h2 : u < T
    · rw [indicator_of_mem (show u ∈ Iio (T : ℝ) from h2)]; exact hf' u h1 h2
    · rw [indicator_of_notMem (show u ∉ Iio (T : ℝ) from h2), abs_zero]; exact hC0
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- uniform continuity on a compact set
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 2)).uniformContinuousOn_of_continuous
    hb.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hbδ⟩ := huc (ε / (4 * C' + 1)) (div_pos hε (by positivity))
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
  refine ⟨n₀, fun n hn => ?_⟩
  have hmesh : N2_2Avg.mesh n < δ := by
    refine lt_of_le_of_lt ?_ hn₀
    rw [N2_2Avg.mesh, one_div]
    exact inv_anti₀ (by positivity) (by have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
                                        linarith)
  have hm := N2_2Avg.mesh_pos n
  have hm1 : N2_2Avg.mesh n ≤ 1 := by
    rw [N2_2Avg.mesh]
    exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                    linarith)
  set d : ℕ → ℝ := fun i => N2_2Avg.avgB n ((Iio (T : ℝ)).indicator f) i *
      (b (min (gridT n (i + 1)) S) - b (min (gridT n i) S)) -
      N2_2Avg.avgB n f i * (b (min (gridT n (i + 1)) T) - b (min (gridT n i) T)) with hd
  -- the increments of the path in the two blocks
  have hinc : ∀ (i : ℕ) (R : ℝ≥0), N2_2Avg.grid n i < T + N2_2Avg.mesh n →
      |b (min (gridT n (i + 1)) R) - b (min (gridT n i) R)| ≤ ε / (4 * C' + 1) := by
    intro i R hi
    have e1 : (gridT n (i + 1) : ℝ) = gridT n i + N2_2Avg.mesh n := by
      rw [coe_gridT, coe_gridT, N2_2Avg.grid_succ]
    have hle2 : (gridT n (i + 1) : ℝ≥0) ≤ T + 2 := by
      rw [← NNReal.coe_le_coe, e1, coe_gridT]; push_cast; linarith
    have hle1 : gridT n i ≤ T + 2 := (gridT_mono n (Nat.le_succ i)).trans hle2
    have := hbδ (min (gridT n (i + 1)) R) ⟨zero_le, (min_le_left _ _).trans hle2⟩
      (min (gridT n i) R) ⟨zero_le, (min_le_left _ _).trans hle1⟩ (by
        rw [NNReal.dist_eq]
        refine lt_of_le_of_lt ?_ hmesh
        simp only [NNReal.coe_min]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [e1, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hm, max_eq_left hm.le])
    rw [Real.dist_eq] at this
    exact this.le
  have hkey : ∀ i, d i ≠ 0 → N2_2Avg.grid n (i - 1) < T ∧ (T : ℝ) < N2_2Avg.grid n (i + 1) := by
    intro i hne
    by_contra hcon
    apply hne
    rw [not_and_or, not_lt, not_lt] at hcon
    rcases hcon with hcon | hcon
    · -- after the cut
      have h1 : N2_2Avg.avgB n ((Iio (T : ℝ)).indicator f) i = 0 := by
        rw [avgB_congr (g := fun _ => 0) fun u hu _ =>
          indicator_of_notMem (show u ∉ Iio (T : ℝ) from not_lt.2 (hcon.trans hu.le)) f]
        simp [N2_2Avg.avgB]
      have h2 : T ≤ gridT n i := by
        rw [← NNReal.coe_le_coe, coe_gridT]
        exact hcon.trans (N2_2Avg.grid_mono n (Nat.sub_le i 1))
      simp only [hd]
      rw [h1, min_eq_right h2, min_eq_right (h2.trans (gridT_mono n (Nat.le_succ i)))]
      ring
    · -- before the cut
      have h1 : N2_2Avg.avgB n ((Iio (T : ℝ)).indicator f) i = N2_2Avg.avgB n f i := by
        refine avgB_congr fun u _ hu => indicator_of_mem (show u ∈ Iio (T : ℝ) from ?_) f
        exact lt_of_le_of_lt hu (lt_of_lt_of_le (N2_2Avg.grid_strictMono n (Nat.lt_succ_self i)) hcon)
      have h2 : gridT n (i + 1) ≤ T := by rw [← NNReal.coe_le_coe, coe_gridT]; exact hcon
      have h3 : gridT n i ≤ T := (gridT_mono n (Nat.le_succ i)).trans h2
      simp only [hd]
      rw [h1, min_eq_left h2, min_eq_left h3, min_eq_left (h2.trans hTS), min_eq_left (h3.trans hTS)]
      ring
  have hbound : ∀ i, |d i| ≤ 2 * C' * (ε / (4 * C' + 1)) := by
    intro i
    by_cases hne : d i = 0
    · rw [hne, abs_zero]; positivity
    obtain ⟨h1, h2⟩ := hkey i hne
    have hi : N2_2Avg.grid n i < T + N2_2Avg.mesh n := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [N2_2Avg.grid_zero]
        have := T.coe_nonneg
        linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [Nat.add_sub_cancel] at h1
        rw [N2_2Avg.grid_succ]; linarith
    have a1 : |N2_2Avg.avgB n ((Iio (T : ℝ)).indicator f) i| ≤ C' :=
      abs_avgB_le_of_bdd (fun u hu _ => hcut u ((N2_2Avg.grid_nonneg n _).trans hu.le)) hC0
    have b1 : |N2_2Avg.avgB n ((Iio (T : ℝ)).indicator f) i *
        (b (min (gridT n (i + 1)) S) - b (min (gridT n i) S))| ≤ C' * (ε / (4 * C' + 1)) := by
      rw [abs_mul]; exact mul_le_mul a1 (hinc i S hi) (abs_nonneg _) hC0
    have b2 : |N2_2Avg.avgB n f i * (b (min (gridT n (i + 1)) T) - b (min (gridT n i) T))| ≤
        C' * (ε / (4 * C' + 1)) := by
      by_cases hT : T ≤ gridT n i
      · rw [min_eq_right hT, min_eq_right (hT.trans (gridT_mono n (Nat.le_succ i))), sub_self,
          mul_zero, abs_zero]
        positivity
      · have hT' : N2_2Avg.grid n i < T := by
          have := not_le.1 hT
          rw [← NNReal.coe_lt_coe, coe_gridT] at this
          exact this
        rw [abs_mul]
        exact mul_le_mul (abs_avgB_le_of_bdd (fun u hu hu' =>
          hf' u ((N2_2Avg.grid_nonneg n _).trans hu.le) (lt_of_le_of_lt hu' hT')) hC0)
          (hinc i T hi) (abs_nonneg _) hC0
    calc |d i| ≤ _ := abs_sub _ _
      _ ≤ C' * (ε / (4 * C' + 1)) + C' * (ε / (4 * C' + 1)) := add_le_add b1 b2
      _ = _ := by ring
  -- at most two blocks count
  set k : ℕ := ⌊(T : ℝ) / N2_2Avg.mesh n⌋₊ with hk
  have hTm : (0 : ℝ) ≤ T / N2_2Avg.mesh n := div_nonneg T.coe_nonneg hm.le
  have hsupp : ∀ i, d i ≠ 0 → i ∈ ({k, k + 1} : Finset ℕ) := by
    intro i hne
    obtain ⟨h1, h2⟩ := hkey i hne
    have h3 : k < i + 1 := by
      rw [hk, Nat.floor_lt hTm, div_lt_iff₀ hm]
      exact h2
    have h4 : i - 1 ≤ k := by
      rw [hk]
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hm]
      exact h1.le
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  have e : ∑ i ∈ Finset.range ((n + 1) ^ 2), d i =
      ∑ i ∈ (Finset.range ((n + 1) ^ 2)).filter (· ∈ ({k, k + 1} : Finset ℕ)), d i := by
    rw [Finset.sum_filter_of_ne fun i _ hne => hsupp i hne]
  have hcard : ((Finset.range ((n + 1) ^ 2)).filter (· ∈ ({k, k + 1} : Finset ℕ))).card ≤ 2 := by
    refine (Finset.card_le_card (t := ({k, k + 1} : Finset ℕ)) fun i hi =>
      (Finset.mem_filter.1 hi).2).trans Finset.card_le_two
  calc |∑ i ∈ Finset.range ((n + 1) ^ 2), d i|
      ≤ ∑ i ∈ (Finset.range ((n + 1) ^ 2)).filter (· ∈ ({k, k + 1} : Finset ℕ)), |d i| := by
        rw [e]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ (Finset.range ((n + 1) ^ 2)).filter (· ∈ ({k, k + 1} : Finset ℕ)),
          2 * C' * (ε / (4 * C' + 1)) := Finset.sum_le_sum fun i _ => hbound i
    _ ≤ 2 * (2 * C' * (ε / (4 * C' + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (4 * C') / (4 * C' + 1) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hε
    _ = ε := one_mul ε

end IGBlueprint.Lib.N4_1Diff
