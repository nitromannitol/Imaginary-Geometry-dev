import MathFin.Probability.Martingales.LevyQuadraticSums

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Deterministic Riemann sums on the uniform grid

`grid s t n k = MathFin.unifPartIcc s t n k`, the `k`-th point of the uniform partition of
`[s, t]` into `n` cells.
* `coe_grid`: `grid s t n k = s + k (t - s)/n`;
* `eventually_dist_grid_le`: increments of a continuous path over the cells are eventually
  uniformly small;
* `tendsto_riemann_density`: `∑ₖ c(tₖ) ∫_{tₖ}^{tₖ₊₁} β → ∫_s^t c β` for `c` continuous and `β`
  bounded measurable. -/

/-- The uniform grid of `[s, t]`. -/
abbrev grid (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 := MathFin.unifPartIcc s t n k

variable {s t : ℝ≥0}

theorem coe_grid (hst : s ≤ t) (n k : ℕ) :
    (grid s t n k : ℝ) = s + k * (((t : ℝ) - s) / n) := by
  induction k with
  | zero => simp [grid, MathFin.unifPartIcc_zero]
  | succ k ih =>
    have h := MathFin.unifPartIcc_succ_sub hst n k
    rw [show (grid s t n (k + 1) : ℝ) = grid s t n k + ((t : ℝ) - s) / n by
      simp only [grid]; linarith, ih]
    push_cast; ring

theorem grid_sub (hst : s ≤ t) (n k : ℕ) :
    (grid s t n (k + 1) : ℝ) - grid s t n k = ((t : ℝ) - s) / n :=
  MathFin.unifPartIcc_succ_sub hst n k

theorem grid_mem (hst : s ≤ t) {n k : ℕ} (hk : k ≤ n) : grid s t n k ∈ Icc s t := by
  refine ⟨le_self_add, ?_⟩
  unfold grid MathFin.unifPartIcc
  exact (add_le_add le_rfl (MathFin.unifPart_le_T (T := t - s) hk)).trans_eq
    (add_tsub_cancel_of_le hst)

theorem grid_mono (n : ℕ) : Monotone (grid s t n) := MathFin.unifPartIcc_mono s t n

theorem grid_zero (n : ℕ) : grid s t n 0 = s := MathFin.unifPartIcc_zero s t n

theorem grid_self (hst : s ≤ t) {n : ℕ} (hn : n ≠ 0) : grid s t n n = t :=
  MathFin.unifPartIcc_self hst hn

theorem tendsto_mesh : Tendsto (fun n : ℕ => ((t : ℝ) - s) / n) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat _

/-- **Increments of a continuous path over the cells are eventually uniformly small.** -/
theorem eventually_dist_grid_le {E : Type*} [PseudoMetricSpace E] {g : ℝ≥0 → E}
    (hg : Continuous g) (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n, dist (g (grid s t n (k + 1))) (g (grid s t n k)) ≤ ε := by
  have huc := (isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  filter_upwards [(tendsto_order.1 tendsto_mesh).2 δ hδ] with n hn k hk
  refine (hδc _ (grid_mem hst hk) _ (grid_mem hst hk.le) ?_).le
  rw [NNReal.dist_eq, grid_sub hst, abs_of_nonneg (div_nonneg (sub_nonneg.2
    (NNReal.coe_le_coe.2 hst)) n.cast_nonneg)]
  exact hn

/-- **Riemann sums against an absolutely continuous integrator with bounded density.** -/
theorem tendsto_riemann_density {c β : ℝ → ℝ} (hst : s ≤ t)
    (hc : ContinuousOn c (Icc (s : ℝ) t)) (hβ : Measurable β) {K : ℝ} (hK : ∀ u, |β u| ≤ K) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      c (grid s t n k) * (∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), β u)) atTop
      (𝓝 (∫ u in (s : ℝ)..t, c u * β u)) := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hβi : ∀ a b : ℝ, IntervalIntegrable β volume a b := fun a b =>
    (intervalIntegrable_const (c := K)).mono_fun' hβ.aestronglyMeasurable
      (.of_forall fun u => by show ‖β u‖ ≤ K; rw [Real.norm_eq_abs]; exact hK u)
  have hcβi : ∀ a b : ℝ, Icc a b ⊆ Icc (s : ℝ) t → a ≤ b →
      IntervalIntegrable (fun u => c u * β u) volume a b := by
    intro a b hab hle
    have hcb : ∃ L, ∀ u ∈ Icc a b, |c u| ≤ L := by
      obtain ⟨L, hL⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        (hc.mono hab)
      exact ⟨L, fun u hu => by simpa [Real.norm_eq_abs] using hL u hu⟩
    obtain ⟨L, hL⟩ := hcb
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    refine Integrable.mono' (integrable_const (L * K)) ?_ ?_
    · exact ((hc.mono hab).aestronglyMeasurable measurableSet_Icc).mul
        hβ.aestronglyMeasurable.restrict
    · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hL u hu) (hK u) (abs_nonneg _) ((abs_nonneg _).trans (hL u hu))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set T := (t : ℝ) - s
  have huc := (isCompact_Icc (a := (s : ℝ)) (b := t)).uniformContinuousOn_of_continuous hc
  set η := ε / (2 * (K * T + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_mesh (s := s) (t := t))) δ hδ
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := le_of_max_le_right hn; omega
  have hmesh : T / n < δ := by
    have := hN n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.2 hst')
      n.cast_nonneg)] at this
  have hcell (k : ℕ) (hk : k < n) : Icc (grid s t n k : ℝ) (grid s t n (k + 1)) ⊆ Icc (s : ℝ) t :=
    Icc_subset_Icc (grid_mem hst hk.le).1 (grid_mem hst hk).2
  have hle (k : ℕ) : (grid s t n k : ℝ) ≤ grid s t n (k + 1) :=
    NNReal.coe_le_coe.2 (grid_mono n k.le_succ)
  -- split the integral over the cells
  have hsplit : ∫ u in (s : ℝ)..t, c u * β u =
      ∑ k ∈ Finset.range n, ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), c u * β u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (grid s t n k : ℝ))
      (fun k hk => hcβi _ _ (hcell k hk) (hle k)), grid_zero, grid_self hst hn0]
  have hdiff : (∑ k ∈ Finset.range n,
      c (grid s t n k) * (∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), β u)) -
      (∫ u in (s : ℝ)..t, c u * β u) = ∑ k ∈ Finset.range n,
        ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), (c (grid s t n k) - c u) * β u := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hβi _ _).const_mul _) (hcβi _ _ (hcell k hk') (hle k))]
    congr 1; funext u; ring
  have hbound (k : ℕ) (hk : k < n) :
      ‖∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), (c (grid s t n k) - c u) * β u‖ ≤
        η * K * (T / n) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (grid s t n k : ℝ))
      (b := grid s t n (k + 1)) (C := η * K) (f := fun u => (c (grid s t n k) - c u) * β u)
      (fun u hu => by
        have hu' : u ∈ Icc (grid s t n k : ℝ) (grid s t n (k + 1)) := by
          rw [uIoc_of_le (hle k)] at hu; exact Ioc_subset_Icc_self hu
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul ?_ (hK u) (abs_nonneg _) hη.le
        have hgk : (grid s t n k : ℝ) ∈ Icc (s : ℝ) t :=
          ⟨NNReal.coe_le_coe.2 (grid_mem hst hk.le).1, NNReal.coe_le_coe.2 (grid_mem hst hk.le).2⟩
        have hd : dist (grid s t n k : ℝ) u < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu'.1])]
          have := grid_sub hst n k
          linarith [hu'.2]
        have := hδc _ hgk _ (hcell k hk hu') hd
        rw [Real.dist_eq] at this; exact this.le)
    rwa [abs_of_nonneg (sub_nonneg.2 (hle k)), grid_sub hst] at h
  rw [Real.dist_eq, hdiff]
  calc |∑ k ∈ Finset.range n, ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)),
          (c (grid s t n k) - c u) * β u|
      ≤ ∑ k ∈ Finset.range n, η * K * (T / n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have := hbound k (Finset.mem_range.1 hk); rwa [Real.norm_eq_abs] at this
    _ = η * (K * T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
    _ < ε := by
        have h1 : η * (K * T) < η * (2 * (K * T + 1)) := by
          apply mul_lt_mul_of_pos_left _ hη
          have : 0 ≤ K * T := mul_nonneg hK0 (sub_nonneg.2 hst')
          linarith
        have h2 : η * (2 * (K * T + 1)) = ε := by
          have : 0 ≤ K * T := mul_nonneg hK0 (sub_nonneg.2 hst')
          have hne : (2 * (K * T + 1)) ≠ 0 := by positivity
          simp only [η]; field_simp
        linarith

end IGBlueprint.Lib.Semimart
