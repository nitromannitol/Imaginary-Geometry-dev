import IGBlueprint.Lib.MathlibAll

/-!
# Node 2.2, item 3 (deterministic part): previous-block averages

The predictable sums of node 2.2 use, on the block `(iδ, (i+1)δ]` (`δ = 1/(n+1)`, `i < (n+1)²`), the
average of the integrand over the previous block `[(i-1)δ, iδ]` (the first block gets `0`). This file proves that
these step functions converge in `L²(0, ∞)` to the integrand, and that they are `L²` contractions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Avg

/-- The mesh `1/(n+1)`. -/
def mesh (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- The grid point `i/(n+1)`. -/
def grid (n i : ℕ) : ℝ := (i : ℝ) * mesh n

/-- The average over the previous block (zero for the first block). -/
def avgB (n : ℕ) (g : ℝ → ℝ) (i : ℕ) : ℝ := (∫ t in grid n (i - 1)..grid n i, g t) / mesh n

/-- The step function of previous-block averages, on `(0, n+1]`. -/
def stepF (n : ℕ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) ^ 2), (Ioc (grid n i) (grid n (i + 1))).indicator (fun _ => avgB n g i) u

theorem mesh_pos (n : ℕ) : 0 < mesh n := inv_pos.2 (by positivity)

theorem grid_succ (n i : ℕ) : grid n (i + 1) = grid n i + mesh n := by
  simp only [grid]; push_cast; ring

theorem grid_nonneg (n i : ℕ) : 0 ≤ grid n i := mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le

theorem grid_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : grid n i ≤ grid n j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mesh_pos n).le

theorem grid_strictMono (n : ℕ) {i j : ℕ} (h : i < j) : grid n i < grid n j :=
  mul_lt_mul_of_pos_right (by exact_mod_cast h) (mesh_pos n)

theorem grid_zero (n : ℕ) : grid n 0 = 0 := by simp [grid]

theorem grid_sq (n : ℕ) : grid n ((n + 1) ^ 2) = (n : ℝ) + 1 := by
  simp only [grid, mesh]; push_cast
  field_simp

/-- The blocks are pairwise disjoint. -/
theorem disjoint_blocks (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ioc (grid n i) (grid n (i + 1))) (Ioc (grid n j) (grid n (j + 1))) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact Set.disjoint_left.2 fun u hu hu' =>
      absurd (hu.2.trans (grid_mono n (Nat.succ_le_of_lt h))) (not_le.2 hu'.1)
  · exact Set.disjoint_left.2 fun u hu hu' =>
      absurd (hu'.2.trans (grid_mono n (Nat.succ_le_of_lt h))) (not_le.2 hu.1)

theorem stepF_eq_of_mem (n : ℕ) (g : ℝ → ℝ) {i : ℕ} (hi : i < (n + 1) ^ 2) {u : ℝ}
    (hu : u ∈ Ioc (grid n i) (grid n (i + 1))) : stepF n g u = avgB n g i := by
  unfold stepF
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hu _
  · intro j _ hji
    exact indicator_of_notMem (Set.disjoint_left.1 (disjoint_blocks n hji.symm) hu) _
  · intro h; exact absurd (Finset.mem_range.2 hi) h

theorem stepF_eq_zero (n : ℕ) (g : ℝ → ℝ) {u : ℝ}
    (hu : ∀ i < (n + 1) ^ 2, u ∉ Ioc (grid n i) (grid n (i + 1))) : stepF n g u = 0 := by
  unfold stepF
  exact Finset.sum_eq_zero fun i hi => indicator_of_notMem (hu i (Finset.mem_range.1 hi)) _

/-- The square of the step function is the step function of the squares. -/
theorem stepF_sq (n : ℕ) (g : ℝ → ℝ) (u : ℝ) :
    stepF n g u ^ 2 = ∑ i ∈ Finset.range ((n + 1) ^ 2),
      (Ioc (grid n i) (grid n (i + 1))).indicator (fun _ => avgB n g i ^ 2) u := by
  by_cases hu : ∃ i < (n + 1) ^ 2, u ∈ Ioc (grid n i) (grid n (i + 1))
  · obtain ⟨i, hi, hu⟩ := hu
    rw [stepF_eq_of_mem n g hi hu, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)
      fun j _ hji => indicator_of_notMem (f := fun _ : ℝ => avgB n g j ^ 2)
        (Set.disjoint_left.1 (disjoint_blocks n hji.symm) hu)]
    exact (indicator_of_mem (f := fun _ : ℝ => avgB n g i ^ 2) hu).symm
  · push Not at hu
    rw [stepF_eq_zero n g hu]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact (Finset.sum_eq_zero fun i hi => indicator_of_notMem (hu i (Finset.mem_range.1 hi)) _).symm

theorem measurable_stepF (n : ℕ) (g : ℝ → ℝ) : Measurable (stepF n g) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

theorem integral_stepF_sq (n : ℕ) (g : ℝ → ℝ) :
    ∫ u, stepF n g u ^ 2 = ∑ i ∈ Finset.range ((n + 1) ^ 2), avgB n g i ^ 2 * mesh n := by
  simp_rw [stepF_sq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (grid_mono n (Nat.le_succ i)), grid_succ,
      add_sub_cancel_left, smul_eq_mul, mul_comm]
  · intro i _
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- Cauchy–Schwarz on an interval: `(∫_a^b g)² ≤ (b - a) ∫_a^b g²`. -/
theorem sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  have hba : 0 < b - a := sub_pos.2 h
  set I := ∫ t in a..b, g t
  set c := I / (b - a)
  have h0 : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have e : ∀ t, (g t - c) ^ 2 = g t ^ 2 - 2 * c * g t + c ^ 2 := fun t => by ring
  simp_rw [e] at h0
  rw [intervalIntegral.integral_add (hg2.sub (hg.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2 (hg.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h0
  have hc : c * (b - a) = I := div_mul_cancel₀ I hba.ne'
  have : I ^ 2 = c ^ 2 * (b - a) ^ 2 := by rw [← hc]; ring
  rw [this]
  nlinarith [h0]

theorem avgB_sq_mul_le (n : ℕ) {g : ℝ → ℝ} (i : ℕ)
    (hg : IntervalIntegrable g volume (grid n (i - 1)) (grid n i))
    (hg2 : IntervalIntegrable (fun t => g t ^ 2) volume (grid n (i - 1)) (grid n i)) :
    avgB n g i ^ 2 * mesh n ≤ ∫ t in grid n (i - 1)..grid n i, g t ^ 2 := by
  have hδ := mesh_pos n
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [avgB]
  have hlen : grid n i - grid n (i - 1) = mesh n := by
    have := grid_succ n (i - 1)
    rw [Nat.sub_add_cancel hi] at this
    linarith
  have hcs := sq_intervalIntegral_le (grid_mono n (Nat.sub_le i 1)) hg hg2
  rw [hlen] at hcs
  unfold avgB
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hδ 2)]
  calc (∫ t in grid n (i - 1)..grid n i, g t) ^ 2 * mesh n
      ≤ (mesh n * ∫ t in grid n (i - 1)..grid n i, g t ^ 2) * mesh n :=
        mul_le_mul_of_nonneg_right hcs hδ.le
    _ = _ := by ring

theorem integrable_stepF_sq (n : ℕ) (g : ℝ → ℝ) : Integrable (fun u => stepF n g u ^ 2) := by
  simp_rw [stepF_sq]
  refine integrable_finset_sum _ fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 ?_
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-! ### `L²` facts on the half-line -/

section HalfLine

variable {g : ℝ → ℝ}

theorem intervalIntegrable_of_memLp (hg : MemLp g 2 (volume.restrict (Ioi 0))) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hs : Ioc a b ⊆ Ioi 0 := fun x hx => lt_of_le_of_lt ha hx.1
  have h1 : MemLp g 2 (volume.restrict (Ioc a b)) :=
    hg.mono_measure (Measure.restrict_mono hs le_rfl)
  haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact h1.integrable one_le_two

theorem intervalIntegrable_sq_of_memLp (hg : MemLp g 2 (volume.restrict (Ioi 0))) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (fun t => g t ^ 2) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h2 : IntegrableOn (fun t => g t ^ 2) (Ioi 0) volume := hg.integrable_sq
  exact h2.mono_set fun x hx => lt_of_le_of_lt ha hx.1

theorem sum_block_sq (n : ℕ) (hg : MemLp g 2 (volume.restrict (Ioi 0))) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), ∫ t in grid n (i - 1)..grid n i, g t ^ 2 =
      ∫ t in (0 : ℝ)..grid n M, g t ^ 2 := by
  induction M with
  | zero => simp [grid_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sq_of_memLp hg le_rfl (grid_nonneg n M))
      (intervalIntegrable_sq_of_memLp hg (grid_nonneg n M) (grid_mono n (Nat.le_succ M)))

theorem intervalIntegral_sq_le (hg : MemLp g 2 (volume.restrict (Ioi 0))) {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, g t ^ 2 ≤ ∫ t in Ioi 0, g t ^ 2 := by
  rw [intervalIntegral.integral_of_le hb]
  exact setIntegral_mono_set hg.integrable_sq
    (Eventually.of_forall fun t => sq_nonneg (g t)) (Eventually.of_forall Ioc_subset_Ioi_self)

/-- **The step function is an `L²` contraction.** -/
theorem integral_stepF_sq_le (n : ℕ) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∫ u, stepF n g u ^ 2 ≤ ∫ u in Ioi 0, g u ^ 2 := by
  rw [integral_stepF_sq]
  obtain ⟨M, hM⟩ : ∃ M, (n + 1) ^ 2 = M + 1 := ⟨(n + 1) ^ 2 - 1, by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    omega⟩
  calc ∑ i ∈ Finset.range ((n + 1) ^ 2), avgB n g i ^ 2 * mesh n
      ≤ ∑ i ∈ Finset.range ((n + 1) ^ 2), ∫ t in grid n (i - 1)..grid n i, g t ^ 2 :=
        Finset.sum_le_sum fun i _ => avgB_sq_mul_le n i
          (intervalIntegrable_of_memLp hg (grid_nonneg n _) (grid_mono n (Nat.sub_le i 1)))
          (intervalIntegrable_sq_of_memLp hg (grid_nonneg n _) (grid_mono n (Nat.sub_le i 1)))
    _ = ∫ t in (0 : ℝ)..grid n M, g t ^ 2 := by rw [hM]; exact sum_block_sq n hg M
    _ ≤ _ := intervalIntegral_sq_le hg (grid_nonneg n M)

theorem avgB_sq_mul_le_total (n i : ℕ) (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    avgB n g i ^ 2 * mesh n ≤ ∫ t in Ioi 0, g t ^ 2 := by
  have h0 := grid_nonneg n (i - 1)
  have h1 := grid_mono n (Nat.sub_le i 1)
  refine (avgB_sq_mul_le n i (intervalIntegrable_of_memLp hg h0 h1)
    (intervalIntegrable_sq_of_memLp hg h0 h1)).trans ?_
  rw [intervalIntegral.integral_of_le h1]
  exact setIntegral_mono_set hg.integrable_sq
    (Eventually.of_forall fun t => sq_nonneg (g t))
    (Eventually.of_forall fun x hx => lt_of_le_of_lt h0 hx.1)

/-- **The block averages are bounded** by a constant depending on the grid. -/
theorem abs_avgB_le (n i : ℕ) (hg : MemLp g 2 (volume.restrict (Ioi 0))) {K : ℝ}
    (hK : ∫ t in Ioi 0, g t ^ 2 ≤ K) : |avgB n g i| ≤ 1 + K * ((n : ℝ) + 1) := by
  have hδ := mesh_pos n
  have h := (avgB_sq_mul_le_total n i hg).trans hK
  have hsq : avgB n g i ^ 2 ≤ K * ((n : ℝ) + 1) := by
    have e : mesh n * ((n : ℝ) + 1) = 1 := by
      simp only [mesh]; field_simp
    calc avgB n g i ^ 2 = avgB n g i ^ 2 * mesh n * ((n : ℝ) + 1) := by
          rw [mul_assoc, e, mul_one]
      _ ≤ K * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right h (by positivity)
  have : |avgB n g i| ≤ 1 + avgB n g i ^ 2 := by
    nlinarith [sq_abs (avgB n g i), abs_nonneg (avgB n g i), sq_nonneg (|avgB n g i| - 1)]
  linarith

end HalfLine

/-! ### Locating a point in a block -/

theorem exists_block (n : ℕ) {N : ℕ} {u : ℝ} (hu : 0 < u) (huN : u ≤ grid n N) :
    ∃ i < N, u ∈ Ioc (grid n i) (grid n (i + 1)) := by
  have hδ := mesh_pos n
  set k := ⌈u / mesh n⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [hk, Nat.ceil_eq_zero] at h
    exact absurd h (not_le.2 (div_pos hu hδ))
  have hkN : k ≤ N := by
    rw [hk]
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hδ]
    exact huN
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have h1 : ((k - 1 : ℕ) : ℝ) < u / mesh n := by
      have := Nat.ceil_lt_add_one (div_pos hu hδ).le
      rw [← hk] at this
      rw [Nat.cast_sub hk1]
      push_cast
      linarith
    simp only [grid]
    exact (lt_div_iff₀ hδ).1 h1
  · rw [Nat.sub_add_cancel hk1]
    simp only [grid]
    exact (div_le_iff₀ hδ).1 (Nat.le_ceil _)

theorem stepF_eq_zero_of_le (n : ℕ) (g : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) : stepF n g u = 0 :=
  stepF_eq_zero n g fun i _ h => absurd (lt_of_le_of_lt (grid_nonneg n i) h.1) (not_lt.2 hu)

theorem stepF_eq_zero_of_gt (n : ℕ) (g : ℝ → ℝ) {u : ℝ} (hu : (n : ℝ) + 1 < u) : stepF n g u = 0 :=
  stepF_eq_zero n g fun i hi h => by
    have := h.2.trans (grid_mono n (Nat.succ_le_of_lt hi))
    rw [grid_sq] at this
    linarith

theorem avgB_zero (n : ℕ) (g : ℝ → ℝ) : avgB n g 0 = 0 := by simp [avgB]

theorem stepF_sub (n : ℕ) {f g : ℝ → ℝ}
    (hf : ∀ i, IntervalIntegrable f volume (grid n (i - 1)) (grid n i))
    (hg : ∀ i, IntervalIntegrable g volume (grid n (i - 1)) (grid n i)) (u : ℝ) :
    stepF n (fun t => f t - g t) u = stepF n f u - stepF n g u := by
  by_cases hu : ∃ i < (n + 1) ^ 2, u ∈ Ioc (grid n i) (grid n (i + 1))
  · obtain ⟨i, hi, hu⟩ := hu
    rw [stepF_eq_of_mem n _ hi hu, stepF_eq_of_mem n _ hi hu, stepF_eq_of_mem n _ hi hu]
    simp only [avgB]
    rw [intervalIntegral.integral_sub (hf i) (hg i), sub_div]
  · push Not at hu
    rw [stepF_eq_zero n _ hu, stepF_eq_zero n _ hu, stepF_eq_zero n _ hu, sub_zero]

/-! ### Continuous compactly supported integrands -/

theorem tendsto_stepF_of_continuous {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Tendsto (fun n => ∫ u in Ioi 0, (stepF n h u - h u) ^ 2) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hs
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, R < x → h x = 0 := by
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
    have := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_abs_self x]
  have hu := hs.uniformContinuous_of_continuous hc
  rw [Metric.uniformContinuous_iff] at hu
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  -- choose the uniform continuity level
  set R' := max R 0 + 2 with hR'
  have hR'pos : 0 < R' := by positivity
  obtain ⟨ε₁, hε₁, hε₁R⟩ : ∃ ε₁ > 0, ε₁ ^ 2 * R' < η / 2 :=
    ⟨Real.sqrt (η / (4 * R')), Real.sqrt_pos.2 (by positivity), by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      linarith⟩
  obtain ⟨ρ, hρ, hρu⟩ := hu ε₁ hε₁
  -- the mesh is eventually small
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 / ρ < N ∧ 2 * (K ^ 2 + 1) / η < N ∧ R' < N :=
    let ⟨N, hN⟩ := exists_nat_gt (2 / ρ + 2 * (K ^ 2 + 1) / η + R')
    ⟨N, by
      have h1 : 0 ≤ 2 / ρ := by positivity
      have h2 : 0 ≤ 2 * (K ^ 2 + 1) / η := by positivity
      refine ⟨by linarith, by linarith, by linarith⟩⟩
  refine ⟨N, fun n hn => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hδ := mesh_pos n
  have hn1 : (n : ℝ) + 1 > 0 := by positivity
  have hδρ : 2 * mesh n < ρ := by
    simp only [mesh]
    rw [← div_eq_mul_inv, div_lt_iff₀ hn1]
    have := (div_lt_iff₀ hρ).1 hN.1
    nlinarith
  have hδ1 : mesh n ≤ 1 := by
    simp only [mesh]
    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hδK : K ^ 2 * mesh n < η / 2 := by
    simp only [mesh]
    rw [← div_eq_mul_inv, div_lt_iff₀ hn1]
    have := (div_lt_iff₀ hη).1 hN.2.1
    nlinarith
  have hRn : R' < (n : ℝ) + 1 := by linarith [hN.2.2]
  -- the pointwise bound on the half-line
  set F : ℝ → ℝ := fun u => (Ioc 0 R').indicator (fun _ => ε₁ ^ 2) u +
    (Ioc 0 (mesh n)).indicator (fun _ => K ^ 2) u with hF
  have hbound : ∀ u, 0 < u → (stepF n h u - h u) ^ 2 ≤ F u := by
    intro u hu0
    have hF0 : 0 ≤ (Ioc 0 R').indicator (fun _ => ε₁ ^ 2) u :=
      indicator_nonneg (fun _ _ => sq_nonneg _) u
    have hF1 : 0 ≤ (Ioc 0 (mesh n)).indicator (fun _ => K ^ 2) u :=
      indicator_nonneg (fun _ _ => sq_nonneg _) u
    rcases le_or_gt u (mesh n) with hum | hum
    · -- the first block
      have hb : u ∈ Ioc (grid n 0) (grid n (0 + 1)) := by
        rw [grid_zero, zero_add, grid_succ, grid_zero, zero_add]; exact ⟨hu0, hum⟩
      show _ ≤ (Ioc 0 R').indicator (fun _ => ε₁ ^ 2) u +
        (Ioc 0 (mesh n)).indicator (fun _ => K ^ 2) u
      rw [stepF_eq_of_mem n h (by positivity) hb, avgB_zero, zero_sub, neg_sq,
        indicator_of_mem (show u ∈ Ioc 0 (mesh n) from ⟨hu0, hum⟩)]
      have : h u ^ 2 ≤ K ^ 2 := by
        have := hK u
        rw [Real.norm_eq_abs] at this
        exact sq_le_sq' (by linarith [neg_abs_le (h u)]) (le_trans (le_abs_self _) this)
      linarith
    rcases le_or_gt u ((n : ℝ) + 1) with hun | hun
    · obtain ⟨i, hi, hui⟩ := exists_block n hu0 (by rw [grid_sq]; exact hun)
      have hi1 : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        subst this
        rw [zero_add, grid_succ, grid_zero, zero_add] at hui
        exact absurd hui.2 (not_le.2 hum)
      rw [stepF_eq_of_mem n h hi hui]
      have hlen : grid n i - grid n (i - 1) = mesh n := by
        have := grid_succ n (i - 1)
        rw [Nat.sub_add_cancel hi1] at this
        linarith
      have hiu : grid n (i + 1) - grid n (i - 1) = 2 * mesh n := by
        rw [grid_succ]; linarith
      -- the average is within `ε₁` of `h u`
      have havg : |avgB n h i - h u| ≤ ε₁ := by
        have e : avgB n h i - h u = (∫ t in grid n (i - 1)..grid n i, (h t - h u)) / mesh n := by
          rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, hlen, avgB, sub_div,
            mul_div_cancel_left₀ _ hδ.ne']
        rw [e, abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := grid n (i - 1))
          (b := grid n i) (C := ε₁) (f := fun t => h t - h u) fun t ht => by
            rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at ht
            have hd : dist t u < ρ := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2, hui.1])]
              linarith [ht.1, hui.2]
            exact (hρu hd).le
        rw [Real.norm_eq_abs, hlen, abs_of_pos hδ] at this
        linarith
      rcases le_or_gt u R' with huR | huR
      · show _ ≤ (Ioc 0 R').indicator (fun _ => ε₁ ^ 2) u +
          (Ioc 0 (mesh n)).indicator (fun _ => K ^ 2) u
        rw [indicator_of_mem (show u ∈ Ioc 0 R' from ⟨hu0, huR⟩)]
        have : (avgB n h i - h u) ^ 2 ≤ ε₁ ^ 2 := by
          have := sq_le_sq' (by linarith [neg_abs_le (avgB n h i - h u)])
            (le_trans (le_abs_self _) havg)
          exact this
        linarith
      · -- far out both vanish
        have hR0 : ∀ t, R < t → h t = 0 := hR
        have huR0 : h u = 0 := hR0 u (by linarith [le_max_left R 0])
        have havg0 : avgB n h i = 0 := by
          simp only [avgB]
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
          · simp
          rw [uIcc_of_le (grid_mono n (Nat.sub_le i 1))] at ht
          exact hR0 t (by linarith [ht.1, le_max_left R 0, hui.2])
        rw [havg0, huR0, sub_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        linarith
    · rw [stepF_eq_zero_of_gt n h hun, hR u (by linarith [le_max_left R 0]), sub_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith
  have hI : ∀ a c : ℝ, Integrable ((Ioc 0 a).indicator (fun _ : ℝ => c)) := fun a c =>
    (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hFint : Integrable F := (hI R' (ε₁ ^ 2)).add (hI (mesh n) (K ^ 2))
  have hle : ∫ u in Ioi 0, (stepF n h u - h u) ^ 2 ≤ ∫ u in Ioi 0, F u :=
    integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _) hFint.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))
  have hFval : ∫ u in Ioi 0, F u = ε₁ ^ 2 * R' + K ^ 2 * mesh n := by
    rw [integral_add (hI R' (ε₁ ^ 2)).integrableOn (hI (mesh n) (K ^ 2)).integrableOn,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self, inter_eq_right.2 Ioc_subset_Ioi_self,
      setIntegral_const, setIntegral_const, Real.volume_real_Ioc_of_le hR'pos.le,
      Real.volume_real_Ioc_of_le hδ.le]
    simp only [sub_zero, smul_eq_mul]
    ring
  have h0 : 0 ≤ ∫ u in Ioi 0, (stepF n h u - h u) ^ 2 :=
    integral_nonneg fun u => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-! ### The general case -/

/-- **Previous-block averages converge in `L²(0, ∞)`.** -/
theorem tendsto_stepF {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun n => ∫ u in Ioi 0, (stepF n g u - g u) ^ 2) atTop (𝓝 0) := by
  have hg0 : MemLp ((Ioi (0 : ℝ)).indicator g) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_indicator_iff_restrict measurableSet_Ioi).2 hg
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε := η / 10 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨h, hs, hgh, hc, hh2⟩ :=
    hg0.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) two_pos hεpos
  rw [ENNReal.ofReal_ofNat] at hh2
  have hhR : MemLp h 2 (volume.restrict (Ioi 0)) := hh2.mono_measure Measure.restrict_le_self
  have hgh2 : MemLp (fun t => g t - h t) 2 (volume.restrict (Ioi 0)) := hg.sub hhR
  -- the approximation error on the half-line
  have hdiff : ∫ u in Ioi 0, (g u - h u) ^ 2 ≤ ε := by
    refine le_trans ?_ hgh
    have hint : Integrable (fun x => ‖(Ioi (0 : ℝ)).indicator g x - h x‖ ^ (2 : ℝ)) := by
      have := ((memLp_indicator_iff_restrict measurableSet_Ioi).2 hg).sub hh2
      simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact this.integrable_sq
    calc ∫ u in Ioi 0, (g u - h u) ^ 2
        = ∫ u in Ioi 0, ‖(Ioi (0 : ℝ)).indicator g u - h u‖ ^ (2 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          simp only [indicator_of_mem hu, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := setIntegral_le_integral hint (Eventually.of_forall fun _ => by positivity)
  have hlim := tendsto_stepF_of_continuous hc hs
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hεpos
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  have h0 : 0 ≤ ∫ u in Ioi 0, (stepF n h u - h u) ^ 2 := integral_nonneg fun u => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hNn
  -- interval integrability on the blocks
  have hgi : ∀ i, IntervalIntegrable g volume (grid n (i - 1)) (grid n i) := fun i =>
    intervalIntegrable_of_memLp hg (grid_nonneg n _) (grid_mono n (Nat.sub_le i 1))
  have hhi : ∀ i, IntervalIntegrable h volume (grid n (i - 1)) (grid n i) := fun i =>
    hc.intervalIntegrable _ _
  -- the decomposition
  have hdec : ∀ u, (stepF n g u - g u) ^ 2 ≤ 3 * ((stepF n (fun t => g t - h t) u) ^ 2 +
      (stepF n h u - h u) ^ 2 + (h u - g u) ^ 2) := by
    intro u
    rw [stepF_sub n hgi hhi u]
    nlinarith [sq_nonneg (stepF n g u - stepF n h u - (stepF n h u - h u)),
      sq_nonneg (stepF n g u - stepF n h u - (h u - g u)),
      sq_nonneg (stepF n h u - h u - (h u - g u))]
  have hI1 : Integrable (fun u => stepF n (fun t => g t - h t) u ^ 2) := integrable_stepF_sq n _
  have hI2 : Integrable (fun u => (stepF n h u - h u) ^ 2) := by
    have hm : Measurable fun u => (stepF n h u - h u) ^ 2 :=
      ((measurable_stepF n h).sub hc.measurable).pow_const 2
    refine Integrable.mono' (((integrable_stepF_sq n h).const_mul 2).add (hh2.integrable_sq.const_mul 2))
      hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (stepF n h u + h u)]
  have hI3 : Integrable (fun u => (h u - g u) ^ 2) (volume.restrict (Ioi 0)) := by
    have := hgh2.integrable_sq
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp only
    ring
  have hRHS : Integrable (fun u => 3 * ((stepF n (fun t => g t - h t) u) ^ 2 +
      (stepF n h u - h u) ^ 2 + (h u - g u) ^ 2)) (volume.restrict (Ioi 0)) :=
    ((hI1.integrableOn.add hI2.integrableOn).add hI3).const_mul 3
  have hle := integral_mono_of_nonneg (μ := volume.restrict (Ioi 0))
    (Eventually.of_forall fun u => sq_nonneg (stepF n g u - g u)) hRHS (Eventually.of_forall hdec)
  have hI12 : Integrable (fun u => stepF n (fun t => g t - h t) u ^ 2 + (stepF n h u - h u) ^ 2)
      (volume.restrict (Ioi 0)) := hI1.integrableOn.add hI2.integrableOn
  rw [integral_const_mul, integral_add hI12 hI3,
    integral_add hI1.integrableOn hI2.integrableOn] at hle
  have hA : ∫ u in Ioi 0, stepF n (fun t => g t - h t) u ^ 2 ≤ ε :=
    (setIntegral_le_integral hI1 (Eventually.of_forall fun _ => sq_nonneg _)).trans
      ((integral_stepF_sq_le n hgh2).trans hdiff)
  have hC : ∫ u in Ioi 0, (h u - g u) ^ 2 ≤ ε := by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_) hdiff
    ring
  have hpos : 0 ≤ ∫ u in Ioi 0, (stepF n g u - g u) ^ 2 := integral_nonneg fun u => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  linarith

end IGBlueprint.Lib.N2_2Avg
