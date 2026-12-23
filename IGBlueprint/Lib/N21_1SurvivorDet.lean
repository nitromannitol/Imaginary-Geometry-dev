import IGBlueprint.Lib.MathlibAll

/-!
# Node 21.1, survivor mean: the sum over one path

A path-by-path form of Itô's formula. `β` is a continuous path on `[0, T]` whose squared increments
along a sequence of partitions add up to `σ` on `[0, σ]`, for `σ = j T / (M+1)`.

* `tendsto_weighted_qv`: the squared increments minus the clock, weighted by a continuous function,
  add up to zero in the limit.
* `tendsto_left_sums`: a function `H` whose increments have the second order expansion with noise
  coefficient `-p` and variance coefficient `k` is the limit of left-point sums:
  `∑ p (Δβ) → H 0 - H T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N21_1Survivor

/-- A sequence of partitions of `[0, T]` with mesh tending to zero. -/
structure Parts (T : ℝ) (s : ℕ → ℕ → ℝ) (N : ℕ → ℕ) : Prop where
  mono : ∀ k, Monotone (s k)
  zero : ∀ k, s k 0 = 0
  le : ∀ k i, s k i ≤ T
  last : ∀ᶠ k in atTop, s k (N k) = T
  mesh : ∀ δ > 0, ∀ᶠ k in atTop, ∀ i, s k (i+1) - s k i ≤ δ

/-- The sum of the squared increments up to `σ`. -/
def qv (β : ℝ → ℝ) (s : ℕ → ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (β (min (s (i+1)) σ) - β (min (s i) σ))^2

/-- The indicator of the partition points before `σ`. -/
def bef (s : ℕ → ℝ) (σ : ℝ) (i : ℕ) : ℝ := if s i < σ then 1 else 0

theorem bef_nonneg (s : ℕ → ℝ) (σ : ℝ) (i : ℕ) : 0 ≤ bef s σ i := by
  unfold bef; split_ifs <;> norm_num

theorem bef_le_one (s : ℕ → ℝ) (σ : ℝ) (i : ℕ) : bef s σ i ≤ 1 := by
  unfold bef; split_ifs <;> norm_num

theorem sum_bef_sub_le (s : ℕ → ℝ) (σ : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (bef s σ i - bef s σ (i+1)) ≤ 1 := by
  rw [Finset.sum_range_sub']
  linarith [bef_le_one s σ 0, bef_nonneg s σ N]

/-- Cutting the sum at `σ` or stopping the path at `σ` differ by at most one increment. -/
theorem abs_sum_bef_sub_qv_le {β : ℝ → ℝ} {s : ℕ → ℝ} (hs : Monotone s) {σ ε : ℝ} (hε : 0 ≤ ε)
    (hβ : ∀ i, ∀ u ∈ Icc (s i) (s (i+1)), (β u - β (s i))^2 ≤ ε) (N : ℕ) :
    |∑ i ∈ Finset.range N, bef s σ i * (β (s (i+1)) - β (s i))^2 - qv β s N σ| ≤ ε := by
  unfold qv
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ Finset.range N, |bef s σ i * (β (s (i+1)) - β (s i))^2 -
      (β (min (s (i+1)) σ) - β (min (s i) σ))^2| ≤ ε * (bef s σ i - bef s σ (i+1)) := by
    intro i _
    have hm : s i ≤ s (i+1) := hs (Nat.le_succ i)
    unfold bef
    by_cases h1 : s i < σ
    · by_cases h2 : s (i+1) < σ
      · simp [h1, h2, min_eq_left h1.le, min_eq_left h2.le]
      · have h2' := not_lt.1 h2
        rw [ite_eq_left h1, ite_eq_right h2, min_eq_left h1.le, min_eq_right h2']
        have e1 := hβ i (s (i+1)) ⟨hm, le_rfl⟩
        have e2 := hβ i σ ⟨h1.le, h2'⟩
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (β (s (i+1)) - β (s i)), sq_nonneg (β σ - β (s i))]
    · have h1' := not_lt.1 h1
      have h2 : ¬ s (i+1) < σ := not_lt.2 (h1'.trans hm)
      simp [h1, h2, min_eq_right h1', min_eq_right (h1'.trans hm)]
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hε (sum_bef_sub_le s σ N)

/-- Weights which add up to little on every interval of a fine division, and which have bounded
total size, add up to little against a continuous function. -/
theorem abs_weighted_sum_le {T : ℝ} {s : ℕ → ℝ} (hs0 : ∀ i, 0 ≤ s i) {b : ℕ → ℝ}
    (hb : ∀ i, T ≤ s i → b i = 0) {k : ℝ → ℝ} {M : ℕ} {τ : ℕ → ℝ} (hτ0 : τ 0 = 0) (hτM : τ M = T)
    (hτ : Monotone τ) {ε : ℝ} (hk : ∀ j < M, ∀ u ∈ Ico (τ j) (τ (j+1)), |k u - k (τ j)| ≤ ε) (N : ℕ) :
    |∑ i ∈ Finset.range N, k (s i) * b i| ≤
      (∑ j ∈ Finset.range M, |k (τ j)| * (|∑ i ∈ Finset.range N, bef s (τ (j+1)) i * b i| +
        |∑ i ∈ Finset.range N, bef s (τ j) i * b i|)) + ε * ∑ i ∈ Finset.range N, |b i| := by
  have hsplit : ∀ i, b i = ∑ j ∈ Finset.range M, (bef s (τ (j+1)) i - bef s (τ j) i) * b i := by
    intro i
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun j => bef s (τ j) i), hτ0, hτM]
    by_cases h : s i < T
    · simp [bef, h, not_lt.2 (hs0 i)]
    · rw [hb i (not_lt.1 h), mul_zero]
  have he : ∑ i ∈ Finset.range N, k (s i) * b i =
      ∑ j ∈ Finset.range M, k (τ j) * (∑ i ∈ Finset.range N, bef s (τ (j+1)) i * b i -
        ∑ i ∈ Finset.range N, bef s (τ j) i * b i) +
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
        (k (s i) - k (τ j)) * ((bef s (τ (j+1)) i - bef s (τ j) i) * b i) := by
    have h1 : ∑ j ∈ Finset.range M, k (τ j) * (∑ i ∈ Finset.range N, bef s (τ (j+1)) i * b i -
        ∑ i ∈ Finset.range N, bef s (τ j) i * b i) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
          k (τ j) * ((bef s (τ (j+1)) i - bef s (τ j) i) * b i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    conv_lhs => rw [hsplit i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hnn : ∀ j, 0 ≤ bef s (τ (j+1)) i - bef s (τ j) i := by
      intro j
      unfold bef
      by_cases h : s i < τ j
      · simp [h, h.trans_le (hτ (Nat.le_succ j))]
      · rw [ite_eq_right h, sub_zero]; split_ifs <;> norm_num
    have hterm : ∀ j ∈ Finset.range M,
        |(k (s i) - k (τ j)) * ((bef s (τ (j+1)) i - bef s (τ j) i) * b i)| ≤
          ε * |b i| * (bef s (τ (j+1)) i - bef s (τ j) i) := by
      intro j hj
      rw [abs_mul, abs_mul, abs_of_nonneg (hnn j)]
      by_cases hu : s i ∈ Ico (τ j) (τ (j+1))
      · calc |k (s i) - k (τ j)| * ((bef s (τ (j+1)) i - bef s (τ j) i) * |b i|)
            ≤ ε * ((bef s (τ (j+1)) i - bef s (τ j) i) * |b i|) :=
              mul_le_mul_of_nonneg_right (hk j (Finset.mem_range.1 hj) _ hu)
                (mul_nonneg (hnn j) (abs_nonneg _))
          _ = _ := by ring
      · have h0 : bef s (τ (j+1)) i - bef s (τ j) i = 0 := by
          unfold bef
          by_cases h : s i < τ j
          · simp [h, h.trans_le (hτ (Nat.le_succ j))]
          · have : ¬ s i < τ (j+1) := fun h' => hu ⟨not_lt.1 h, h'⟩
            simp [h, this]
        rw [h0]; simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => bef s (τ j) i), hτ0, hτM]
    by_cases h : s i < T
    · simp [bef, h, not_lt.2 (hs0 i)]
    · rw [hb i (not_lt.1 h)]; simp

theorem abs_sq_sub_le_of_osc {β : ℝ → ℝ} {T : ℝ} (hβ : ContinuousOn β (Icc 0 T)) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, |u - v| ≤ δ → |β u - β v| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hβ) ε hε
  exact ⟨δ, hδ, fun u hu v hv huv => by
    simpa [Real.dist_eq] using h u hu v hv (by simpa [Real.dist_eq] using huv)⟩

section Limit

variable {T : ℝ} {s : ℕ → ℕ → ℝ} {N : ℕ → ℕ} {β : ℝ → ℝ}

theorem Parts.nonneg (h : Parts T s N) (k i : ℕ) : 0 ≤ s k i :=
  (h.zero k).symm.le.trans (h.mono k (Nat.zero_le i))

/-- The squared increments minus the clock add up to zero before each division point. -/
theorem tendsto_bef_sum (h : Parts T s N) (hβ : ContinuousOn β (Icc 0 T)) {σ : ℝ} (hσ : σ ∈ Icc 0 T)
    (hq : Tendsto (fun k => qv β (s k) (N k) σ) atTop (𝓝 σ)) :
    Tendsto (fun k => ∑ i ∈ Finset.range (N k), bef (s k) σ i *
      ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨δ, hδ, hosc⟩ := abs_sq_sub_le_of_osc hβ (Real.sqrt_pos.2 hε4)
  have h1 := h.mesh (min δ (ε/4)) (lt_min hδ hε4)
  have h2 := (Metric.tendsto_nhds.1 hq) (ε/4) hε4
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1.and (h2.and h.last))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hm, hqk, hl⟩ := hK k hk.le
  have hsq : ∀ i, ∀ u ∈ Icc (s k i) (s k (i+1)), (β u - β (s k i))^2 ≤ ε/4 := by
    intro i u hu
    have hh := hosc u ⟨(h.nonneg k i).trans hu.1, hu.2.trans (h.le k _)⟩ (s k i) ⟨h.nonneg k i, h.le k i⟩
      (by rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
          exact (sub_le_sub_right hu.2 _).trans ((hm i).trans (min_le_left _ _)))
    calc (β u - β (s k i))^2 = |β u - β (s k i)|^2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (ε/4))^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = ε/4 := Real.sq_sqrt hε4.le
  have e1 := abs_sum_bef_sub_qv_le (h.mono k) (σ := σ) hε4.le hsq (N k)
  -- the clock is the same statement for the square root path; done by hand
  have e2 : |∑ i ∈ Finset.range (N k), bef (s k) σ i * (s k (i+1) - s k i) - σ| ≤ ε/4 := by
    have ht : ∑ i ∈ Finset.range (N k), (min (s k (i+1)) σ - min (s k i) σ) = σ := by
      rw [Finset.sum_range_sub (fun i => min (s k i) σ), hl, h.zero k, min_eq_right hσ.2,
        min_eq_left hσ.1, sub_zero]
    rw [show ∑ i ∈ Finset.range (N k), bef (s k) σ i * (s k (i+1) - s k i) - σ =
      ∑ i ∈ Finset.range (N k), (bef (s k) σ i * (s k (i+1) - s k i) -
        (min (s k (i+1)) σ - min (s k i) σ)) by rw [Finset.sum_sub_distrib, ht]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh : ∀ i ∈ Finset.range (N k), |bef (s k) σ i * (s k (i+1) - s k i) -
        (min (s k (i+1)) σ - min (s k i) σ)| ≤ ε/4 * (bef (s k) σ i - bef (s k) σ (i+1)) := by
      intro i _
      have hmi : s k i ≤ s k (i+1) := h.mono k (Nat.le_succ i)
      have hmesh := (hm i).trans (min_le_right _ _)
      unfold bef
      by_cases h1 : s k i < σ
      · by_cases h2 : s k (i+1) < σ
        · simp [h1, h2, min_eq_left h1.le, min_eq_left h2.le]
        · have h2' := not_lt.1 h2
          rw [ite_eq_left h1, ite_eq_right h2, min_eq_left h1.le, min_eq_right h2', abs_le]
          constructor <;> linarith
      · have h1' := not_lt.1 h1
        have h2 : ¬ s k (i+1) < σ := not_lt.2 (h1'.trans hmi)
        simp [h1, h2, min_eq_right h1', min_eq_right (h1'.trans hmi)]
    refine (Finset.sum_le_sum hh).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right hε4.le (sum_bef_sub_le _ σ _)
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq] at hqk
  have he : ∑ i ∈ Finset.range (N k), bef (s k) σ i *
      ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i)) =
      (∑ i ∈ Finset.range (N k), bef (s k) σ i * (β (s k (i+1)) - β (s k i))^2 - qv β (s k) (N k) σ) +
      (qv β (s k) (N k) σ - σ) -
      (∑ i ∈ Finset.range (N k), bef (s k) σ i * (s k (i+1) - s k i) - σ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [he]
  have := abs_le.1 e1; have := abs_le.1 e2; have := abs_lt.1 hqk
  rw [abs_lt]; constructor <;> linarith

/-- The division points `j T / (M+1)`. -/
def divPt (T : ℝ) (M j : ℕ) : ℝ := j * T / (M+1)

theorem divPt_mem (hT : 0 ≤ T) {M j : ℕ} (hj : j ≤ M+1) : divPt T M j ∈ Icc 0 T := by
  unfold divPt
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hT

/-- The total of the squared increments is eventually bounded. -/
theorem eventually_sum_sq_le (h : Parts T s N)
    (hq : ∀ M j : ℕ, j ≤ M+1 → Tendsto (fun k => qv β (s k) (N k) (divPt T M j)) atTop (𝓝 (divPt T M j))) :
    ∀ᶠ k in atTop, ∑ i ∈ Finset.range (N k), (β (s k (i+1)) - β (s k i))^2 ≤ T+1 := by
  have h1 := hq 0 1 le_rfl
  have e : divPt T 0 1 = T := by simp [divPt]
  rw [e] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one T))] with k hk
  refine le_trans (le_of_eq ?_) hk.le
  unfold qv
  exact Finset.sum_congr rfl fun i _ => by rw [min_eq_left (h.le k _), min_eq_left (h.le k _)]

/-- The squared increments minus the clock, weighted by a continuous function, add up to zero. -/
theorem tendsto_weighted_qv (h : Parts T s N) (hT : 0 ≤ T) (hβ : ContinuousOn β (Icc 0 T))
    (hq : ∀ M j : ℕ, j ≤ M+1 → Tendsto (fun k => qv β (s k) (N k) (divPt T M j)) atTop (𝓝 (divPt T M j)))
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T)) :
    Tendsto (fun k => ∑ i ∈ Finset.range (N k), c (s k i) *
      ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε/(2*(2*T+1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hosc⟩ := abs_sq_sub_le_of_osc hc hε'0
  obtain ⟨M, hM⟩ := exists_nat_gt (T/δ)
  set τ := divPt T M with hτ
  have hτ0 : τ 0 = 0 := by simp [hτ, divPt]
  have hτM : τ (M+1) = T := by
    simp only [hτ, divPt]; push_cast; field_simp
  have hτm : Monotone τ := by
    intro i j hij
    simp only [hτ, divPt]
    gcongr
  have hstep : ∀ j, τ (j+1) - τ j ≤ δ := by
    intro j
    have : τ (j+1) - τ j = T/(M+1) := by simp only [hτ, divPt]; push_cast; ring
    rw [this, div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ).1 hM
    nlinarith
  have hosc' : ∀ j < M+1, ∀ u ∈ Ico (τ j) (τ (j+1)), |c u - c (τ j)| ≤ ε' := by
    intro j hj u hu
    have h1 : τ j ∈ Icc 0 T := divPt_mem hT hj.le
    have h2 : τ (j+1) ∈ Icc 0 T := divPt_mem hT (Nat.succ_le_of_lt hj)
    refine hosc u ⟨h1.1.trans hu.1, hu.2.le.trans h2.2⟩ _ h1 ?_
    rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
    linarith [hstep j, hu.2]
  -- the finite sum over the division tends to zero
  have hz : ∀ j ≤ M+1, Tendsto (fun k => ∑ i ∈ Finset.range (N k), bef (s k) (τ j) i *
      ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))) atTop (𝓝 0) :=
    fun j hj => tendsto_bef_sum h hβ (divPt_mem hT hj) (hq M j hj)
  have hfin : Tendsto (fun k => ∑ j ∈ Finset.range (M+1), |c (τ j)| *
      (|∑ i ∈ Finset.range (N k), bef (s k) (τ (j+1)) i *
        ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))| +
       |∑ i ∈ Finset.range (N k), bef (s k) (τ j) i *
        ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))|)) atTop (𝓝 0) := by
    have : (0:ℝ) = ∑ j ∈ Finset.range (M+1), |c (τ j)| * (|0| + |0|) := by simp
    rw [this]
    refine tendsto_finsetSum _ fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    exact (((hz (j+1) (Nat.succ_le_of_lt hj')).abs).add ((hz j hj'.le).abs)).const_mul _
  filter_upwards [hfin.eventually (gt_mem_nhds (half_pos hε)), eventually_sum_sq_le h hq, h.last]
    with k hk hb hl
  rw [Real.dist_eq, sub_zero]
  have key := abs_weighted_sum_le (T := T) (h.nonneg k)
    (b := fun i => (β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))
    (fun i hi => by
      have e1 : s k i = T := le_antisymm (h.le k i) hi
      have e2 : s k (i+1) = T := le_antisymm (h.le k _) (hi.trans (h.mono k (Nat.le_succ i)))
      simp [e1, e2]) hτ0 hτM hτm hosc' (N k)
  have hvar : ∑ i ∈ Finset.range (N k), |(β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i)| ≤ 2*T+1 := by
    have h1 : ∑ i ∈ Finset.range (N k), (s k (i+1) - s k i) = T := by
      rw [Finset.sum_range_sub (s k), hl, h.zero k, sub_zero]
    calc _ ≤ ∑ i ∈ Finset.range (N k), ((β (s k (i+1)) - β (s k i))^2 + (s k (i+1) - s k i)) :=
          Finset.sum_le_sum fun i _ => by
            have := sub_nonneg.2 (h.mono k (Nat.le_succ i))
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (β (s k (i+1)) - β (s k i))]
      _ ≤ 2*T+1 := by rw [Finset.sum_add_distrib, h1]; linarith
  have hlast : ε' * ∑ i ∈ Finset.range (N k), |(β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i)| ≤ ε/2 := by
    calc _ ≤ ε' * (2*T+1) := mul_le_mul_of_nonneg_left hvar hε'0.le
      _ = ε/2 := by rw [hε']; field_simp
  linarith

/-- **Itô's formula along one path.** -/
theorem tendsto_left_sums (h : Parts T s N) (hT : 0 ≤ T) (hβ : ContinuousOn β (Icc 0 T))
    (hq : ∀ M j : ℕ, j ≤ M+1 → Tendsto (fun k => qv β (s k) (N k) (divPt T M j)) atTop (𝓝 (divPt T M j)))
    {H p c α : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T)) (hα : IntervalIntegrable α volume 0 T)
    (hH : ∀ ε > 0, ∃ δ > 0, ∀ u v, 0 ≤ u → u ≤ v → v ≤ T → v - u ≤ δ →
      |H v - H u + p u * (β v - β u) - c u * ((β v - β u)^2 - (v - u))| ≤
        ε * ((v - u) + (∫ r in u..v, α r) + (β v - β u)^2)) :
    Tendsto (fun k => ∑ i ∈ Finset.range (N k), p (s k i) * (β (s k (i+1)) - β (s k i))) atTop
      (𝓝 (H 0 - H T)) := by
  have hw := tendsto_weighted_qv h hT hβ hq hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  set A := |∫ r in (0:ℝ)..T, α r| with hA
  set ε' := ε/(2*(2*T+1+A)) with hε'
  have hA0 : 0 ≤ A := abs_nonneg _
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hloc⟩ := hH ε' hε'0
  filter_upwards [(Metric.tendsto_nhds.1 hw) (ε/2) (half_pos hε), eventually_sum_sq_le h hq,
    h.last, h.mesh δ hδ] with k hk hb hl hm
  rw [Real.dist_eq] at hk ⊢
  rw [sub_zero] at hk
  have hmi (i : ℕ) : s k i ≤ s k (i+1) := h.mono k (Nat.le_succ i)
  have hterm : ∀ i ∈ Finset.range (N k),
      |H (s k (i+1)) - H (s k i) + p (s k i) * (β (s k (i+1)) - β (s k i)) -
        c (s k i) * ((β (s k (i+1)) - β (s k i))^2 - (s k (i+1) - s k i))| ≤
      ε' * ((s k (i+1) - s k i) + (∫ r in s k i..s k (i+1), α r) + (β (s k (i+1)) - β (s k i))^2) :=
    fun i _ => hloc _ _ (h.nonneg k i) (hmi i) (h.le k _) (hm i)
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hint : ∑ i ∈ Finset.range (N k), ∫ r in s k i..s k (i+1), α r = ∫ r in (0:ℝ)..T, α r := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := s k) (n := N k) (f := α),
      hl, h.zero k]
    intro i _
    refine hα.mono_set ?_
    rw [uIcc_of_le (hmi i), uIcc_of_le hT]
    exact Icc_subset_Icc (h.nonneg k i) (h.le k _)
  have htel : ∑ i ∈ Finset.range (N k), (H (s k (i+1)) - H (s k i)) = H T - H 0 := by
    rw [Finset.sum_range_sub (fun i => H (s k i)), hl, h.zero k]
  have hclock : ∑ i ∈ Finset.range (N k), (s k (i+1) - s k i) = T := by
    rw [Finset.sum_range_sub (s k), hl, h.zero k, sub_zero]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hint, hclock] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htel] at hsum
  have hbd : ε' * (T + (∫ r in (0:ℝ)..T, α r) +
      ∑ i ∈ Finset.range (N k), (β (s k (i+1)) - β (s k i))^2) ≤ ε/2 := by
    calc _ ≤ ε' * (2*T+1+A) := by
          refine mul_le_mul_of_nonneg_left ?_ hε'0.le
          linarith [le_abs_self (∫ r in (0:ℝ)..T, α r)]
      _ = ε/2 := by rw [hε']; field_simp
  have h1 := abs_le.1 (hsum.trans hbd)
  have h2 := abs_lt.1 hk
  rw [abs_lt]
  constructor <;> linarith

end Limit

end IGBlueprint.Lib.N21_1Survivor
