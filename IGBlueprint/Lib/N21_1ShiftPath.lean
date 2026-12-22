import IGBlueprint.Lib.N2_2Ito3

/-!
# Node 21.1, Fact 5, deterministic part

For a continuous path `x`, the block-average sums of the indicator of `(0, b]` against `x` converge to
`x b - x 0` (`tendsto_detSum_Iic`). By linearity the sums of a step function read after a time shift
converge to the elementary sum over the shifted blocks (`tendsto_detSum_shift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Shift

open IGBlueprint.Lib.N2_2Avg IGBlueprint.Lib.N2_2Ito

/-- The block-average sum of `f` against the path `x`. -/
def detSum (x : ℝ≥0 → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) ^ 2), avgB n f i * (x (gridT n (i + 1)) - x (gridT n i))

/-- The indicator of `(-∞, b]`. -/
def upTo (b : ℝ) : ℝ → ℝ := (Iic b).indicator fun _ => 1

theorem upTo_of_le {b u : ℝ} (h : u ≤ b) : upTo b u = 1 := indicator_of_mem (mem_Iic.2 h) _
theorem upTo_of_lt {b u : ℝ} (h : b < u) : upTo b u = 0 :=
  indicator_of_notMem (fun h' => absurd (mem_Iic.1 h') (not_le.2 h)) _

theorem upTo_nonneg (b u : ℝ) : 0 ≤ upTo b u := indicator_nonneg (fun _ _ => zero_le_one) u
theorem upTo_le_one (b u : ℝ) : upTo b u ≤ 1 := indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) u

theorem intervalIntegrable_upTo (b s t : ℝ) : IntervalIntegrable (upTo b) volume s t :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    ((measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun u => by
      show |upTo b u| ≤ |(1 : ℝ)|
      rw [abs_of_nonneg (upTo_nonneg b u), abs_one]
      exact upTo_le_one b u)

theorem grid_sub_pred (n : ℕ) {i : ℕ} (hi : 1 ≤ i) : grid n i - grid n (i - 1) = mesh n := by
  have := grid_succ n (i - 1)
  rw [Nat.sub_add_cancel hi] at this
  linarith

/-- Averages only see the open half-line. -/
theorem avgB_congr {f f' : ℝ → ℝ} (h : ∀ u, 0 < u → f u = f' u) (n i : ℕ) :
    avgB n f i = avgB n f' i := by
  unfold avgB
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
  exact h u (lt_of_le_of_lt (grid_nonneg n _) hu.1)

theorem avgB_upTo_one {b : ℝ} {n i : ℕ} (hi : 1 ≤ i) (h : grid n i ≤ b) : avgB n (upTo b) i = 1 := by
  unfold avgB
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))
    (Eventually.of_forall fun u hu => ?_), intervalIntegral.integral_const, smul_eq_mul, mul_one,
    grid_sub_pred n hi, div_self (mesh_pos n).ne']
  rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
  exact upTo_of_le (hu.2.trans h)

theorem avgB_upTo_zero {b : ℝ} {n i : ℕ} (h : b ≤ grid n (i - 1)) : avgB n (upTo b) i = 0 := by
  unfold avgB
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
    (Eventually.of_forall fun u hu => ?_), intervalIntegral.integral_zero, zero_div]
  rw [uIoc_of_le (grid_mono n (Nat.sub_le i 1))] at hu
  exact upTo_of_lt (h.trans_lt hu.1)

theorem abs_avgB_upTo_le (b : ℝ) (n i : ℕ) : |avgB n (upTo b) i| ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [avgB_zero]
  have hle := grid_mono n (Nat.sub_le i 1)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := grid n (i - 1)) (b := grid n i)
    (C := 1) (f := upTo b) fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (upTo_nonneg b u)]; exact upTo_le_one b u
  rw [grid_sub_pred n hi, abs_of_pos (mesh_pos n), one_mul, Real.norm_eq_abs] at h
  unfold avgB
  rw [abs_div, abs_of_pos (mesh_pos n)]
  exact (div_le_one (mesh_pos n)).2 h

/-- The closed form of the block-average sums of the indicator of `(0, b]`. -/
theorem detSum_upTo (x : ℝ≥0 → ℝ) {b : ℝ} {n N : ℕ} (hN : N + 2 ≤ (n + 1) ^ 2)
    (h1 : grid n N ≤ b) (h2 : b ≤ grid n (N + 1)) :
    detSum x (upTo b) n = x (gridT n (N + 1)) - x (gridT n 1) +
      avgB n (upTo b) (N + 1) * (x (gridT n (N + 2)) - x (gridT n (N + 1))) := by
  unfold detSum
  rw [← Finset.sum_subset (Finset.range_mono hN) fun i _ hi => ?_, Finset.sum_range_succ,
    Finset.sum_range_succ']
  · rw [avgB_zero, zero_mul, add_zero, Finset.sum_congr rfl fun i hi => ?_,
      Finset.sum_range_sub (fun i => x (gridT n (i + 1)))]
    rw [avgB_upTo_one (Nat.succ_le_succ (Nat.zero_le _))
      ((grid_mono n (Nat.succ_le_of_lt (Finset.mem_range.1 hi))).trans h1), one_mul]
  · rw [Finset.mem_range, not_lt] at hi
    rw [avgB_upTo_zero (h2.trans (grid_mono n (by omega))), zero_mul]

theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at this
  exact this

theorem tendsto_gridT_of_abs_le {k : ℕ → ℕ} {b : ℝ≥0} (C : ℝ)
    (h : ∀ n, |grid n (k n) - b| ≤ C * mesh n) : Tendsto (fun n => gridT n (k n)) atTop (𝓝 b) := by
  rw [← NNReal.tendsto_coe]
  simp only [coe_gridT]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using tendsto_mesh.const_mul C)
  rw [Real.dist_eq]; exact h n

/-- **The block-average sums of the indicator of `(0, b]` converge to `x b - x 0`.** -/
theorem tendsto_detSum_upTo {x : ℝ≥0 → ℝ} (hx : Continuous x) (b : ℝ≥0) :
    Tendsto (detSum x (upTo b)) atTop (𝓝 (x b - x 0)) := by
  set N : ℕ → ℕ := fun n => ⌊(b : ℝ) * ((n : ℝ) + 1)⌋₊ with hN
  have hp : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hm : ∀ n, mesh n * ((n : ℝ) + 1) = 1 := fun n => inv_mul_cancel₀ (hp n).ne'
  have h1 : ∀ n, grid n (N n) ≤ b := fun n => by
    have := Nat.floor_le (mul_nonneg b.2 (hp n).le)
    calc grid n (N n) ≤ (b : ℝ) * ((n : ℝ) + 1) * mesh n :=
          mul_le_mul_of_nonneg_right this (mesh_pos n).le
      _ = b := by rw [mul_assoc, mul_comm ((n : ℝ) + 1), hm, mul_one]
  have h2 : ∀ n, (b : ℝ) ≤ grid n (N n + 1) := fun n => by
    have := (Nat.lt_floor_add_one ((b : ℝ) * ((n : ℝ) + 1))).le
    calc (b : ℝ) = (b : ℝ) * ((n : ℝ) + 1) * mesh n := by
          rw [mul_assoc, mul_comm ((n : ℝ) + 1), hm, mul_one]
      _ ≤ ((N n : ℝ) + 1) * mesh n := mul_le_mul_of_nonneg_right this (mesh_pos n).le
      _ = _ := by simp only [grid]; push_cast; ring
  have e1 : ∀ n, grid n (N n + 1) = grid n (N n) + mesh n := fun n => grid_succ n _
  have e2 : ∀ n, grid n (N n + 2) = grid n (N n) + 2 * mesh n := fun n => by
    rw [grid_succ n (N n + 1), e1]; ring
  have hev : ∀ᶠ n : ℕ in atTop, N n + 2 ≤ (n + 1) ^ 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((b : ℝ) + 2)
    filter_upwards [eventually_ge_atTop M] with n hn
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
    have hf := Nat.floor_le (mul_nonneg b.2 (hp n).le)
    have : ((N n : ℕ) : ℝ) + 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hb0 : (0 : ℝ) ≤ b := b.2
      have : (b : ℝ) * ((n : ℝ) + 1) + 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [hp n]
      exact (add_le_add hf le_rfl).trans this
    exact_mod_cast this
  have t1 : Tendsto (fun n => x (gridT n (N n + 1))) atTop (𝓝 (x b)) :=
    (hx.tendsto b).comp (tendsto_gridT_of_abs_le 1 fun n => by
      rw [abs_le]; constructor <;> linarith [h1 n, h2 n, e1 n, mesh_pos n])
  have t2 : Tendsto (fun n => x (gridT n (N n + 2))) atTop (𝓝 (x b)) :=
    (hx.tendsto b).comp (tendsto_gridT_of_abs_le 2 fun n => by
      rw [abs_le]; constructor <;> linarith [h1 n, h2 n, e1 n, e2 n, mesh_pos n])
  have t0 : Tendsto (fun n => x (gridT n 1)) atTop (𝓝 (x 0)) :=
    (hx.tendsto 0).comp (tendsto_gridT_of_abs_le (k := fun _ => 1) 1 fun n => by
      have : grid n 1 = mesh n := by simp [grid]
      rw [this, NNReal.coe_zero, sub_zero, abs_of_pos (mesh_pos n), one_mul])
  have t3 : Tendsto (fun n => avgB n (upTo b) (N n + 1) *
      (x (gridT n (N n + 2)) - x (gridT n (N n + 1)))) atTop (𝓝 0) := by
    have := t2.sub t1
    rw [sub_self] at this
    have hn := this.norm
    rw [norm_zero] at hn
    refine squeeze_zero_norm (fun n => ?_) hn
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_avgB_upTo_le b n _)
  have := (t1.sub t0).add t3
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hev] with n hn
  exact (detSum_upTo x hn (h1 n) (h2 n)).symm

/-! ### Linearity -/

theorem avgB_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b)
    (hf' : ∀ j a b, IntervalIntegrable (f' j) volume a b) (n i : ℕ) :
    avgB n (fun u => ∑ j ∈ s, c j * (f j u - f' j u)) i =
      ∑ j ∈ s, c j * (avgB n (f j) i - avgB n (f' j) i) := by
  unfold avgB
  rw [intervalIntegral.integral_finsetSum fun j _ => ((hf j _ _).sub (hf' j _ _)).const_mul _,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hf j _ _) (hf' j _ _)]
  ring

theorem detSum_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f f' : ι → ℝ → ℝ)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b)
    (hf' : ∀ j a b, IntervalIntegrable (f' j) volume a b) (x : ℝ≥0 → ℝ) (n : ℕ) :
    detSum x (fun u => ∑ j ∈ s, c j * (f j u - f' j u)) n =
      ∑ j ∈ s, c j * (detSum x (f j) n - detSum x (f' j) n) := by
  unfold detSum
  simp_rw [avgB_sum s c f f' hf hf', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A block read after a shift by `T`, on the open half-line. -/
theorem indicator_blk_shift (m j : ℕ) (T : ℝ≥0) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    (blk m j).indicator (fun _ => c) (T + u) =
      c * (upTo ((gridT m (j + 1) - T : ℝ≥0) : ℝ) u - upTo ((gridT m j - T : ℝ≥0) : ℝ) u) := by
  have key : ∀ k, (u ≤ ((gridT m k - T : ℝ≥0) : ℝ) ↔ (T : ℝ) + u ≤ grid m k) := fun k => by
    rw [NNReal.coe_sub_def, le_max_iff, coe_gridT]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (not_le.2 hu)
    · intro h; left; linarith
  have hm := grid_mono m (Nat.le_succ j)
  by_cases h1 : (T : ℝ) + u ≤ grid m j
  · rw [upTo_of_le ((key j).2 h1), upTo_of_le ((key (j + 1)).2 (h1.trans hm)),
      indicator_of_notMem fun h => absurd h.1 (not_lt.2 h1)]
    ring
  · rw [upTo_of_lt (not_le.1 (mt (key j).1 h1))]
    by_cases h2 : (T : ℝ) + u ≤ grid m (j + 1)
    · rw [upTo_of_le ((key (j + 1)).2 h2), indicator_of_mem (show (T : ℝ) + u ∈ blk m j from ⟨not_le.1 h1, h2⟩)]; ring
    · rw [upTo_of_lt (not_le.1 (mt (key (j + 1)).1 h2)), indicator_of_notMem fun h => h2 h.2]; ring

/-- **The sums of a step function read after the shift by `T`** converge to the elementary sum over
the shifted blocks. -/
theorem tendsto_detSum_shift {x : ℝ≥0 → ℝ} (hx : Continuous x) (T : ℝ≥0) (m : ℕ) (g : ℝ → ℝ) :
    Tendsto (detSum x fun u => stepF m g (T + u)) atTop
      (𝓝 (∑ j ∈ Finset.range ((m + 1) ^ 2),
        avgB m g j * (x (gridT m (j + 1) - T) - x (gridT m j - T)))) := by
  have e : ∀ n, detSum x (fun u => stepF m g (T + u)) n =
      ∑ j ∈ Finset.range ((m + 1) ^ 2), avgB m g j *
        (detSum x (upTo ((gridT m (j + 1) - T : ℝ≥0) : ℝ)) n -
          detSum x (upTo ((gridT m j - T : ℝ≥0) : ℝ)) n) := fun n => by
    rw [← detSum_sum _ _ _ _ (fun j => intervalIntegrable_upTo _)
      (fun j => intervalIntegrable_upTo _)]
    unfold detSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avgB_congr fun u hu => ?_]
    unfold stepF
    exact Finset.sum_congr rfl fun j _ => indicator_blk_shift m j T _ hu
  simp_rw [show detSum x (fun u => stepF m g (T + u)) = _ from funext e]
  refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  have := (tendsto_detSum_upTo hx (gridT m (j + 1) - T)).sub (tendsto_detSum_upTo hx (gridT m j - T))
  rwa [sub_sub_sub_cancel_right] at this

end IGBlueprint.Lib.N21_1Shift
