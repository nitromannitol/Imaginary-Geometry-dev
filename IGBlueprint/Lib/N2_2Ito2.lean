import IGBlueprint.Lib.N2_2Ito
import IGBlueprint.Lib.N2_2Avg

/-!
# Node 2.2, item 3: elementary sums against a martingale stopped at `τ`

`X` is a square integrable martingale whose square has compensator `t ∧ τ` (the Brownian motion stopped at `τ`).
Two elementary sums with bounded coefficients known at the left ends of their (possibly different) grids pair to the
time integral, over `[0, τ)`, of the product of their step functions (`integral_elem_mul_elem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- The clock `t ∧ τ`. -/
def clockA (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ := (min (t : ℝ≥0∞) (τ ω)).toReal

/-- The times before `τ`. -/
def below (τ : Ω → ℝ≥0∞) (ω : Ω) : Set ℝ := {u | ENNReal.ofReal u < τ ω}

theorem measurableSet_below (τ : Ω → ℝ≥0∞) (ω : Ω) : MeasurableSet (below τ ω) :=
  measurableSet_lt ENNReal.measurable_ofReal measurable_const

theorem clockA_le (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : clockA τ t ω ≤ t := by
  unfold clockA
  have : min (t : ℝ≥0∞) (τ ω) ≤ t := min_le_left _ _
  calc (min (t : ℝ≥0∞) (τ ω)).toReal ≤ (t : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.coe_ne_top this
    _ = t := by simp

theorem clockA_nonneg (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : 0 ≤ clockA τ t ω := ENNReal.toReal_nonneg

/-- The measure of the part of `(a, b]` before `τ`. -/
theorem volume_Ioc_inter_below {a b : ℝ≥0} (hab : a ≤ b) (τ : Ω → ℝ≥0∞) (ω : Ω) :
    volume.real (Ioc (a : ℝ) b ∩ below τ ω) = clockA τ b ω - clockA τ a ω := by
  unfold clockA below
  rcases eq_or_ne (τ ω) ⊤ with h | h
  · have : {u : ℝ | ENNReal.ofReal u < τ ω} = univ := by
      ext u; simp [h]
    rw [this, inter_univ, Real.volume_real_Ioc_of_le (by exact_mod_cast hab), h]
    simp
  · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T : ℝ≥0∞) = τ ω := ⟨(τ ω).toNNReal, ENNReal.coe_toNNReal h⟩
    rw [← hT]
    have e : Ioc (a : ℝ) b ∩ {u : ℝ | ENNReal.ofReal u < (T : ℝ≥0∞)} = Ioc (a : ℝ) b ∩ Iio (T : ℝ) := by
      ext u
      simp only [mem_inter_iff, mem_Ioc, mem_setOf_eq, mem_Iio, and_congr_right_iff]
      intro h1
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_trans a.2 h1.1.le)]
    have hvol : volume (Ioc (a : ℝ) b ∩ Iio (T : ℝ)) = ENNReal.ofReal (min (b : ℝ) T - a) := by
      refine le_antisymm ?_ ?_
      · calc volume (Ioc (a : ℝ) b ∩ Iio (T : ℝ)) ≤ volume (Ioc (a : ℝ) (min (b : ℝ) T)) :=
            measure_mono fun u (hu : u ∈ Ioc (a : ℝ) b ∩ Iio (T : ℝ)) =>
              (⟨hu.1.1, le_min hu.1.2 (le_of_lt hu.2)⟩ : u ∈ Ioc (a : ℝ) (min (b : ℝ) T))
          _ = _ := Real.volume_Ioc
      · calc ENNReal.ofReal (min (b : ℝ) T - a) = volume (Ioo (a : ℝ) (min (b : ℝ) T)) :=
            Real.volume_Ioo.symm
          _ ≤ volume (Ioc (a : ℝ) b ∩ Iio (T : ℝ)) := by
            refine measure_mono fun u hu => ?_
            have h2 : u < min (b : ℝ) T := hu.2
            exact ⟨⟨hu.1, (lt_of_lt_of_le h2 (min_le_left _ _)).le⟩, lt_of_lt_of_le h2 (min_le_right _ _)⟩
    rw [e, measureReal_def, hvol]
    simp only [ENNReal.toReal_min, ENNReal.coe_ne_top, ne_eq, not_false_eq_true, ENNReal.coe_toReal]
    rcases le_total (a : ℝ) T with haT | haT
    · rw [min_eq_left haT, ENNReal.toReal_ofReal (sub_nonneg.2 (le_min (by exact_mod_cast hab) haT))]
    · have hbT : (T : ℝ) ≤ b := haT.trans (by exact_mod_cast hab)
      rw [min_eq_right haT, min_eq_right hbT, sub_self, ENNReal.ofReal_of_nonpos (sub_nonpos.2 haT),
        ENNReal.toReal_zero]

theorem measurable_clockA {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (t : ℝ≥0) : Measurable (clockA τ t) :=
  (measurable_const.min hτ).ennreal_toReal

theorem integrable_clockA [IsFiniteMeasure P] {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (t : ℝ≥0) :
    Integrable (clockA τ t) P := by
  refine Integrable.of_bound (C := t) (measurable_clockA hτ t).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (clockA_nonneg τ t ω)]
  exact clockA_le τ t ω

theorem Ioc_inter_Ioc_eq (s t s' t' : ℝ) :
    Ioc s t ∩ Ioc s' t' = Ioc (max s s') (max (max s s') (min t t')) := by
  ext u
  simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩
  · rintro ⟨⟨h1, h3⟩, h⟩
    rcases h with (h | h) | ⟨h2, h4⟩
    · exact absurd h (not_le.2 h1)
    · exact absurd h (not_le.2 h3)
    · exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The compensator increment over the overlap of two intervals is the length of the overlap before `τ`. -/
theorem clockA_overlap (τ : Ω → ℝ≥0∞) (s t s' t' : ℝ≥0) (ω : Ω) :
    clockA τ (max (max s s') (min t t')) ω - clockA τ (max s s') ω =
      volume.real (Ioc (s : ℝ) t ∩ Ioc (s' : ℝ) t' ∩ below τ ω) := by
  rw [Ioc_inter_Ioc_eq, ← volume_Ioc_inter_below (le_max_left (max s s') (min t t'))]
  simp only [NNReal.coe_max, NNReal.coe_min]

/-! ### Elementary sums on the grids `i / (n + 1)` -/

/-- The grid points as times. -/
def gridT (n i : ℕ) : ℝ≥0 := ⟨N2_2Avg.grid n i, N2_2Avg.grid_nonneg n i⟩

@[simp] theorem coe_gridT (n i : ℕ) : (gridT n i : ℝ) = N2_2Avg.grid n i := rfl

theorem gridT_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : gridT n i ≤ gridT n j := by
  rw [← NNReal.coe_le_coe, coe_gridT, coe_gridT]; exact N2_2Avg.grid_mono n h

/-- The `i`-th block of the `n`-th grid. -/
def blk (n i : ℕ) : Set ℝ := Ioc (N2_2Avg.grid n i) (N2_2Avg.grid n (i + 1))

/-- The elementary sum with coefficient `c i` on the `i`-th block. -/
def elemSum (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (c : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) ^ 2), c i ω * (X (gridT n (i + 1)) ω - X (gridT n i) ω)

/-- The step function with value `a i` on the `i`-th block. -/
def stepC (n : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) ^ 2), (blk n i).indicator (fun _ => a i) u

theorem stepF_eq_stepC (n : ℕ) (g : ℝ → ℝ) : N2_2Avg.stepF n g = stepC n (N2_2Avg.avgB n g) := rfl

theorem volume_blk_lt_top (n i : ℕ) : volume (blk n i) < ⊤ := by
  rw [blk, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top

/-- The integral over `S` of the product of two step functions. -/
theorem setIntegral_stepC_mul (S : Set ℝ) (hS : MeasurableSet S) (n m : ℕ) (a b : ℕ → ℝ) :
    ∫ u in S, stepC n a u * stepC m b u =
      ∑ i ∈ Finset.range ((n + 1) ^ 2), ∑ j ∈ Finset.range ((m + 1) ^ 2),
        a i * b j * volume.real (blk n i ∩ blk m j ∩ S) := by
  have e : ∀ u, stepC n a u * stepC m b u = ∑ i ∈ Finset.range ((n + 1) ^ 2),
      ∑ j ∈ Finset.range ((m + 1) ^ 2), (blk n i ∩ blk m j).indicator (fun _ => a i * b j) u := by
    intro u
    rw [stepC, stepC, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : u ∈ blk n i <;> by_cases hj : u ∈ blk m j <;> simp [hi, hj, indicator]
  have hint : ∀ i j, Integrable ((blk n i ∩ blk m j).indicator (fun _ : ℝ => a i * b j))
      (volume.restrict S) := fun i j =>
    ((integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)).2
      (integrableOn_const ((measure_mono inter_subset_left).trans_lt (volume_blk_lt_top n i)).ne)).integrableOn
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : MeasurableSet (blk n i ∩ blk m j) := measurableSet_Ioc.inter measurableSet_Ioc
  rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm, inter_comm S]

section Pairing

variable [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

omit [IsProbabilityMeasure P] in
theorem IsSqMart.integrable_term (hX : IsSqMart 𝓗 P X (clockA τ)) {s t s' t' : ℝ≥0} {c d : Ω → ℝ}
    (hc : StronglyMeasurable[𝓗 s] c) (hd : StronglyMeasurable[𝓗 s'] d) {C D : ℝ}
    (hcC : ∀ ω, |c ω| ≤ C) (hdD : ∀ ω, |d ω| ≤ D) :
    Integrable (fun ω => c ω * (X t ω - X s ω) * (d ω * (X t' ω - X s' ω))) P :=
  (memLp_bdd_mul hc hcC ((hX.memLp t).sub (hX.memLp s))).integrable_mul
    (memLp_bdd_mul hd hdD ((hX.memLp t').sub (hX.memLp s')))

/-- **The pairing of two elementary sums** (possibly on different grids). -/
theorem IsSqMart.integral_elemSum_mul (hX : IsSqMart 𝓗 P X (clockA τ)) (hτ : Measurable τ)
    {n m : ℕ} {c d : ℕ → Ω → ℝ} (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i))
    (hd : ∀ j, StronglyMeasurable[𝓗 (gridT m j)] (d j)) {C D : ℝ} (hcC : ∀ i ω, |c i ω| ≤ C)
    (hdD : ∀ j ω, |d j ω| ≤ D) :
    ∫ ω, elemSum X n c ω * elemSum X m d ω ∂P =
      ∫ ω, ∑ i ∈ Finset.range ((n + 1) ^ 2), ∑ j ∈ Finset.range ((m + 1) ^ 2),
        c i ω * d j ω * volume.real (blk n i ∩ blk m j ∩ below τ ω) ∂P := by
  have hA : ∀ t, Integrable (clockA τ t) P := integrable_clockA hτ
  -- the overlap volume as a compensator increment
  have hvol : ∀ i j ω, volume.real (blk n i ∩ blk m j ∩ below τ ω) =
      clockA τ (max (max (gridT n i) (gridT m j)) (min (gridT n (i + 1)) (gridT m (j + 1)))) ω -
        clockA τ (max (gridT n i) (gridT m j)) ω := fun i j ω => by
    rw [clockA_overlap]; rfl
  have hterm : ∀ i j, Integrable (fun ω => c i ω * d j ω *
      volume.real (blk n i ∩ blk m j ∩ below τ ω)) P := fun i j => by
    simp_rw [hvol]
    refine ((hA _).sub (hA _)).bdd_mul (c := C * D)
      (((hc i).mono (𝓗.le _)).mul ((hd j).mono (𝓗.le _))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hcC i ω) (hdD j ω) (abs_nonneg _) ((abs_nonneg _).trans (hcC i ω))
  simp_rw [elemSum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hX.integrable_term (hc i) (hd j) (hcC i) (hdD j),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hX.integrable_term (hc i) (hd j) (hcC i) (hdD j),
    integral_finsetSum _ fun j _ => hterm i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ ω, c i ω * (X (gridT n (i + 1)) ω - X (gridT n i) ω) *
      (d j ω * (X (gridT m (j + 1)) ω - X (gridT m j) ω)) =
      c i ω * d j ω * (X (gridT n (i + 1)) ω - X (gridT n i) ω) *
        (X (gridT m (j + 1)) ω - X (gridT m j) ω) := fun ω => by ring
  simp_rw [e, hvol]
  exact hX.integral_pair hA (gridT_mono n (Nat.le_succ i)) (gridT_mono m (Nat.le_succ j))
    (hc i) (hd j) (hcC i) (hdD j)

/-- The pairing as an integral of the product of the step functions before `τ`. -/
theorem IsSqMart.integral_elemSum_mul_eq (hX : IsSqMart 𝓗 P X (clockA τ)) (hτ : Measurable τ)
    {n m : ℕ} {c d : ℕ → Ω → ℝ} (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i))
    (hd : ∀ j, StronglyMeasurable[𝓗 (gridT m j)] (d j)) {C D : ℝ} (hcC : ∀ i ω, |c i ω| ≤ C)
    (hdD : ∀ j ω, |d j ω| ≤ D) :
    ∫ ω, elemSum X n c ω * elemSum X m d ω ∂P =
      ∫ ω, (∫ u in below τ ω, stepC n (fun i => c i ω) u * stepC m (fun j => d j ω) u) ∂P := by
  rw [hX.integral_elemSum_mul hτ hc hd hcC hdD]
  congr 1 with ω
  rw [setIntegral_stepC_mul _ (measurableSet_below τ ω)]

end Pairing

end IGBlueprint.Lib.N2_2Ito
