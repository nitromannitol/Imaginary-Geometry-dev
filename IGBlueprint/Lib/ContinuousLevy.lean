import IGBlueprint.Lib.MathlibAll
import MathFin.Probability.Brownian.LevyCharacterization

/-!
# A continuous process with stationary independent increments is a Brownian motion with drift

`continuous_levy_gaussian`: if `Y : ℝ≥0 → Ω → ℝ` has continuous paths, `Y 0 = 0`, independent
increments and stationary increments, then `Y t` has law `N(m t, v t)` for some `m` and `v ≥ 0`.

Route (textbook):
1. Hoffmann-Jørgensen's inequality on a chain of times (`hj`):
   `P(max |S| > 4a) ≤ P(max |S| > a)² + P(max |ΔS| > a)`.
2. On dyadic grids of `[0, T]` the largest step goes to zero by uniform continuity, so the tail
   `p(a)` of the dyadic supremum satisfies `p(4a) ≤ p(a)²`. Hence the supremum is in `L²`
   (`exists_sup_memLp`).
3. Mean and variance are additive and continuous in `t` (dominated convergence), hence linear.
4. Increments are independent of the natural filtration (dyadic approximation of the past), so
   `Y t - m t` and `(Y t - m t)² - v t` are martingales, and Lévy's characterization
   (`MathFin.LevyCharacterization.isBrownianReal_of_localMartingale`) identifies the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ContinuousLevy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Increments along a chain of times -/

/-- The `i`-th increment of `Y` along the times `c`. -/
def incr (Y : ℝ≥0 → Ω → ℝ) (c : ℕ → ℝ≥0) (i : ℕ) (ω : Ω) : ℝ := Y (c (i + 1)) ω - Y (c i) ω

/-- The σ-algebra of the increments with index in `S`. -/
def mI (Y : ℝ≥0 → Ω → ℝ) (c : ℕ → ℝ≥0) (S : Set ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (incr Y c i) inferInstance

section Chain

variable {Y : ℝ≥0 → Ω → ℝ} {c : ℕ → ℝ≥0}

lemma measurable_incr (hm : ∀ t, Measurable (Y t)) (i : ℕ) : Measurable (incr Y c i) :=
  (hm _).sub (hm _)

lemma mI_le (hm : ∀ t, Measurable (Y t)) (S : Set ℕ) : mI Y c S ≤ mΩ :=
  iSup₂_le fun i _ => (measurable_incr hm i).comap_le

lemma indep_mI (hm : ∀ t, Measurable (Y t)) (hX : HasIndepIncrements Y P) (hc : Monotone c)
    {S T : Set ℕ} (hST : Disjoint S T) : Indep (mI Y c S) (mI Y c T) P :=
  indep_iSup_of_disjoint (fun i => (measurable_incr hm i).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 (hX.nat hc)) hST

lemma measurable_incr_mI {S : Set ℕ} {i : ℕ} (hi : i ∈ S) :
    Measurable[mI Y c S] (incr Y c i) :=
  Measurable.of_comap_le
    (le_iSup₂ (f := fun i (_ : i ∈ S) => MeasurableSpace.comap (incr Y c i) inferInstance) i hi)

lemma sum_incr (h0 : ∀ ω, Y (c 0) ω = 0) (j : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range j, incr Y c i ω = Y (c j) ω := by
  simp only [incr]
  rw [Finset.sum_range_sub (fun i => Y (c i) ω), h0, sub_zero]

lemma sum_incr_Ico {k j : ℕ} (hkj : k ≤ j) (ω : Ω) :
    ∑ i ∈ Finset.Ico k j, incr Y c i ω = Y (c j) ω - Y (c k) ω := by
  simp only [incr]
  rw [Finset.sum_Ico_eq_sub _ hkj, Finset.sum_range_sub (fun i => Y (c i) ω),
    Finset.sum_range_sub (fun i => Y (c i) ω)]
  ring

lemma measurable_point_mI (h0 : ∀ ω, Y (c 0) ω = 0) {S : Set ℕ} {j : ℕ}
    (hj : ∀ i < j, i ∈ S) : Measurable[mI Y c S] (Y (c j)) := by
  have : Measurable[mI Y c S] (fun ω => ∑ i ∈ Finset.range j, incr Y c i ω) :=
    Finset.measurable_sum _ fun i hi => measurable_incr_mI (hj i (Finset.mem_range.1 hi))
  simpa only [sum_incr h0] using this

lemma measurable_diff_mI {S : Set ℕ} {k j : ℕ} (hkj : k ≤ j)
    (hj : ∀ i, k ≤ i → i < j → i ∈ S) :
    Measurable[mI Y c S] (fun ω => Y (c j) ω - Y (c k) ω) := by
  have : Measurable[mI Y c S] (fun ω => ∑ i ∈ Finset.Ico k j, incr Y c i ω) :=
    Finset.measurable_sum _ fun i hi => measurable_incr_mI
      (by obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi; exact hj i h1 h2)
  simpa only [sum_incr_Ico hkj] using this

/-- The chain reaches level `a` before step `N`. -/
def exc (Y : ℝ≥0 → Ω → ℝ) (c : ℕ → ℝ≥0) (N : ℕ) (a : ℝ) : Set Ω :=
  ⋃ j ∈ Finset.range (N + 1), {ω | a < |Y (c j) ω|}

/-- Some step before `N` exceeds `a`. -/
def bigStep (Y : ℝ≥0 → Ω → ℝ) (c : ℕ → ℝ≥0) (N : ℕ) (a : ℝ) : Set Ω :=
  ⋃ i ∈ Finset.range N, {ω | a < |incr Y c i ω|}

lemma measurableSet_exc (hm : ∀ t, Measurable (Y t)) (N : ℕ) (a : ℝ) :
    MeasurableSet (exc Y c N a) :=
  Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm _))

lemma measurableSet_bigStep (hm : ∀ t, Measurable (Y t)) (N : ℕ) (a : ℝ) :
    MeasurableSet (bigStep Y c N a) :=
  Finset.measurableSet_biUnion _ fun i _ =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_incr hm i))

/-- **Hoffmann-Jørgensen's inequality** for a chain of `N` steps started at zero. -/
theorem hj [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t)) (hX : HasIndepIncrements Y P)
    (hc : Monotone c) (h0 : ∀ ω, Y (c 0) ω = 0) (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    P (exc Y c N (4 * a)) ≤ P (exc Y c N a) ^ 2 + P (bigStep Y c N a) := by
  classical
  set E := exc Y c N a
  set X := bigStep Y c N a
  let A : ℕ → Set Ω := fun k =>
    {ω | a < |Y (c k) ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |Y (c j) ω| ≤ a}
  let B : ℕ → Set Ω := fun k =>
    ⋃ j ∈ Finset.Ioc k N, {ω | 2 * a < |Y (c j) ω - Y (c k) ω|}
  have hA : ∀ k, MeasurableSet[mI Y c (Iio k)] (A k) := fun k =>
    (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_point_mI h0 fun i hi => hi))).inter
      (Finset.measurableSet_biInter _ fun j hj => measurableSet_le
        (continuous_abs.measurable.comp (measurable_point_mI h0 fun i hi =>
          (lt_trans hi (Finset.mem_range.1 hj) : i < k))) measurable_const)
  have hB : ∀ k, MeasurableSet[mI Y c (Ici k)] (B k) := fun k =>
    Finset.measurableSet_biUnion _ fun j hj => measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        (measurable_diff_mI (Finset.mem_Ioc.1 hj).1.le fun i hi _ => (hi : k ≤ i)))
  have hAB : ∀ k, P (A k ∩ B k) = P (A k) * P (B k) := fun k =>
    (Indep_iff _ _ _).1
      (indep_mI hm hX hc (Set.disjoint_left.2 (by
        intro i h1 h2
        exact absurd (show i < k from h1) (not_lt.2 (show k ≤ i from h2))))) _ _ (hA k) (hB k)
  have hBE : ∀ k ≤ N, B k ⊆ E := by
    intro k hk ω hω
    simp only [B, Set.mem_iUnion, Finset.mem_Ioc, Set.mem_setOf_eq, exists_prop] at hω
    obtain ⟨j, ⟨_, hjN⟩, hj⟩ := hω
    simp only [E, exc, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop]
    by_contra hne
    push_neg at hne
    have h1 := hne j (by omega)
    have h2 := hne k (by omega)
    have := abs_sub (Y (c j) ω) (Y (c k) ω)
    linarith
  have hdisj : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint A := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [A, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at h1 h2
    rcases lt_or_gt_of_ne hkl with h | h
    · exact absurd h1.1 (not_lt.2 (h2.2 k h))
    · exact absurd h2.1 (not_lt.2 (h1.2 l h))
  have hsumA : ∑ k ∈ Finset.range (N + 1), P (A k) ≤ P E := by
    rw [← measure_biUnion_finset hdisj fun k _ => mI_le hm _ _ (hA k)]
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_iUnion, exists_prop] at hω
    obtain ⟨k, hk, hω⟩ := hω
    simp only [E, exc, Set.mem_iUnion, exists_prop]
    exact ⟨k, hk, hω.1⟩
  have hcover : exc Y c N (4 * a) ⊆ X ∪ ⋃ k ∈ Finset.range (N + 1), (A k ∩ B k) := by
    intro ω hω
    simp only [exc, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop] at hω
    obtain ⟨j, hjN, hj⟩ := hω
    by_cases hx : ω ∈ X
    · exact Or.inl hx
    right
    have hex : ∃ k, a < |Y (c k) ω| := ⟨j, by linarith⟩
    obtain ⟨k, hk, hkmin⟩ : ∃ k, a < |Y (c k) ω| ∧ ∀ i < k, ¬ a < |Y (c i) ω| :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
    have hkj : k ≤ j := by
      by_contra h
      exact hkmin j (by omega) (by linarith)
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [h0, abs_zero] at hk
      linarith
    have hstep : Y (c k) ω = Y (c (k - 1)) ω + incr Y c (k - 1) ω := by
      simp only [incr, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      ring
    have h1 : |Y (c (k - 1)) ω| ≤ a := le_of_not_gt (hkmin _ (by omega))
    have h2 : |incr Y c (k - 1) ω| ≤ a := by
      by_contra h
      refine hx ?_
      simp only [X, bigStep, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop]
      exact ⟨k - 1, by omega, lt_of_not_ge h⟩
    have hk2 : |Y (c k) ω| ≤ 2 * a := by
      rw [hstep]
      linarith [abs_add_le (Y (c (k - 1)) ω) (incr Y c (k - 1) ω)]
    have hkj' : k < j := by
      refine lt_of_le_of_ne hkj fun h => ?_
      rw [← h] at hj
      linarith
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨k, Finset.mem_range.2 (by omega), ⟨hk, ?_⟩, ?_⟩
    · simp only [Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq]
      exact fun i hi => le_of_not_gt (hkmin i hi)
    · simp only [B, Set.mem_iUnion, Finset.mem_Ioc, Set.mem_setOf_eq, exists_prop]
      refine ⟨j, ⟨hkj', by omega⟩, ?_⟩
      have := abs_sub_abs_le_abs_sub (Y (c j) ω) (Y (c k) ω)
      linarith
  calc P (exc Y c N (4 * a))
      ≤ P (X ∪ ⋃ k ∈ Finset.range (N + 1), (A k ∩ B k)) := measure_mono hcover
    _ ≤ P X + P (⋃ k ∈ Finset.range (N + 1), (A k ∩ B k)) := measure_union_le _ _
    _ ≤ P X + ∑ k ∈ Finset.range (N + 1), P (A k ∩ B k) := by
        gcongr
        exact measure_biUnion_finset_le _ _
    _ = P X + ∑ k ∈ Finset.range (N + 1), P (A k) * P (B k) := by
        rw [Finset.sum_congr rfl fun k _ => hAB k]
    _ ≤ P X + ∑ k ∈ Finset.range (N + 1), P (A k) * P E := by
        gcongr with k hk
        exact hBE k (by have := Finset.mem_range.1 hk; omega)
    _ = P X + (∑ k ∈ Finset.range (N + 1), P (A k)) * P E := by rw [Finset.sum_mul]
    _ ≤ P X + P E * P E := by gcongr
    _ = P E ^ 2 + P X := by rw [sq, add_comm]

end Chain

/-! ### Dyadic grids -/

/-- The dyadic grid of mesh `T / 2 ^ n`. -/
def grid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := i * T / 2 ^ n

lemma grid_mono (T : ℝ≥0) (n : ℕ) : Monotone (grid T n) := fun i j h => by
  unfold grid
  gcongr

lemma grid_zero (T : ℝ≥0) (n : ℕ) : grid T n 0 = 0 := by simp [grid]

lemma grid_two_mul (T : ℝ≥0) (n i : ℕ) : grid T (n + 1) (2 * i) = grid T n i := by
  unfold grid
  rw [pow_succ]
  push_cast
  rw [mul_comm (2 : ℝ≥0) (i : ℝ≥0), mul_assoc, mul_comm (2 : ℝ≥0) T, ← mul_assoc,
    mul_div_mul_right _ _ (two_ne_zero)]

lemma grid_le (T : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) : grid T n j ≤ T := by
  unfold grid
  rw [div_le_iff₀ (pow_pos two_pos n)]
  calc (j : ℝ≥0) * T ≤ (2 : ℝ≥0) ^ n * T := by gcongr; exact_mod_cast hj
    _ = T * 2 ^ n := mul_comm _ _

lemma grid_top (T : ℝ≥0) (n : ℕ) : grid T n (2 ^ n) = T := by
  unfold grid
  push_cast
  exact mul_div_cancel_left₀ T (pow_ne_zero n two_ne_zero)

lemma grid_step (T : ℝ≥0) (n i : ℕ) :
    ((grid T n (i + 1) : ℝ≥0) : ℝ) - grid T n i = ((T / 2 ^ n : ℝ≥0) : ℝ) := by
  unfold grid
  push_cast
  ring

lemma mesh_tendsto (T : ℝ≥0) : Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) := by
  have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_lt_one_of_one_lt₀ (one_lt_two : (1 : ℝ≥0) < 2))).const_mul T
  simpa [div_eq_mul_inv, inv_pow] using this

/-- Every point of `[0, T]` is a limit of dyadic grid points. -/
lemma exists_grid_approx (T t : ℝ≥0) (ht : t ≤ T) :
    ∃ j : ℕ → ℕ, (∀ n, j n ≤ 2 ^ n) ∧ Tendsto (fun n => grid T n (j n)) atTop (𝓝 t) := by
  rcases eq_or_ne T 0 with rfl | hT
  · refine ⟨fun _ => 0, fun n => Nat.zero_le _, ?_⟩
    have : t = 0 := le_antisymm ht (by positivity)
    subst this
    simp [grid_zero]
  refine ⟨fun n => ⌊t * 2 ^ n / T⌋₊, fun n => ?_, ?_⟩
  · refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).2 ?_)
    have h1 : t * 2 ^ n / T ≤ 2 ^ n :=
      calc t * 2 ^ n / T ≤ T * 2 ^ n / T := by gcongr
        _ = 2 ^ n := mul_div_cancel_left₀ _ hT
    push_cast
    exact h1.trans_lt (lt_add_one _)
  · have hup : ∀ n, grid T n ⌊t * 2 ^ n / T⌋₊ ≤ t := fun n => by
      unfold grid
      rw [div_le_iff₀ (pow_pos two_pos n)]
      calc (⌊t * 2 ^ n / T⌋₊ : ℝ≥0) * T ≤ t * 2 ^ n / T * T := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = t * 2 ^ n := div_mul_cancel₀ _ hT
    have hlow : ∀ n, t - T / 2 ^ n ≤ grid T n ⌊t * 2 ^ n / T⌋₊ := fun n => by
      rw [tsub_le_iff_right]
      unfold grid
      rw [← add_div, le_div_iff₀ (pow_pos two_pos n)]
      have h2 := Nat.lt_floor_add_one (t * 2 ^ n / T)
      calc t * 2 ^ n = t * 2 ^ n / T * T := (div_mul_cancel₀ _ hT).symm
        _ ≤ ((⌊t * 2 ^ n / T⌋₊ : ℝ≥0) + 1) * T := by gcongr
        _ = _ := by ring
    have hlim : Tendsto (fun n : ℕ => t - T / 2 ^ n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub (mesh_tendsto T)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

section Grid

variable {Y : ℝ≥0 → Ω → ℝ}

lemma exc_grid_mono (T : ℝ≥0) (a : ℝ) :
    Monotone (fun n => exc Y (grid T n) (2 ^ n) a) := by
  refine monotone_nat_of_le_succ fun n ω hω => ?_
  simp only [exc, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop] at hω ⊢
  obtain ⟨j, hj, h⟩ := hω
  refine ⟨2 * j, by rw [pow_succ]; omega, ?_⟩
  rwa [grid_two_mul]

lemma bigStep_tendsto [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t))
    (hc : ∀ ω, Continuous fun t => Y t ω) (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => P (bigStep Y (grid T n) (2 ^ n) a)) atTop (𝓝 0) := by
  have h := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := (∅ : Set Ω)) (L := atTop)
    P (fun n => measurableSet_bigStep hm (c := grid T n) (2 ^ n) a) ?_
  · simpa using h
  intro ω
  have hu := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).uniformContinuousOn_of_continuous
    (hc ω).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδ'⟩ := hu a ha
  have hmesh : Tendsto (fun n : ℕ => ((T / 2 ^ n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_coe.2 (mesh_tendsto T))
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn
  simp only [bigStep, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro i hi
  have hd : dist (grid T n (i + 1)) (grid T n i) < δ := by
    rw [NNReal.dist_eq, grid_step, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact hn
  have := hδ' _ ⟨by positivity, grid_le T n (by omega)⟩ _ ⟨by positivity, grid_le T n (by omega)⟩ hd
  rw [Real.dist_eq] at this
  exact this.le

/-- In the limit over dyadic grids, `p(4a) ≤ p(a)²`. -/
theorem tail_sq [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t))
    (hX : HasIndepIncrements Y P) (hc : ∀ ω, Continuous fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0)
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    P (⋃ n, exc Y (grid T n) (2 ^ n) (4 * a)) ≤ P (⋃ n, exc Y (grid T n) (2 ^ n) a) ^ 2 := by
  have h1 := tendsto_measure_iUnion_atTop (μ := P) (exc_grid_mono (Y := Y) T (4 * a))
  have h2 := tendsto_measure_iUnion_atTop (μ := P) (exc_grid_mono (Y := Y) T a)
  have h4 := (((ENNReal.continuous_pow 2).tendsto _).comp h2).add (bigStep_tendsto (P := P) hm hc T ha)
  rw [add_zero] at h4
  exact le_of_tendsto_of_tendsto' h1 h4 fun n =>
    hj hm hX (grid_mono T n) (fun ω => by rw [grid_zero, h0]) (2 ^ n) ha.le

/-- The supremum of `|Y|` over the dyadic points of `[0, T]`. -/
def dsup (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ j : Fin (2 ^ n + 1), ENNReal.ofReal |Y (grid T n j) ω|

lemma measurable_dsup (hm : ∀ t, Measurable (Y t)) (T : ℝ≥0) : Measurable (dsup Y T) :=
  Measurable.iSup fun _ => Measurable.iSup fun _ =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hm _))

lemma dsup_gt (T : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    {ω | ENNReal.ofReal a < dsup Y T ω} = ⋃ n, exc Y (grid T n) (2 ^ n) a := by
  ext ω
  simp only [dsup, lt_iSup_iff, Set.mem_setOf_eq, Set.mem_iUnion, exc, Finset.mem_range,
    exists_prop, ENNReal.ofReal_lt_ofReal_iff']
  constructor
  · rintro ⟨n, j, h, _⟩
    exact ⟨n, j, j.2, h⟩
  · rintro ⟨n, j, hj, h⟩
    exact ⟨n, ⟨j, hj⟩, h, lt_of_le_of_lt ha h⟩

lemma dsup_lt_top (hc : ∀ ω, Continuous fun t => Y t ω) (T : ℝ≥0) (ω : Ω) :
    dsup Y T ω < ∞ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn
    (hc ω).continuousOn
  refine lt_of_le_of_lt (b := ENNReal.ofReal C)
    (iSup₂_le fun n j => ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
  have := hC _ ⟨by positivity, grid_le T n (Nat.le_of_lt_succ j.2)⟩
  rwa [Real.norm_eq_abs] at this

lemma le_dsup (hc : ∀ ω, Continuous fun t => Y t ω) {T t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ENNReal.ofReal |Y t ω| ≤ dsup Y T ω := by
  obtain ⟨j, hj, hlim⟩ := exists_grid_approx T t ht
  have h1 : Tendsto (fun n => ENNReal.ofReal |Y (grid T n (j n)) ω|) atTop
      (𝓝 (ENNReal.ofReal |Y t ω|)) :=
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp (hc ω))).continuousAt.tendsto.comp hlim
  refine le_of_tendsto' h1 fun n => ?_
  exact le_iSup₂_of_le (f := fun n (j : Fin (2 ^ n + 1)) =>
    ENNReal.ofReal |Y (grid T n j) ω|) n ⟨j n, Nat.lt_succ_of_le (hj n)⟩ le_rfl

/-- The dyadic supremum has a finite second moment. -/
theorem lintegral_dsup_sq_lt_top [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t))
    (hX : HasIndepIncrements Y P) (hc : ∀ ω, Continuous fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0)
    (T : ℝ≥0) : ∫⁻ ω, dsup Y T ω ^ 2 ∂P < ∞ := by
  classical
  set G := dsup Y T with hG
  have hGm : Measurable G := measurable_dsup hm T
  let p : ℝ≥0∞ → ℝ≥0∞ := fun x => P {ω | x < G ω}
  have hp4 : ∀ x : ℝ≥0∞, 0 < x → x ≠ ∞ → p (4 * x) ≤ p x ^ 2 := by
    intro x hx hxt
    have hx' : 0 < x.toReal := ENNReal.toReal_pos hx.ne' hxt
    have e1 : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hxt).symm
    have e2 : 4 * x = ENNReal.ofReal (4 * x.toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← e1]
    simp only [p]
    rw [e2, e1, ENNReal.toReal_ofReal hx'.le, dsup_gt T (by positivity), dsup_gt T hx'.le]
    exact tail_sq hm hX hc h0 T hx'
  have hp0 : Tendsto (fun n : ℕ => p n) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {ω | (n : ℝ≥0∞) < G ω})
      (fun n => (measurableSet_lt measurable_const hGm).nullMeasurableSet)
      (fun n m hnm ω (hω : (m : ℝ≥0∞) < G ω) =>
        show (n : ℝ≥0∞) < G ω from lt_of_le_of_lt (by exact_mod_cast hnm) hω)
      ⟨0, measure_ne_top _ _⟩
    have he : (⋂ n : ℕ, {ω | (n : ℝ≥0∞) < G ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (dsup_lt_top hc T ω).ne
      exact ⟨n, hn.le⟩
    rw [he, measure_empty] at h
    exact h
  set ε : ℝ≥0∞ := 32⁻¹
  have hε : 0 < ε := ENNReal.inv_pos.2 (by norm_num)
  have hε1 : ε ≤ 1 := ENNReal.inv_le_one.2 (by norm_num)
  have h16 : 16 * ε < 1 := by
    simp only [ε, ← div_eq_mul_inv]
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨n₀, hn₀, hn₀1⟩ := ((hp0.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop 1)).exists
  set b : ℕ → ℝ≥0∞ := fun k => 4 ^ k * (n₀ : ℝ≥0∞)
  have hb0 : ∀ k, 0 < b k := fun k =>
    ENNReal.mul_pos (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (by omega : n₀ ≠ 0))
  have hbt : ∀ k, b k ≠ ∞ := fun k => ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.natCast_ne_top _)
  have hpow : ∀ k : ℕ, p (b k) ≤ ε ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simpa [b] using hn₀.le
    | succ k ih =>
      calc p (b (k + 1)) = p (4 * b k) := by simp only [b]; rw [pow_succ]; ring_nf
        _ ≤ p (b k) ^ 2 := hp4 _ (hb0 k) (hbt k)
        _ ≤ (ε ^ (2 ^ k)) ^ 2 := by gcongr
        _ = ε ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
  have hpow' : ∀ k : ℕ, p (b k) ≤ ε ^ (k + 1) := fun k =>
    (hpow k).trans (pow_le_pow_right_of_le_one' hε1 (Nat.lt_two_pow_self))
  have hS : ∀ k, MeasurableSet {ω | b k < G ω} := fun k => measurableSet_lt measurable_const hGm
  have hpt : ∀ ω, G ω ^ 2 ≤ b 0 ^ 2 +
      ∑' k, {ω | b k < G ω}.indicator (fun _ => b (k + 1) ^ 2) ω := by
    intro ω
    by_cases h : G ω ≤ b 0
    · calc G ω ^ 2 ≤ b 0 ^ 2 := by gcongr
        _ ≤ _ := le_self_add
    push_neg at h
    have hex : ∃ K, G ω ≤ b K := by
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (dsup_lt_top hc T ω).ne
      refine ⟨n, hn.le.trans ?_⟩
      calc (n : ℝ≥0∞) ≤ 4 ^ n := by
            exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
        _ = 4 ^ n * 1 := (mul_one _).symm
        _ ≤ b n := by
            show (4 : ℝ≥0∞) ^ n * 1 ≤ 4 ^ n * (n₀ : ℝ≥0∞)
            gcongr
            exact_mod_cast hn₀1
    have hK0 : Nat.find hex ≠ 0 := by
      intro h0'
      have := Nat.find_spec hex
      rw [h0'] at this
      exact absurd h (not_lt.2 this)
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hK0
    have hle : G ω ≤ b (K + 1) := by
      have := Nat.find_spec hex
      rwa [hK] at this
    have hlt : b K < G ω := lt_of_not_ge (Nat.find_min hex (by omega))
    calc G ω ^ 2 ≤ b (K + 1) ^ 2 := by gcongr
      _ = {ω | b K < G ω}.indicator (fun _ => b (K + 1) ^ 2) ω := by
          rw [Set.indicator_of_mem (by exact hlt)]
      _ ≤ ∑' k, {ω | b k < G ω}.indicator (fun _ => b (k + 1) ^ 2) ω :=
          ENNReal.le_tsum (f := fun k => {ω | b k < G ω}.indicator (fun _ => b (k + 1) ^ 2) ω) K
      _ ≤ _ := le_add_self
  have hterm : ∀ k, b (k + 1) ^ 2 * p (b k) ≤ 16 * (n₀ : ℝ≥0∞) ^ 2 * (16 * ε) ^ k := by
    intro k
    calc b (k + 1) ^ 2 * p (b k) ≤ b (k + 1) ^ 2 * ε ^ (k + 1) := by gcongr; exact hpow' k
      _ = 16 * (n₀ : ℝ≥0∞) ^ 2 * (16 * ε) ^ k * ε := by
          simp only [b]
          rw [mul_pow, ← pow_mul, mul_pow, pow_succ ε]
          have : (4 : ℝ≥0∞) ^ ((k + 1) * 2) = 16 * 16 ^ k := by
            rw [mul_comm, pow_mul]; norm_num; ring
          rw [this]
          ring
      _ ≤ 16 * (n₀ : ℝ≥0∞) ^ 2 * (16 * ε) ^ k * 1 := by gcongr
      _ = _ := mul_one _
  calc ∫⁻ ω, G ω ^ 2 ∂P
      ≤ ∫⁻ ω, (b 0 ^ 2 + ∑' k, {ω | b k < G ω}.indicator (fun _ => b (k + 1) ^ 2) ω) ∂P :=
        lintegral_mono hpt
    _ = b 0 ^ 2 + ∑' k, b (k + 1) ^ 2 * p (b k) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun k => (measurable_const.indicator (hS k)).aemeasurable]
        congr 1
        exact tsum_congr fun k => lintegral_indicator_const (hS k) _
    _ ≤ b 0 ^ 2 + ∑' k, 16 * (n₀ : ℝ≥0∞) ^ 2 * (16 * ε) ^ k :=
        add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => hterm k)
    _ < ∞ := by
        rw [ENNReal.tsum_mul_left]
        refine ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top (hbt 0).lt_top, ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)))
          (tsum_geometric_lt_top.2 h16)⟩

/-- **The supremum on `[0, T]` is in `L²`.** -/
theorem exists_sup_memLp [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t))
    (hX : HasIndepIncrements Y P) (hc : ∀ ω, Continuous fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0)
    (T : ℝ≥0) : ∃ G : Ω → ℝ, Measurable G ∧ MemLp G 2 P ∧ ∀ t ≤ T, ∀ ω, |Y t ω| ≤ G ω := by
  refine ⟨fun ω => (dsup Y T ω).toReal, (measurable_dsup hm T).ennreal_toReal, ?_, ?_⟩
  · refine (memLp_two_iff_integrable_sq
      (measurable_dsup hm T).ennreal_toReal.aestronglyMeasurable).2 ?_
    simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top
      ((measurable_dsup hm T).pow_const 2).aemeasurable
      (lintegral_dsup_sq_lt_top hm hX hc h0 T).ne
  · intro t ht ω
    exact (ENNReal.ofReal_le_iff_le_toReal (dsup_lt_top hc T ω).ne).1 (le_dsup hc ht ω)

end Grid

/-! ### Mean and variance -/

/-- A continuous additive function on `ℝ≥0` is linear. -/
lemma additive_linear (f : ℝ≥0 → ℝ) (hadd : ∀ s t, f (s + t) = f s + f t) (hf : Continuous f)
    (t : ℝ≥0) : f t = t * f 1 := by
  have h0 : f 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linarith
  have hn : ∀ (n : ℕ) (x : ℝ≥0), f (n * x) = n * f x := by
    intro n x
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd, ih]
      push_cast
      ring
  have hq : ∀ k n : ℕ, 0 < n → f (Real.toNNReal ((k : ℝ) / n)) = (k : ℝ) / n * f 1 := by
    intro k n hn0
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hx : (n : ℝ≥0) * Real.toNNReal ((k : ℝ) / n) = (k : ℝ≥0) * 1 := by
      apply NNReal.eq
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      field_simp
    have := hn n (Real.toNNReal ((k : ℝ) / n))
    rw [hx, hn k 1] at this
    calc f (Real.toNNReal ((k : ℝ) / n)) = (n * f (Real.toNNReal ((k : ℝ) / n))) / n := by
          field_simp
      _ = k * f 1 / n := by rw [← this]
      _ = (k : ℝ) / n * f 1 := by ring
  have hs : Tendsto (fun n : ℕ => (⌊(t : ℝ) * n⌋₊ : ℝ) / n) atTop (𝓝 (t : ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => f (Real.toNNReal ((⌊(t : ℝ) * n⌋₊ : ℝ) / n))) atTop
      (𝓝 (f t)) := by
    have h' := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hs
    rw [Real.toNNReal_coe] at h'
    exact (hf.tendsto t).comp h'
  have h2 : Tendsto (fun n : ℕ => f (Real.toNNReal ((⌊(t : ℝ) * n⌋₊ : ℝ) / n))) atTop
      (𝓝 ((t : ℝ) * f 1)) := by
    refine (hs.mul_const (f 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hq _ n hn).symm
  exact tendsto_nhds_unique h1 h2

/-- Dominated convergence along the time parameter. -/
lemma continuous_integral_of_bound (F : ℝ≥0 → Ω → ℝ)
    (hF : ∀ t, AEStronglyMeasurable (F t) P) (hcont : ∀ ω, Continuous fun t => F t ω)
    (hb : ∀ T : ℝ≥0, ∃ B : Ω → ℝ, Integrable B P ∧ ∀ t ≤ T, ∀ ω, |F t ω| ≤ B ω) :
    Continuous fun t => ∫ ω, F t ω ∂P := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨B, hB, hbB⟩ := hb (t₀ + 1)
  refine continuousAt_of_dominated (Eventually.of_forall hF) ?_ hB
    (ae_of_all _ fun ω => (hcont ω).continuousAt)
  filter_upwards [Iio_mem_nhds (lt_add_one t₀)] with t ht
  exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbB t (le_of_lt ht) ω

section Moments

variable {Y : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]

lemma memLp_two (hm : ∀ t, Measurable (Y t)) (hX : HasIndepIncrements Y P)
    (hc : ∀ ω, Continuous fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0) (t : ℝ≥0) :
    MemLp (Y t) 2 P := by
  obtain ⟨G, -, hG, hb⟩ := exists_sup_memLp hm hX hc h0 t
  refine hG.of_le (hm t).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hb t le_rfl ω).trans (le_abs_self _)

lemma integral_incr (hm : ∀ t, Measurable (Y t))
    (hstat : ∀ s t : ℝ≥0, P.map (fun ω => Y (s + t) ω - Y s ω) = P.map (Y t))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (s t : ℝ≥0) :
    ∫ ω, φ (Y (s + t) ω - Y s ω) ∂P = ∫ ω, φ (Y t ω) ∂P := by
  have hmeas : Measurable fun ω => Y (s + t) ω - Y s ω := (hm (s + t)).sub (hm s)
  have h1 := integral_map (μ := P) hmeas.aemeasurable (f := φ) hφ.aestronglyMeasurable
  have h2 := integral_map (μ := P) (hm t).aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [hstat] at h1
  exact h1.symm.trans h2

variable (hm : ∀ t, Measurable (Y t)) (hX : HasIndepIncrements Y P)
  (hc : ∀ ω, Continuous fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0)
  (hstat : ∀ s t : ℝ≥0, P.map (fun ω => Y (s + t) ω - Y s ω) = P.map (Y t))
include hm hX hc h0 hstat

lemma mean_linear (t : ℝ≥0) : ∫ ω, Y t ω ∂P = t * ∫ ω, Y 1 ω ∂P := by
  have hI : ∀ t, Integrable (Y t) P := fun t => (memLp_two hm hX hc h0 t).integrable one_le_two
  refine additive_linear (fun t => ∫ ω, Y t ω ∂P) (fun s t => ?_) ?_ t
  · have h := integral_incr hm hstat id measurable_id s t
    simp only [id] at h
    have hd : Integrable (fun ω => Y (s + t) ω - Y s ω) P := (hI (s + t)).sub (hI s)
    rw [← h, ← integral_add (hI s) hd]
    congr 1
    ext ω
    ring
  · refine continuous_integral_of_bound _ (fun t => (hm t).aestronglyMeasurable) hc fun T => ?_
    obtain ⟨G, _, hG, hb⟩ := exists_sup_memLp hm hX hc h0 T
    exact ⟨G, hG.integrable one_le_two, hb⟩

/-- The variance function. -/
def var (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) : ℝ :=
  ∫ ω, (Y t ω - t * ∫ ω, Y 1 ω ∂P) ^ 2 ∂P

lemma var_linear (t : ℝ≥0) : var Y P t = t * var Y P 1 := by
  set m := ∫ ω, Y 1 ω ∂P
  have hL : ∀ t : ℝ≥0, MemLp (fun ω => Y t ω - t * m) 2 P := fun t =>
    (memLp_two hm hX hc h0 t).sub (memLp_const _)
  have hI : ∀ t : ℝ≥0, Integrable (fun ω => Y t ω - t * m) P := fun t =>
    (hL t).integrable one_le_two
  have hI2 : ∀ t : ℝ≥0, Integrable (fun ω => (Y t ω - t * m) ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq (hI t).aestronglyMeasurable).1 (hL t)
  have hmean0 : ∀ t : ℝ≥0, ∫ ω, (Y t ω - t * m) ∂P = 0 := fun t => by
    rw [integral_sub ((memLp_two hm hX hc h0 t).integrable one_le_two) (integrable_const _),
      mean_linear hm hX hc h0 hstat t]
    simp [m]
  refine additive_linear (var Y P) (fun s t => ?_) ?_ t
  · -- `Y (s+t) - (s+t) m = a + b` with `a = Y s - s m`, `b = (Y (s+t) - Y s) - t m`
    have hind : IndepFun (fun ω => Y s ω - s * m) (fun ω => (Y (s + t) ω - Y s ω) - t * m) P := by
      have h := hX.indepFun_eval_sub (bot_le : (0 : ℝ≥0) ≤ s) (le_self_add : s ≤ s + t)
        (ae_of_all _ h0)
      exact h.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
    have hb : Integrable (fun ω => (Y (s + t) ω - Y s ω) - t * m) P :=
      (((memLp_two hm hX hc h0 _).sub (memLp_two hm hX hc h0 s)).sub
        (memLp_const _)).integrable one_le_two
    have hbL : MemLp (fun ω => (Y (s + t) ω - Y s ω) - t * m) 2 P :=
      ((memLp_two hm hX hc h0 _).sub (memLp_two hm hX hc h0 s)).sub (memLp_const _)
    have hb2 : Integrable (fun ω => ((Y (s + t) ω - Y s ω) - t * m) ^ 2) P :=
      (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).1 hbL
    have hab : Integrable (fun ω => (Y s ω - s * m) * ((Y (s + t) ω - Y s ω) - t * m)) P :=
      hind.integrable_mul (hI s) hb
    have hmul : ∫ ω, (Y s ω - s * m) * ((Y (s + t) ω - Y s ω) - t * m) ∂P = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral (hI s).aestronglyMeasurable
        hb.aestronglyMeasurable]
      simp only [hmean0 s, zero_mul]
    have hsq : ∫ ω, ((Y (s + t) ω - Y s ω) - t * m) ^ 2 ∂P = var Y P t :=
      integral_incr hm hstat (fun x => (x - t * m) ^ 2) (by fun_prop) s t
    have e : ∀ ω, (Y (s + t) ω - ((s + t : ℝ≥0) : ℝ) * m) ^ 2 = (Y s ω - s * m) ^ 2 +
        2 * ((Y s ω - s * m) * ((Y (s + t) ω - Y s ω) - t * m)) +
        ((Y (s + t) ω - Y s ω) - t * m) ^ 2 := fun ω => by
      push_cast
      ring
    show ∫ ω, (Y (s + t) ω - ((s + t : ℝ≥0) : ℝ) * m) ^ 2 ∂P = var Y P s + var Y P t
    simp_rw [e]
    have hA : Integrable (fun ω => (Y s ω - s * m) ^ 2 +
        2 * ((Y s ω - s * m) * ((Y (s + t) ω - Y s ω) - t * m))) P :=
      (hI2 s).add (hab.const_mul 2)
    rw [integral_add hA hb2, integral_add (hI2 s) (hab.const_mul 2), integral_const_mul, hmul,
      hsq, mul_zero, add_zero]
    rfl
  · refine continuous_integral_of_bound _ (fun t => ((hm t).sub_const _).pow_const 2
      |>.aestronglyMeasurable) (fun ω => ((hc ω).sub (NNReal.continuous_coe.mul
        continuous_const)).pow 2) fun T => ?_
    obtain ⟨G, _, hG, hb⟩ := exists_sup_memLp hm hX hc h0 T
    have hG2 : Integrable (fun ω => G ω ^ 2) P :=
      (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG
    refine ⟨fun ω => 2 * G ω ^ 2 + 2 * ((T : ℝ) * |m|) ^ 2,
      (hG2.const_mul 2).add (integrable_const _), fun t ht ω => ?_⟩
    have h1 : Y t ω ^ 2 ≤ G ω ^ 2 := by
      have := hb t ht ω
      nlinarith [abs_nonneg (Y t ω), sq_abs (Y t ω)]
    have h2 : ((t : ℝ) * m) ^ 2 ≤ ((T : ℝ) * |m|) ^ 2 := by
      have ht' : (t : ℝ) ≤ T := by exact_mod_cast ht
      have h3 : |(t : ℝ) * m| ≤ (T : ℝ) * |m| := by
        rw [abs_mul, abs_of_nonneg t.coe_nonneg]
        exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
      nlinarith [abs_nonneg ((t : ℝ) * m), sq_abs ((t : ℝ) * m)]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (Y t ω + (t : ℝ) * m)]

lemma var_nonneg : 0 ≤ var Y P 1 := integral_nonneg fun _ => sq_nonneg _

end Moments

/-! ### Independence from the past -/

section Filtration

variable {Y : ℝ≥0 → Ω → ℝ}

/-- The natural filtration of `Y`. -/
def filt (hm : ∀ t, Measurable (Y t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun t => Y t) fun t => (hm t).stronglyMeasurable

lemma stronglyAdapted_filt (hm : ∀ t, Measurable (Y t)) : StronglyAdapted (filt hm) Y :=
  Filtration.stronglyAdapted_natural _

/-- An increment after `s` is independent of the past at `s`. -/
lemma indep_filt [IsProbabilityMeasure P] (hm : ∀ t, Measurable (Y t))
    (hX : HasIndepIncrements Y P) (hc : ∀ ω, Continuous fun t => Y t ω) (h0 : ∀ ω, Y 0 ω = 0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance) (filt hm s) P := by
  classical
  let c : ℕ → ℕ → ℝ≥0 := fun n i => if i ≤ 2 ^ n then grid s n i else t
  have hc_mono : ∀ n, Monotone (c n) := by
    intro n i j hij
    simp only [c]
    split_ifs with hi hj hj
    · exact grid_mono s n hij
    · exact (grid_le s n hi).trans hst
    · omega
    · exact le_rfl
  have hc0 : ∀ n ω, Y (c n 0) ω = 0 := fun n ω => by simp [c, grid_zero, h0]
  let H : ℕ → MeasurableSpace Ω := fun n =>
    ⨆ j : Fin (2 ^ n + 1), MeasurableSpace.comap (Y (grid s n j)) inferInstance
  let D := MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance
  have hHI : ∀ n, H n ≤ mI Y (c n) (Iio (2 ^ n)) := by
    intro n
    refine iSup_le fun j => ?_
    have hj : (j : ℕ) ≤ 2 ^ n := Nat.le_of_lt_succ j.2
    have := measurable_point_mI (c := c n) (hc0 n) (S := Iio (2 ^ n)) (j := j)
      (fun i hi => (lt_of_lt_of_le hi hj : i < 2 ^ n))
    have hcj : c n j = grid s n j := if_pos hj
    rw [hcj] at this
    exact this.comap_le
  have hDI : ∀ n, D ≤ mI Y (c n) (Ici (2 ^ n)) := by
    intro n
    have h1 : c n (2 ^ n + 1) = t := if_neg (by omega)
    have h2 : c n (2 ^ n) = s := by
      simp only [c, if_pos le_rfl]
      exact grid_top s n
    have := measurable_incr_mI (Y := Y) (c := c n) (S := Ici (2 ^ n)) (i := 2 ^ n)
      (le_refl (2 ^ n) : 2 ^ n ≤ 2 ^ n)
    have e : incr Y (c n) (2 ^ n) = fun ω => Y t ω - Y s ω := by
      ext ω
      simp only [incr, h1, h2]
    rw [e] at this
    exact this.comap_le
  have hind : ∀ n, Indep (H n) D P := fun n =>
    indep_of_indep_of_le_right (indep_of_indep_of_le_left (indep_mI hm hX (hc_mono n)
      (Set.disjoint_left.2 (by
        intro i h1 h2
        exact absurd (show i < 2 ^ n from h1) (not_lt.2 (show 2 ^ n ≤ i from h2)))))
      (hHI n)) (hDI n)
  have hHle : ∀ n, H n ≤ mΩ := fun n => iSup_le fun j => (hm _).comap_le
  have hDle : D ≤ mΩ := ((hm t).sub (hm s)).comap_le
  have hmono : Monotone H := by
    refine monotone_nat_of_le_succ fun n => iSup_le fun j => ?_
    have e : grid s n j = grid s (n + 1) (2 * (j : ℕ)) := (grid_two_mul s n j).symm
    have hj : 2 * (j : ℕ) < 2 ^ (n + 1) + 1 := by
      have := j.2
      rw [pow_succ]
      omega
    calc MeasurableSpace.comap (Y (grid s n j)) inferInstance
        = MeasurableSpace.comap (Y (grid s (n + 1) ((⟨2 * (j : ℕ), hj⟩ : Fin _) : ℕ)))
            inferInstance := by rw [e]
      _ ≤ H (n + 1) := le_iSup (fun j : Fin (2 ^ (n + 1) + 1) =>
            MeasurableSpace.comap (Y (grid s (n + 1) j)) inferInstance) ⟨2 * (j : ℕ), hj⟩
  have hsup := indep_iSup_of_directed_le hind hHle hDle hmono.directed_le
  have hle : filt hm s ≤ ⨆ n, H n := by
    show (⨆ r ≤ s, MeasurableSpace.comap (Y r) inferInstance) ≤ _
    refine iSup₂_le fun r hr => ?_
    obtain ⟨j, hj, hlim⟩ := exists_grid_approx s r hr
    have hmeas : Measurable[⨆ n, H n] (Y r) := by
      refine @measurable_of_tendsto_metrizable Ω ℝ (⨆ n, H n) _ _ _ _
        (fun n => Y (grid s n (j n))) (Y r) (fun n => ?_)
        (tendsto_pi_nhds.2 fun ω => ((hc ω).tendsto r).comp hlim)
      exact Measurable.of_comap_le (le_trans (le_iSup (fun j : Fin (2 ^ n + 1) =>
        MeasurableSpace.comap (Y (grid s n j)) inferInstance)
        ⟨j n, Nat.lt_succ_of_le (hj n)⟩) (le_iSup H n))
    exact hmeas.comap_le
  exact (indep_of_indep_of_le_left hsup hle).symm

end Filtration

/-! ### Martingales and Lévy's characterization -/

/-- A process with centered increments of variance `t - s`, independent of the past, gives two
martingales. -/
lemma martingale_of_incr [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) (hL : ∀ t, MemLp (Z t) 2 P)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) (𝓕 s) P)
    (hmean : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ∂P = 0)
    (hvar : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P = t - s) :
    Martingale Z 𝓕 P ∧ Martingale (fun t ω => Z t ω ^ 2 - (t : ℝ)) 𝓕 P := by
  have hmZ : ∀ t, Measurable (Z t) := fun t => ((hZ t).mono (𝓕.le t)).measurable
  have hI : ∀ t, Integrable (Z t) P := fun t => (hL t).integrable one_le_two
  have hDL : ∀ s t, MemLp (fun ω => Z t ω - Z s ω) 2 P := fun s t => (hL t).sub (hL s)
  have hD : ∀ s t, Integrable (fun ω => Z t ω - Z s ω) P := fun s t =>
    (hDL s t).integrable one_le_two
  have hcI : ∀ s t, s ≤ t → ∀ φ : ℝ → ℝ, Measurable φ →
      P[fun ω => φ (Z t ω - Z s ω) | 𝓕 s] =ᵐ[P] fun _ => ∫ ω, φ (Z t ω - Z s ω) ∂P :=
    fun s t hst φ hφ => condExp_indep_eq ((hmZ t).sub (hmZ s)).comap_le (𝓕.le s)
      ((hφ.comp (comap_measurable _)).stronglyMeasurable) (hind s t hst)
  refine ⟨⟨hZ, fun s t hst => ?_⟩, ⟨fun t => ((hZ t).pow 2).sub stronglyMeasurable_const,
    fun s t hst => ?_⟩⟩
  · have e : Z t = Z s + fun ω => Z t ω - Z s ω := by
      ext ω
      simp
    rw [e]
    have h2 : P[fun ω => Z t ω - Z s ω | 𝓕 s] =ᵐ[P] fun _ => ∫ ω, (Z t ω - Z s ω) ∂P :=
      hcI s t hst (fun x => x) measurable_id
    filter_upwards [condExp_add (hI s) (hD s t) (𝓕 s), h2] with ω h1 h2
    rw [h1, Pi.add_apply, h2, condExp_of_stronglyMeasurable (𝓕.le s) (hZ s) (hI s)]
    simp [hmean s t hst]
  · show P[fun ω => Z t ω ^ 2 - (t : ℝ) | 𝓕 s] =ᵐ[P] fun ω => Z s ω ^ 2 - (s : ℝ)
    have hZs2 : Integrable (fun ω => Z s ω ^ 2 - (s : ℝ)) P :=
      ((memLp_two_iff_integrable_sq (hI s).aestronglyMeasurable).1 (hL s)).sub
        (integrable_const _)
    have hZD : Integrable (Z s * fun ω => 2 * (Z t ω - Z s ω)) P :=
      (hL s).integrable_mul ((hDL s t).const_mul 2)
    have hD2 : Integrable (fun ω => (Z t ω - Z s ω) ^ 2 - ((t : ℝ) - s)) P :=
      ((memLp_two_iff_integrable_sq (hD s t).aestronglyMeasurable).1 (hDL s t)).sub
        (integrable_const _)
    have e : (fun ω => Z t ω ^ 2 - (t : ℝ)) = (fun ω => Z s ω ^ 2 - (s : ℝ)) +
        (Z s * fun ω => 2 * (Z t ω - Z s ω)) +
        (fun ω => (Z t ω - Z s ω) ^ 2 - ((t : ℝ) - s)) := by
      ext ω
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [e]
    have h2D : P[fun ω => 2 * (Z t ω - Z s ω) | 𝓕 s] =ᵐ[P]
        fun _ => ∫ ω, 2 * (Z t ω - Z s ω) ∂P := hcI s t hst (fun x => 2 * x) (by fun_prop)
    have h3 : P[fun ω => (Z t ω - Z s ω) ^ 2 - ((t : ℝ) - s) | 𝓕 s] =ᵐ[P]
        fun _ => ∫ ω, ((Z t ω - Z s ω) ^ 2 - ((t : ℝ) - s)) ∂P :=
      hcI s t hst (fun x => x ^ 2 - ((t : ℝ) - s)) (by fun_prop)
    have hm2 : ∫ ω, 2 * (Z t ω - Z s ω) ∂P = 0 := by
      rw [integral_const_mul, hmean s t hst, mul_zero]
    have hm3 : ∫ ω, ((Z t ω - Z s ω) ^ 2 - ((t : ℝ) - s)) ∂P = 0 := by
      rw [integral_sub ((memLp_two_iff_integrable_sq (hD s t).aestronglyMeasurable).1 (hDL s t))
        (integrable_const _), hvar s t hst]
      simp
    have hmul := condExp_mul_of_stronglyMeasurable_left (m := 𝓕 s) (μ := P) (f := Z s)
      (g := fun ω => 2 * (Z t ω - Z s ω)) (hZ s) hZD ((hD s t).const_mul 2)
    filter_upwards [condExp_add (hZs2.add hZD) hD2 (𝓕 s), condExp_add hZs2 hZD (𝓕 s), hmul,
      h2D, h3] with ω e1 e2 e3 e4 e5
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.mul_apply,
      condExp_of_stronglyMeasurable (f := fun ω => Z s ω ^ 2 - (s : ℝ)) (𝓕.le s)
        (((hZ s).pow 2).sub stronglyMeasurable_const) hZs2,
      e4, e5, hm2, hm3]
    simp

/-- **A continuous process with stationary independent increments is a Brownian motion with
drift**: `Y t` has law `N(m t, v t)`. -/
theorem continuous_levy_gaussian {Y : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, Continuous fun s => Y s ω) (h0 : ∀ ω, Y 0 ω = 0)
    (hind : HasIndepIncrements Y P)
    (hstat : ∀ s t : ℝ≥0, P.map (fun ω => Y (s + t) ω - Y s ω) = P.map (Y t)) :
    ∃ (m : ℝ) (v : ℝ≥0), ∀ t : ℝ≥0, P.map (Y t) = gaussianReal (m * t) (v * t) := by
  set m := ∫ ω, Y 1 ω ∂P with hmdef
  set g := var Y P 1 with hg
  have hg0 : 0 ≤ g := var_nonneg hm hind hc h0 hstat
  set v : ℝ≥0 := ⟨g, hg0⟩ with hv
  refine ⟨m, v, fun t => ?_⟩
  have hvl := var_linear hm hind hc h0 hstat
  rcases hg0.eq_or_lt with hz | hpos
  · -- zero variance: `Y t = m t` almost surely
    have hvt : var Y P t = 0 := by rw [hvl t, ← hg, ← hz, mul_zero]
    have hI2 : Integrable (fun ω => (Y t ω - t * m) ^ 2) P :=
      (memLp_two_iff_integrable_sq ((hm t).sub_const _).aestronglyMeasurable).1
        ((memLp_two hm hind hc h0 t).sub (memLp_const _))
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI2).1 hvt
    have hae' : Y t =ᵐ[P] fun _ => (t : ℝ) * m := by
      filter_upwards [hae] with ω hω
      have : (Y t ω - t * m) ^ 2 = 0 := hω
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    rw [Measure.map_congr hae', Measure.map_const, measure_univ, one_smul]
    have hv0 : v = 0 := by
      apply NNReal.eq
      show g = 0
      exact hz.symm
    rw [hv0, zero_mul, gaussianReal_zero_var, mul_comm]
  · -- positive variance: `Z = (Y - m t) / √g` is a Brownian motion
    set σ := Real.sqrt g
    have hσ : 0 < σ := Real.sqrt_pos.2 hpos
    let Z : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω - t * m) / σ
    have hincr : ∀ s u : ℝ≥0, ∀ ω, Z (s + u) ω - Z s ω = ((Y (s + u) ω - Y s ω) - u * m) / σ :=
      fun s u ω => by
        simp only [Z]
        push_cast
        ring
    have hsplit : ∀ s t : ℝ≥0, s ≤ t → ∃ u, t = s + u := fun s t hst =>
      ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
    have hZa : StronglyAdapted (filt hm) Z := fun t =>
      ((((stronglyAdapted_filt hm t).measurable.sub_const _).div_const _)).stronglyMeasurable
    have hZL : ∀ t, MemLp (Z t) 2 P := fun t => by
      have h := ((memLp_two hm hind hc h0 t).sub (memLp_const ((t : ℝ) * m))).const_mul σ⁻¹
      convert h using 1
      ext ω
      simp only [Z, Pi.sub_apply, div_eq_inv_mul]
    have hZind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω)
        inferInstance) (filt hm s) P := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      refine indep_of_indep_of_le_left (indep_filt hm hind hc h0 hst) ?_
      have hφ : Measurable fun x : ℝ => (x - u * m) / σ := by fun_prop
      have := hφ.comp (comap_measurable (m := (inferInstance : MeasurableSpace ℝ))
        (fun ω => Y (s + u) ω - Y s ω))
      refine Measurable.comap_le ?_
      convert this using 1
      ext ω
      exact hincr s u ω
    have hZmean : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ∂P = 0 := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      simp_rw [hincr]
      rw [integral_div, integral_incr hm hstat (fun x => x - u * m) (by fun_prop),
        integral_sub ((memLp_two hm hind hc h0 u).integrable one_le_two) (integrable_const _),
        mean_linear hm hind hc h0 hstat u]
      simp [hmdef]
    have hZvar : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P = t - s := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      simp_rw [hincr, div_pow]
      rw [integral_div, integral_incr hm hstat (fun x => (x - u * m) ^ 2) (by fun_prop),
        show ∫ ω, (Y u ω - u * m) ^ 2 ∂P = var Y P u from rfl, hvl u, ← hg, Real.sq_sqrt hg0,
        mul_div_assoc, div_self hpos.ne']
      push_cast
      ring
    obtain ⟨hM, hM2⟩ := martingale_of_incr hZa hZL hZind hZmean hZvar
    have hZc : ∀ ω, Continuous fun t => Z t ω := fun ω =>
      ((hc ω).sub (NNReal.continuous_coe.mul continuous_const)).div_const _
    have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω => by simp [Z, h0]
    have hB := MathFin.LevyCharacterization.isBrownianReal_of_localMartingale hZa hZc hZ0
      (ProbabilityTheory.Martingale.IsLocalMartingale hM fun ω => (hZc ω).isCadlag)
      (ProbabilityTheory.Martingale.IsLocalMartingale hM2 fun ω =>
        (((hZc ω).pow 2).sub NNReal.continuous_coe).isCadlag)
    have hlaw := (hB.toIsPreBrownianReal.hasLaw_eval t).map_eq
    have eY : Y t = (fun x => (x + t * m)) ∘ (fun x => σ * x) ∘ Z t := by
      ext ω
      simp only [Function.comp_apply, Z]
      field_simp
      ring
    have hZt : Measurable (Z t) := ((hm t).sub_const _).div_const _
    have hmul : Measurable fun x : ℝ => σ * x := by fun_prop
    rw [eY, ← Measure.map_map (by fun_prop) (hmul.comp hZt), ← Measure.map_map hmul hZt, hlaw,
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · congr 1
      apply NNReal.eq
      show σ ^ 2 = g
      exact Real.sq_sqrt hg0

end IGBlueprint.Lib.ContinuousLevy
