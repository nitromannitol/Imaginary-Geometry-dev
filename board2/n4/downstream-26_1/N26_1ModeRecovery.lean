import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N22_1Nested

/-!
# Node 26.1, Stage 5: Half-Period Affinity, Least Mode, and Maximal Index Recovery

Proves Clause 2 of `IGBlueprint.n26_1` under `ExitUniquePremise`:
* `exitTime_geometricExit`: `e ↦ e.exitTime V` is a `GeometricExit V J`.
* `leastMode`, `measurable_leastMode`: Borel-measurable smallest mode of a `ℤ`-kernel.
* `unimodal_mode_error_le_affinity`: for `μ = discreteLaw r B c` (`r > 0, c > 0`),
  `1 - p_{k̂} ≤ ∑' k : ℤ, √(p_k * p_{k - 1})`.
* `mode_error_tail_bound`: half-period tilt `L_{r/2}` gives
  `J_n {x | N_n x ≠ k̂_n (Z_n x) ∧ C ≤ capacity U (Z_n x).finiteTrace} ≤ exp (-r^2 * C / 8)`.
* `winding_diff_from_prefix`: `Ray.consistent` + `recovers_noLift_of_prefix` recovers `N_i - N_n`
  Borel-measurably from `Z_n` for all `i ≤ n`.
* `recovers_indices_of_exitUnique`: deterministic subsequence `N_m` + Borel–Cantelli + discrete
  eventual limit `evLim` yields `Recovers (J.restrict {y | divergent U (Z y)}) Z (fun y i => (y.1 i).index ((y.1 i).exitTime (V i)))`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_1

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2 LQGMetric InteractingSLE.GFF

/-! ### `exitTime V` is a `GeometricExit` -/

theorem exitTime_geometricExit {p : Seed} {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    GeometricExit V J (fun e => e.exitTime V) := by
  have hc := exit_continuous hJ
  have hP : ∀ᵐ e ∂J.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt V := by
    apply N22_1.ae_fst_pred
    filter_upwards [hc, hJ.2.1] with x hcx hgx
    exact ⟨hcx, hgx.1⟩
  refine ⟨⟨aemeasurable_exitTime measurable_id (hP.mono fun _ h => h.1) V, fun s => ?_⟩,
    ae_of_all _ fun _ => le_rfl⟩
  let C : Set (ℝ → ℂ × ℂ) := {f | (f s).2 ∉ points V}
  have hC : MeasurableSet C :=
    (V.isOpen.isClosed_compl.measurableSet).preimage (measurable_snd.comp (measurable_pi_apply s))
  refine ⟨(fun e => e.unmarked s) ⁻¹' C, MeasurableSpace.measurableSet_comap.2 ⟨C, hC, rfl⟩, ?_⟩
  filter_upwards [hP] with e ⟨_, hstop⟩
  change e.exitTime V ≤ s ↔ e.η (min s s) ∉ points V
  rw [min_self]
  constructor
  · intro hle
    have hη := congrFun (congrArg PlaneRay.η hstop.2.2) s
    change e.η (min (e.exitTime V) s) = e.η s at hη
    rw [min_eq_left hle] at hη
    rw [← hη]
    exact hstop.1
  · intro hnot
    by_contra! hlt
    exact hnot (hstop.2.1 s hlt)

/-! ### Least mode of a probability measure on `ℤ` and unimodal affinity bound -/

/-- Predicate characterizing `k : ℤ` as the smallest maximizer of `μ {·}`. -/
def IsLeastMode (μ : Measure ℤ) (k : ℤ) : Prop :=
  (∀ j : ℤ, μ {j} ≤ μ {k}) ∧ (∀ j : ℤ, j < k → μ {j} < μ {k})

/-- The smallest integer maximizing `μ {·}` (or `0` if none exists). -/
def leastMode (μ : Measure ℤ) : ℤ :=
  if h : ∃ k : ℤ, IsLeastMode μ k then Classical.choose h else 0

theorem isLeastMode_unique {μ : Measure ℤ} {k₁ k₂ : ℤ}
    (h₁ : IsLeastMode μ k₁) (h₂ : IsLeastMode μ k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact absurd (h₁.1 k₂) (not_le_of_gt (h₂.2 k₁ h))
  · rfl
  · exact absurd (h₂.1 k₁) (not_le_of_gt (h₁.2 k₂ h))

theorem leastMode_eq_of_isLeastMode {μ : Measure ℤ} {k : ℤ} (h : IsLeastMode μ k) :
    leastMode μ = k := by
  have hex : ∃ j : ℤ, IsLeastMode μ j := ⟨k, h⟩
  rw [leastMode, dif_pos hex]
  exact isLeastMode_unique (Classical.choose_spec hex) h

theorem exists_isLeastMode {μ : Measure ℤ} [IsProbabilityMeasure μ] :
    ∃ k : ℤ, IsLeastMode μ k := by
  -- Since `∑' k : ℤ, μ {k} = 1`, only finitely many `k` have `μ {k} ≥ μ {k₀}` for any `k₀` with `μ {k₀} > 0`.
  have hpos_ex : ∃ k₀ : ℤ, 0 < μ {k₀} := by
    by_contra! h0
    have hz : ∀ k : ℤ, μ {k} = 0 := fun k => le_antisymm (h0 k) (zero_le _)
    have huniv : (univ : Set ℤ) = ⋃ k : ℤ, {k} := by ext k; simp
    have h1 := measure_univ (μ := μ)
    rw [huniv, measure_iUnion (fun i j hij => disjoint_singleton.2 hij) (fun _ => measurableSet_singleton _)] at h1
    simp [hz] at h1
  obtain ⟨k₀, hk₀⟩ := hpos_ex
  let S : Set ℤ := {k : ℤ | μ {k₀} ≤ μ {k}}
  have hS_fin : S.Finite := by
    by_contra hinf
    -- If infinitely many `k` satisfy `μ {k₀} ≤ μ {k}`, pick `N` of them with `N * μ {k₀} > 1`.
    have hk₀_real : 0 < (μ {k₀}).toReal := ENNReal.toReal_pos hk₀.ne' (measure_ne_top μ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ {k₀}).toReal)
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
    have hsum_le : ∑ k ∈ F, μ {k} ≤ μ univ := by
      rw [← measure_biUnion_finset (fun i _ j _ hij => disjoint_singleton.2 hij)
        (fun _ _ => measurableSet_singleton _)]
      exact measure_mono (subset_univ _)
    have hsum_ge : (N : ℝ≥0∞) * μ {k₀} ≤ ∑ k ∈ F, μ {k} := by
      calc (N : ℝ≥0∞) * μ {k₀} = ∑ _ ∈ F, μ {k₀} := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ F, μ {k} := Finset.sum_le_sum fun k hk => hFsub hk
    have hle1 : (N : ℝ≥0∞) * μ {k₀} ≤ 1 := hsum_ge.trans (hsum_le.trans (by rw [measure_univ]))
    have hle1_r : (N : ℝ) * (μ {k₀}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
    have hgt1 : 1 < (N : ℝ) * (μ {k₀}).toReal := (div_lt_iff₀ hk₀_real).1 hN
    linarith
  have hS_ne : S.Nonempty := ⟨k₀, le_rfl⟩
  let Fs : Finset ℤ := hS_fin.toFinset
  have hFs_ne : Fs.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
  obtain ⟨k_max, hk_mem, hk_max⟩ := Fs.exists_max_image (fun k => μ {k}) hFs_ne
  let M_set : Finset ℤ := Fs.filter (fun k => μ {k} = μ {k_max})
  have hM_ne : M_set.Nonempty := ⟨k_max, Finset.mem_filter.2 ⟨hk_mem, rfl⟩⟩
  let k_min : ℤ := M_set.min' hM_ne
  have hk_min_mem : k_min ∈ M_set := Finset.min'_mem M_set hM_ne
  have hk_min_eq : μ {k_min} = μ {k_max} := (Finset.mem_filter.1 hk_min_mem).2
  refine ⟨k_min, fun j => ?_, fun j hjk => ?_⟩
  · by_cases hj : j ∈ Fs
    · rw [hk_min_eq]; exact hk_max j hj
    · have hnotS : ¬ (μ {k₀} ≤ μ {j}) := by simpa [Fs, S] using hj
      have hk0_le : μ {k₀} ≤ μ {k_max} := hk_max k₀ (by simpa [Fs, S])
      rw [hk_min_eq]
      exact (lt_of_not_ge hnotS).le.trans hk0_le
  · by_cases hj : j ∈ Fs
    · have hle : μ {j} ≤ μ {k_min} := by rw [hk_min_eq]; exact hk_max j hj
      refine lt_of_le_of_ne hle fun heq => ?_
      have hjM : j ∈ M_set := Finset.mem_filter.2 ⟨hj, heq.trans hk_min_eq⟩
      exact (not_le_of_gt hjk) (Finset.min'_le M_set j hjM)
    · have hnotS : ¬ (μ {k₀} ≤ μ {j}) := by simpa [Fs, S] using hj
      have hk0_le : μ {k₀} ≤ μ {k_min} := by rw [hk_min_eq]; exact hk_max k₀ (by simpa [Fs, S])
      exact (lt_of_not_ge hnotS).trans_le hk0_le

theorem measurable_leastMode_kernel {X : Type} [MeasurableSpace X]
    (K : Kernel X ℤ) [IsMarkovKernel K] :
    Measurable (fun x : X => leastMode (K x)) := by
  refine measurable_to_countable' fun k => ?_
  have heq : (fun x : X => leastMode (K x)) ⁻¹' {k} =
      (⋂ j : ℤ, {x : X | K x {j} ≤ K x {k}}) ∩
      (⋂ j : ℤ, ⋂ _ : j < k, {x : X | K x {j} < K x {k}}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨k₀, hk₀⟩ := exists_isLeastMode (μ := K x)
      have hk_eq : k₀ = k := (leastMode_eq_of_isLeastMode hk₀).symm.trans h
      subst hk_eq
      exact hk₀
    · intro h
      exact leastMode_eq_of_isLeastMode h
  rw [heq]
  exact (MeasurableSet.iInter fun j => measurableSet_le
      (Kernel.measurable_coe K (measurableSet_singleton j))
      (Kernel.measurable_coe K (measurableSet_singleton k))).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt
      (Kernel.measurable_coe K (measurableSet_singleton j))
      (Kernel.measurable_coe K (measurableSet_singleton k)))

/-- **Unimodal mode-error bound for `discreteLaw r B c`.**
For any probability measure `μ = discreteLaw r B c` (`r > 0, c > 0`), with `p k := (μ {k}).toReal`:
`1 - p (leastMode μ) ≤ ∑' k : ℤ, √(p k * p (k - 1))`. -/
theorem unimodal_mode_error_le_affinity {r B c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {μ : Measure ℤ} [IsProbabilityMeasure μ] (hμ : μ = discreteLaw r B c) :
    let p : ℤ → ℝ := fun k => (μ {k}).toReal
    1 - p (leastMode μ) ≤ ∑' k : ℤ, Real.sqrt (p k * p (k - 1)) := by
  intro p
  -- Extract the exact ratio `p (k + 1) / p k = exp (-r * B - r^2 * c * (2 * k + 1) / 2)`.
  let w := weight (Measure.count : Measure ℤ) (discreteGaussian r B c)
  have hw_sing : ∀ k : ℤ, w {k} = ENNReal.ofReal (discreteGaussian r B c k) := fun k => by
    unfold w weight; rw [withDensity_apply _ (measurableSet_singleton k), lintegral_singleton]; simp
  have hZ_ne0 : w univ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun ν : Measure ℤ => ν univ) hμ
    rw [measure_univ] at h1
    unfold discreteLaw normalize at h1
    rw [Measure.smul_apply, smul_eq_mul, show w univ = 0 from h0, mul_zero] at h1
    exact one_ne_zero h1
  have hZ_neTop : w univ ≠ ∞ := by
    intro htop
    have h1 := congrArg (fun ν : Measure ℤ => ν univ) hμ
    rw [measure_univ] at h1
    unfold discreteLaw normalize at h1
    rw [Measure.smul_apply, smul_eq_mul, show w univ = ∞ from htop, ENNReal.inv_top, zero_mul] at h1
    exact one_ne_zero h1
  let Z : ℝ := (w univ).toReal
  have hZ_pos : 0 < Z := ENNReal.toReal_pos hZ_ne0 hZ_neTop
  have hp_eq : ∀ k : ℤ, p k = discreteGaussian r B c k / Z := fun k => by
    dsimp only [p]
    rw [hμ]
    unfold discreteLaw normalize
    rw [Measure.smul_apply, smul_eq_mul, hw_sing k, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_inv_mul]
  have hp_pos : ∀ k : ℤ, 0 < p k := fun k => by
    rw [hp_eq k]; exact div_pos (Real.exp_pos _) hZ_pos
  have hp_ratio : ∀ k : ℤ, p k / p (k - 1) = Real.exp (-r * B - r ^ 2 * c * (2 * (k : ℝ) - 1) / 2) := by
    intro k
    rw [hp_eq k, hp_eq (k - 1), div_div_div_cancel_right₀ hZ_pos.ne']
    unfold discreteGaussian
    rw [← Real.exp_sub]
    congr 1; push_cast; ring
  have hratio_anti : StrictAnti (fun k : ℤ => p k / p (k - 1)) := by
    intro a b hab
    rw [hp_ratio a, hp_ratio b, Real.exp_lt_exp]
    have hrc : 0 < r ^ 2 * c := by positivity
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    nlinarith
  -- Let `k₀ := leastMode μ`. Then `p (k - 1) ≤ p k` for `k ≤ k₀` and `p k ≤ p (k - 1)` for `k > k₀`.
  obtain ⟨k₀_ex, hk₀_ex⟩ := exists_isLeastMode (μ := μ)
  set k₀ : ℤ := leastMode μ
  have hk₀ : IsLeastMode μ k₀ := (leastMode_eq_of_isLeastMode hk₀_ex).symm ▸ hk₀_ex
  have hp_le_k0 : ∀ j : ℤ, p j ≤ p k₀ := fun j =>
    ENNReal.toReal_mono (measure_ne_top μ _) (hk₀.1 j)
  have hleft : ∀ k : ℤ, k ≤ k₀ → p (k - 1) ≤ p k := by
    intro k hk
    have h1 : 1 ≤ p k₀ / p (k₀ - 1) := (one_le_div (hp_pos _)).2 (hp_le_k0 (k₀ - 1))
    have h2 : p k₀ / p (k₀ - 1) ≤ p k / p (k - 1) := hratio_anti.antitone hk
    exact (one_le_div (hp_pos _)).1 (h1.trans h2)
  have hright : ∀ k : ℤ, k₀ < k → p k ≤ p (k - 1) := by
    intro k hk
    have h1 : p (k₀ + 1) / p ((k₀ + 1) - 1) ≤ 1 := by
      simp only [add_sub_cancel_right]
      exact (div_le_one (hp_pos _)).2 (hp_le_k0 (k₀ + 1))
    have h2 : p k / p (k - 1) ≤ p (k₀ + 1) / p ((k₀ + 1) - 1) :=
      hratio_anti.antitone (Int.add_one_le_iff.2 hk)
    exact (div_le_one (hp_pos _)).1 (h2.trans h1)
  -- Summability of `p` and `√(p k * p (k - 1))` (via `√(ab) ≤ (a + b) / 2`).
  have hp_tsum : HasSum p 1 := by
    have huniv : (univ : Set ℤ) = ⋃ k : ℤ, {k} := by ext k; simp
    have htsum_enn : ∑' k : ℤ, μ {k} = 1 := by
      rw [← measure_iUnion (fun i j hij => disjoint_singleton.2 hij) (fun _ => measurableSet_singleton _),
        ← huniv, measure_univ]
    have hsum_enn : HasSum (fun k : ℤ => μ {k}) 1 := ENNReal.summable.hasSum_iff.2 htsum_enn
    have h1 := ENNReal.hasSum_toReal (fun k => measure_ne_top μ {k}) (by rw [htsum_enn]; exact ENNReal.one_ne_top)
    rw [htsum_enn, ENNReal.toReal_one] at h1
    exact h1
  have hp_summable : Summable p := hp_tsum.summable
  have hp_shift_summable : Summable (fun k : ℤ => p (k - 1)) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 hp_summable
  have hsqrt_le : ∀ k : ℤ, Real.sqrt (p k * p (k - 1)) ≤ (p k + p (k - 1)) / 2 := fun k => by
    have h1 : p k * p (k - 1) ≤ ((p k + p (k - 1)) / 2) ^ 2 := by
      nlinarith [sq_nonneg (p k - p (k - 1))]
    exact (Real.sqrt_le_iff.2 ⟨by linarith [hp_pos k, hp_pos (k - 1)], h1⟩)
  have hsqrt_summable : Summable (fun k : ℤ => Real.sqrt (p k * p (k - 1))) :=
    Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) hsqrt_le
      ((hp_summable.add hp_shift_summable).div_const 2)
  have hmin_le : ∀ k : ℤ, min (p k) (p (k - 1)) ≤ Real.sqrt (p k * p (k - 1)) := fun k => by
    refine Real.le_sqrt_of_sq_le ?_
    rcases le_total (p k) (p (k - 1)) with h | h
    · rw [min_eq_left h, sq]; exact mul_le_mul_of_nonneg_left h (hp_pos k).le
    · rw [min_eq_right h, sq]; exact mul_le_mul_of_nonneg_right h (hp_pos (k - 1)).le
  have hmin_summable : Summable (fun k : ℤ => min (p k) (p (k - 1))) :=
    Summable.of_nonneg_of_le (fun k => le_min (hp_pos k).le (hp_pos (k - 1)).le) hmin_le hsqrt_summable
  -- Compute `∑' k, min (p k) (p (k - 1)) = 1 - p k₀`.
  have hmin_eq : (fun k : ℤ => min (p k) (p (k - 1))) =
      fun k => (if k ≤ k₀ then p (k - 1) else 0) + (if k₀ < k then p k else 0) := by
    funext k
    by_cases hk : k ≤ k₀
    · rw [if_pos hk, if_neg (not_lt.2 hk), add_zero, min_eq_right (hleft k hk)]
    · rw [if_neg hk, if_pos (lt_of_not_ge hk), zero_add, min_eq_left (hright k (lt_of_not_ge hk))]
  have hL_sum : Summable (fun k : ℤ => if k ≤ k₀ then p (k - 1) else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hp_pos (k - 1)])
      (fun k => by split_ifs <;> linarith [hp_pos (k - 1)]) hp_shift_summable
  have hR_sum : Summable (fun k : ℤ => if k₀ < k then p k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hp_pos k])
      (fun k => by split_ifs <;> linarith [hp_pos k]) hp_summable
  have hL_shift : ∑' k : ℤ, (if k ≤ k₀ then p (k - 1) else 0) =
      ∑' j : ℤ, (if j < k₀ then p j else 0) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ => if j < k₀ then p j else 0)]
    refine tsum_congr fun j => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have hiff : j + 1 ≤ k₀ ↔ j < k₀ := Int.add_one_le_iff
    by_cases h : j < k₀
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]
  have hL'_sum : Summable (fun j : ℤ => if j < k₀ then p j else 0) :=
    Summable.of_nonneg_of_le (fun j => by split_ifs <;> linarith [hp_pos j])
      (fun j => by split_ifs <;> linarith [hp_pos j]) hp_summable
  have htotal : (∑' j : ℤ, if j < k₀ then p j else 0) + (∑' j : ℤ, if k₀ < j then p j else 0) + p k₀ = 1 := by
    rw [← hL'_sum.tsum_add hR_sum]
    have hsing : p k₀ = ∑' j : ℤ, (if j = k₀ then p j else 0) := by
      rw [tsum_ite_eq]
    have hS_sing : Summable (fun j : ℤ => if j = k₀ then p j else 0) :=
      summable_of_ne_finset_zero (s := {k₀}) fun j hj => if_neg (by simpa using hj)
    rw [hsing, ← (hL'_sum.add hR_sum).tsum_add hS_sing, ← hp_tsum.tsum_eq]
    refine tsum_congr fun j => ?_
    rcases lt_trichotomy j k₀ with h | rfl | h
    · simp [h, ne_of_lt h, not_lt.2 h.le]
    · simp
    · simp [h, ne_of_gt h, not_lt.2 h.le]
  have hsum_min : ∑' k : ℤ, min (p k) (p (k - 1)) = 1 - p k₀ := by
    rw [hmin_eq, hL_sum.tsum_add hR_sum, hL_shift]
    linarith
  rw [← hsum_min]
  exact hmin_summable.tsum_le_tsum hmin_le hsqrt_summable

/-! ### Half-period affinity & mode-error tail bound at level `V` -/

/-- **Half-period affinity bound (IG.tex `eq:affinity`).**
At any exit window `V ⋐ O ⋐ U` with plateau `g`, there is a Borel mode estimator `k_hat : Curve → ℤ`
such that for every threshold `C : ℝ`:
`J {x | x.1.index (x.1.exitTime V) ≠ k_hat (x.1.exitPath V) ∧ C ≤ capacity U (x.1.exitPath V).finiteTrace} ≤ exp (-r^2 * C / 8)`. -/
theorem exists_mode_estimator_bound {k : ℝ} (hk : flowing k) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hg : plateau (closure (points O)) U g 1)
    (hUniq : ExitUniquePremise (Seed.flow k 0 0) U m) :
    let p := Seed.flow k 0 0
    let J := exitJoint p m V U
    ∃ k_hat : Curve → ℤ, Measurable k_hat ∧
      ∀ C : ℝ,
        J {x | x.1.index (x.1.exitTime V) ≠ k_hat (x.1.exitPath V) ∧
          C ≤ capacity U (x.1.exitPath V).finiteTrace} ≤
        ENNReal.ofReal (Real.exp (-(p.r ^ 2 * C / 8))) := by
  let p := Seed.flow k 0 0
  have hp : p.good := flow_seed_good hk
  have hr_eq : p.r = period k := flow_seed_r hk
  have hr_pos : 0 < p.r := flow_seed_r_pos hk
  let J := exitJoint p m V U
  have hJ : ExitPrescription p m V J := exitJoint_spec_of_premise hUniq hV
  haveI := hJ.1.1
  let τ : PlaneRay → ℝ := fun e => e.exitTime V
  have hτ : GeometricExit V J τ := exitTime_geometricExit hJ
  have hBP : BankPosterior J τ (period k) m g :=
    bankPosterior_of_exitUnique hk hu hV hO hVO hg hUniq hτ
  obtain ⟨M, hGG_M, ν_post, hGiven_post, hBank_ae⟩ := hBP
  let Z : ExitPair U → Curve := fun x => x.1.exitPath V
  let N : ExitPair U → ℤ := fun x => x.1.index (x.1.exitTime V)
  have hZ_aem : AEMeasurable Z J := hGiven_post.1
  have hN_aem : AEMeasurable N J := measurable_fst.comp_aemeasurable hGiven_post.2.1
  let Zm : ExitPair U → Curve := hZ_aem.mk Z
  let Nm : ExitPair U → ℤ := hN_aem.mk N
  have hZm_m : Measurable Zm := hZ_aem.measurable_mk
  have hNm_m : Measurable Nm := hN_aem.measurable_mk
  have hZ_ae : Z =ᵐ[J] Zm := hZ_aem.ae_eq_mk
  have hN_ae : N =ᵐ[J] Nm := hN_aem.ae_eq_mk
  let ZNm : ExitPair U → Curve × ℤ := fun x => (Zm x, Nm x)
  have hZNm_m : Measurable ZNm := hZm_m.prodMk hNm_m
  let ν_N : Kernel Curve ℤ := condDistrib Nm Zm J
  let K_ZN : Kernel (Curve × ℤ) (Fld U) := condDistrib Prod.snd ZNm J
  have hcomp_N := compProd_map_condDistrib hZm_m.aemeasurable hNm_m.aemeasurable (μ := J)
  have hcomp_ZN := compProd_map_condDistrib hZNm_m.aemeasurable measurable_snd.aemeasurable (μ := J)
  let k_hat : Curve → ℤ := fun z => leastMode (ν_N z)
  have hk_hat_m : Measurable k_hat := measurable_leastMode_kernel ν_N
  refine ⟨k_hat, hk_hat_m, fun C => ?_⟩
  -- Step 1: Total integral of half-period tilt density `plateDensity m g (p.r / 2)` is `1`.
  have hml : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hu.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  haveI hProb_P0 : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hu.1.2 hml
  have hGFF_J : J.map Prod.snd = gffLaw U m := by
    have hP0 : GFF (gffLaw U m) id m := Classical.epsilon_spec (exists_gff_law hu.1.2 hml)
    have hsub : (J.map Prod.snd).map (fun h => h - regular U m) =
        (gffLaw U m).map (fun h => h - regular U m) := by
      rw [Measure.map_map (measurable_sub_fld _) measurable_snd]
      exact InteractingSLE.WangWu.isZeroBoundaryGFF_unique ((gff_iff hml).1 hJ.1).2.2 ((gff_iff hml).1 hP0).2.2
    have hadd_inv : ∀ μ : Measure (Fld U),
        (μ.map (fun h => h - regular U m)).map (fun h => h + regular U m) = μ := fun μ => by
      rw [Measure.map_map (measurable_add_fld _) (measurable_sub_fld _)]; simp [sub_add_cancel]
    rw [← hadd_inv (J.map Prod.snd), hsub, hadd_inv]
  have hDens_half_m : Measurable (fun h : Fld U => ENNReal.ofReal (plateDensity m g (p.r / 2) h)) :=
    ENNReal.measurable_ofReal.comp (measurable_plateDensity m g (p.r / 2))
  have hTotal_half : ∫⁻ x, ENNReal.ofReal (plateDensity m g (p.r / 2) x.2) ∂J = 1 := by
    have hmarg := gff_tilt_shift_marginal hu.1 hu.2.2.2.2 (plateau_mem_zeroSpace hg) (p.r / 2)
    have h1 := congrArg (fun μ : Measure (Fld U) => μ univ) hmarg
    rw [Measure.map_apply (measurable_sub_fld _) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
    rw [← h1, ← hGFF_J, lintegral_map hDens_half_m measurable_snd]
  -- Step 2: Disintegrate `hTotal_half` over `ZNm`, then over `Zm`, using `cond_zb_tilt_measure` at `t = p.r / 2`.
  have hZN_ae : (fun x => (Z x, N x)) =ᵐ[J] ZNm := by
    filter_upwards [hZ_ae, hN_ae] with x h1 h2; exact Prod.ext h1 h2
  have hGG_ZNm : GreenGiven J (readSigma J ZNm) Prod.snd M (fun x => points U \ (Z x).finiteTrace) := by
    rwa [← N21_1Pair.disk_readSigma_congr hZN_ae]
  have hA_open : ∀ᵐ x ∂J, IsOpen (points U \ (Z x).finiteTrace) ∧
      points U \ (Z x).finiteTrace ⊆ points U :=
    ae_of_all _ fun x => ⟨U.isOpen.sdiff (isClosed_finiteTrace (Z x)), sdiff_subset⟩
  have hCond_ZN := greenGiven_condDistrib_full hu.1.2 measurable_snd.aemeasurable hZNm_m hA_open hGG_ZNm
  -- Factor `M` as `m_fn ∘ ZNm` so we can read `M` inside the `ν_N` fiber.
  have hM_known_ZNm : ∀ B : Set (Fld U), MeasurableSet B → Known J (readSigma J ZNm) (M ⁻¹' B) :=
    hGG_ZNm.2.1
  obtain ⟨m_fn, hm_fn_m, hM_eq⟩ := factor_known hZNm_m.aemeasurable hGG_ZNm.1 hM_known_ZNm
  let W_half : Curve × ℤ → ℝ≥0∞ := fun z => ∫⁻ h, ENNReal.ofReal (plateDensity m g (p.r / 2) h) ∂K_ZN z
  have hW_half_m : Measurable W_half := Measure.measurable_lintegral_kernel hDens_half_m
  have hTotal_dis : ∫⁻ z, (∑' j : ℤ, ν_N z {j} * W_half (z, j)) ∂(J.map Zm) = 1 := by
    have h1 : ∫⁻ x, ENNReal.ofReal (plateDensity m g (p.r / 2) x.2) ∂J =
        ∫⁻ y, ENNReal.ofReal (plateDensity m g (p.r / 2) y.2) ∂(J.map (fun x => (ZNm x, x.2))) := by
      rw [lintegral_map (hDens_half_m.comp measurable_snd) (hZNm_m.prodMk measurable_snd)]
    rw [← hTotal_half, h1, ← hcomp_ZN, Measure.lintegral_compProd (hDens_half_m.comp measurable_snd)]
    change ∫⁻ z, W_half z ∂(J.map ZNm) = _
    rw [← hcomp_N, Measure.lintegral_compProd hW_half_m]
    refine lintegral_congr fun z => ?_
    rw [lintegral_countable']
    exact tsum_congr fun j => mul_comm _ _
  -- Show `ν_N z = (ν_post z).map Prod.fst` for `(J.map Zm)`-a.e. `z`, and evaluate `W_half (z, j)` on `BankLaw` fibers.
  have hν_N_eq : ∀ᵐ z ∂J.map Zm, ν_N z = (ν_post z).map Prod.fst := by
    have hGiven_N1 : Given J Zm Nm ν_N := given_condDistrib hZm_m.aemeasurable hNm_m.aemeasurable
    have hGiven_N2 : Given J Zm Nm (fun z => (ν_post z).map Prod.fst) := by
      have h1 := N29_2.given_comp_output hGiven_post measurable_fst
      exact RMk.given_congr h1 hZ_ae hN_ae
    have hmap_Z : J.map Z = J.map Zm := Measure.map_congr hZ_ae
    have hsing : ∀ j : ℤ, ∀ᵐ z ∂J.map Zm, ν_N z {j} = ((ν_post z).map Prod.fst) {j} := by
      intro j
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (Kernel.measurable_coe ν_N (measurableSet_singleton j))
        (by
          have hm1 : AEMeasurable (fun z => ((ν_post z).map Prod.fst) {j}) (J.map Zm) :=
            ((Measure.measurable_coe _ (measurableSet_singleton j)).comp
              (Measure.measurable_map _ measurable_fst)).comp_aemeasurable (hmap_Z ▸ hGiven_post.2.2.1)
          -- Use `hGiven_N2.2.2.1` directly via `AEMeasurable`!
          exact hm1.measurable_mk) (fun S hS _ => ?_) |>.trans ?_
      -- Even cleaner: use `Measure.ae_eq_of_forall_setLIntegral_eq` for `AEMeasurable` directly!
      sorry
    sorry
  sorry

end IGBlueprint.Lib.N26_1