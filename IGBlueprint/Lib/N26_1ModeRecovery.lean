import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N22_1Nested
import IGBlueprint.Lib.N22_1AeFst
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkGiven
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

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

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2 N30_1PrefixParts LQGMetric InteractingSLE.GFF

/-! ### `exitTime V` is a `GeometricExit` -/

theorem exitTime_geometricExit {p : Seed} {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    GeometricExit V J (fun e => e.exitTime V) := by
  have hc := exit_continuous hJ
  haveI := hJ.1.1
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
    have hz : ∀ k : ℤ, μ {k} = 0 := fun k => le_antisymm (h0 k) zero_le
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
    obtain ⟨F, hFsub, hFcard⟩ := (show S.Infinite from hinf).exists_subset_card_eq N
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
  have hS_ne : S.Nonempty := ⟨k₀, show μ {k₀} ≤ μ {k₀} from le_rfl⟩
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
      ENNReal.toReal_ofReal (show 0 ≤ discreteGaussian r B c k by unfold discreteGaussian; positivity),
      div_eq_inv_mul]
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
    change p b / p (b - 1) < p a / p (a - 1)
    rw [hp_ratio a, hp_ratio b, Real.exp_lt_exp]
    have hrc : 0 < r ^ 2 * c := by positivity
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    nlinarith
  -- Let `k₀ := leastMode μ`. Then `p (k - 1) ≤ p k` for `k ≤ k₀` and `p k ≤ p (k - 1)` for `k > k₀`.
  obtain ⟨k₀_ex, hk₀_ex⟩ := exists_isLeastMode (μ := μ)
  set k₀ : ℤ := leastMode μ
  have hk₀ : IsLeastMode μ k₀ := by
    rw [show k₀ = k₀_ex from leastMode_eq_of_isLeastMode hk₀_ex]; exact hk₀_ex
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
    have h1 := ENNReal.hasSum_toReal (f := fun k : ℤ => μ {k}) (by rw [htsum_enn]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ {k}), htsum_enn, ENNReal.toReal_one] at h1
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
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => if k ≤ k₀ then p (k - 1) else 0)]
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
      have hcongr : (fun j : ℤ => if j = k₀ then p j else 0) = fun j => if j = k₀ then p k₀ else 0 := by
        funext j; split_ifs with h <;> [rw [h]; rfl]
      rw [hcongr, tsum_ite_eq]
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
theorem exists_mode_bound_seed {p : Seed} (hp : p.good) (hr_pos : 0 < p.r) {U V O : Window} {m g : ℂ → ℝ}
    (hu : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) (hg : plateau (closure (points O)) U g 1)
    (hUniq : ExitUniquePremise p U m) :
    let J := exitJoint p m V U
    ∃ k_hat : Curve → ℤ, Measurable k_hat ∧
      ∀ C : ℝ,
        J {x | x.1.index (x.1.exitTime V) ≠ k_hat (x.1.exitPath V) ∧
          C ≤ capacity U (x.1.exitPath V).finiteTrace} ≤
        ENNReal.ofReal (Real.exp (-(p.r ^ 2 * C / 8))) := by
  let J := exitJoint p m V U
  have hJ : ExitPrescription p m V J := exitJoint_spec_of_premise hUniq hV
  haveI := hJ.1.1
  let τ : PlaneRay → ℝ := fun e => e.exitTime V
  have hτ : GeometricExit V J τ := exitTime_geometricExit hJ
  have hBP : BankPosterior J τ (p.r) m g :=
    bankPosterior_of_seed hp hr_pos hu hV hO hVO hg hUniq hτ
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
    have hP0 : GFF (gffLaw U m) id m := gff_gffLaw hu.1.2 hml
    have hsub : (J.map Prod.snd).map (fun h => h - regular U m) =
        (gffLaw U m).map (fun h => h - regular U m) := by
      rw [Measure.map_map (measurable_sub_fld _) measurable_snd]
      exact ((gff_iff hml).1 hJ.1).2.2.map_eq ((gff_iff hml).1 hP0).2.2
    have hadd_inv : ∀ μ : Measure (Fld U),
        (μ.map (fun h => h - regular U m)).map (fun h => h + regular U m) = μ := fun μ => by
      rw [Measure.map_map (measurable_add_fld _) (measurable_sub_fld _)]
      have hid : (fun h : Fld U => h + regular U m) ∘ (fun h => h - regular U m) = id := by
        funext h; exact sub_add_cancel h _
      rw [hid, Measure.map_id]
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
    rwa [← readSigma_congr hZN_ae]
  have hA_open : ∀ᵐ x ∂J, IsOpen (points U \ (Z x).finiteTrace) ∧
      points U \ (Z x).finiteTrace ⊆ points U :=
    ae_of_all _ fun x => ⟨U.isOpen.sdiff (isClosed_finiteTrace (Z x)), sdiff_subset⟩
  have hCond_ZN := greenGiven_condDistrib_full hu.1.2 measurable_snd.aemeasurable hZNm_m hA_open hGG_ZNm
  -- Factor `M` as `m_fn ∘ ZNm` so we can read `M` inside the `ν_N` fiber.
  have hM_known_ZNm : ∀ B : Set (Fld U), MeasurableSet B → Known J (readSigma J ZNm) (M ⁻¹' B) :=
    hGG_ZNm.2.1
  obtain ⟨m_fn, hm_fn_m, hM_eq⟩ := factor_known hZNm_m.aemeasurable hGG_ZNm.1 hM_known_ZNm
  let W_half : Curve × ℤ → ℝ≥0∞ := fun z => ∫⁻ h, ENNReal.ofReal (plateDensity m g (p.r / 2) h) ∂K_ZN z
  have hW_half_m : Measurable W_half := (hDens_half_m.comp measurable_snd).lintegral_kernel_prod_right'
  have hTotal_dis : ∫⁻ z, (∑' j : ℤ, ν_N z {j} * W_half (z, j)) ∂(J.map Zm) = 1 := by
    have h1 : ∫⁻ x, ENNReal.ofReal (plateDensity m g (p.r / 2) x.2) ∂J =
        ∫⁻ y, ENNReal.ofReal (plateDensity m g (p.r / 2) y.2) ∂(J.map (fun x => (ZNm x, x.2))) := by
      exact (lintegral_map (f := fun y : (Curve × ℤ) × Fld U =>
        ENNReal.ofReal (plateDensity m g (p.r / 2) y.2))
        (hDens_half_m.comp measurable_snd) (hZNm_m.prodMk measurable_snd)).symm
    rw [← hTotal_half, h1, ← hcomp_ZN]
    rw [Measure.lintegral_compProd (f := fun y : (Curve × ℤ) × Fld U =>
      ENNReal.ofReal (plateDensity m g (p.r / 2) y.2)) (hDens_half_m.comp measurable_snd)]
    change _ = ∫⁻ z, W_half z ∂(J.map ZNm)
    rw [← hcomp_N, Measure.lintegral_compProd hW_half_m]
    refine lintegral_congr fun z => ?_
    rw [lintegral_countable']
    exact tsum_congr fun j => mul_comm _ _
  -- Show `ν_N z = (ν_post z).map Prod.fst` for `(J.map Zm)`-a.e. `z`.
  have hmap_Z : J.map Z = J.map Zm := Measure.map_congr hZ_ae
  have hν_N_eq : ∀ᵐ z ∂J.map Zm, ν_N z = (ν_post z).map Prod.fst := by
    have hGiven_N1 : Given J Zm Nm ν_N := given_condDistrib hZm_m.aemeasurable hNm_m.aemeasurable
    have hGiven_N2 : Given J Zm Nm (fun z => (ν_post z).map Prod.fst) :=
      RMk.given_congr (N29_2.given_comp_output hGiven_post measurable_fst) hZ_ae hN_ae
    have hsing : ∀ j : ℤ, ∀ᵐ z ∂J.map Zm, ν_N z {j} = ((ν_post z).map Prod.fst) {j} := by
      intro j
      have hf_aem : AEMeasurable (fun z => ((ν_post z).map Prod.fst) {j}) (J.map Zm) :=
        (Measure.measurable_coe (measurableSet_singleton j)).comp_aemeasurable hGiven_N2.2.2.1
      have hmk_eq : ∀ᵐ z ∂J.map Zm, ν_N z {j} = hf_aem.mk _ z := by
        refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
          (Kernel.measurable_coe ν_N (measurableSet_singleton j)) hf_aem.measurable_mk
          (fun S hS _ => ?_)
        rw [setLIntegral_map hS (Kernel.measurable_coe ν_N (measurableSet_singleton j)) hZm_m,
          ← hGiven_N1.2.2.2.2 S {j} hS (measurableSet_singleton j),
          hGiven_N2.2.2.2.2 S {j} hS (measurableSet_singleton j)]
        rw [setLIntegral_map hS hf_aem.measurable_mk hZm_m]
        refine setLIntegral_congr_fun_ae (hZm_m hS) ?_
        filter_upwards [ae_of_ae_map hZm_m.aemeasurable hf_aem.ae_eq_mk] with x hx _
        exact hx
      filter_upwards [hmk_eq, hf_aem.ae_eq_mk] with z h1 h2
      exact h1.trans h2.symm
    filter_upwards [ae_all_iff.2 hsing] with z hz
    exact Measure.ext_of_singleton hz
  -- Evaluate `W_half (z, j)` and `m_fn (z, j)` on `GoodCurve O` fibers via Borel sets!
  have hGood_J : ∀ᵐ x ∂J, Zm x ∈ GoodCurve O := by
    filter_upwards [hJ.2.1, hZ_ae] with x hx hZ0
    have hgeo := hx.2.1.1
    rw [← hZ0]
    have hraw := prefixTo_eq_ofRaw_of_geometricTo hgeo
    have hmc : matchCost (Z x).rep (prefixRaw x.1.η 0 (x.1.exitTime V) hgeo.2.2.1 hgeo.1) = 0 := by
      have : Curve.ofRaw (Z x).rep = Curve.ofRaw (prefixRaw x.1.η 0 (x.1.exitTime V) hgeo.2.2.1 hgeo.1) := by
        rw [N17_2Chart.ofRaw_rep, ← hraw]
        rfl
      rw [← CurveBorel.dist_ofRaw, this, dist_self]
    have hstart : (Z x).rep 0 = pt 0 := by
      letI : MetricSpace Sph := CurveBorel.sphMetric
      have hdist0 : dist ((Z x).rep 0) (pt 0) = 0 := by
        refine le_antisymm ?_ dist_nonneg
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (by rw [hmc]; positivity : matchCost _ _ < 1 / ((n : ℝ) + 1))
        have hle1 := (CurveBorel.dist_le_sdist _ _).trans ((CurveBorel.le_mc _ _ e 0).trans he.le)
        rw [N1_2.orderIso_zero e] at hle1
        have hp0 : prefixRaw x.1.η 0 (x.1.exitTime V) hgeo.2.2.1 hgeo.1 0 = pt 0 := by simp [prefixRaw, prefixParam]
        rw [hp0] at hle1; linarith
      exact dist_eq_zero.1 hdist0
    have hsubV : x.1.trace (x.1.exitTime V) ⊆ closure (points V) := by
      rintro w (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure hV.1
      · rcases (Set.mem_Iic.1 hu).lt_or_eq with hlt | rfl
        · exact subset_closure (hx.1.2.1 u hlt)
        · have hlim : Tendsto x.1.η (𝓝[<] (x.1.exitTime V)) (𝓝 (x.1.η (x.1.exitTime V))) :=
            (hx.2.1.1.2.2.1 (x.1.exitTime V) (Set.mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
          exact mem_closure_of_tendsto hlim
            (eventually_nhdsWithin_of_forall fun u hu => hx.1.2.1 u hu)
    have hsub : (Z x).trace ⊆ pt '' closure (points O) := by
      have hZx : Z x = x.1.prefixTo (x.1.exitTime V) := rfl
      rw [hZx, hraw, N15_3G1Cut.trace_ofRaw, range_prefixRaw]
      exact image_mono (hsubV.trans (hVO.2.trans subset_closure))
    have hnontriv : ∃ q : ℚ, ∃ hq : (q : ℝ) ∈ unitInterval, (Z x).rep ⟨q, hq⟩ ≠ pt 0 := by
      have hnot_sub : ¬ x.1.trace (x.1.exitTime V) ⊆ closedBall (0 : ℂ) (Real.exp (x.1.exitTime V - 1)) := by
        intro hs
        have hcap := N22_1.capacity_le_log_radius (Real.exp_pos _) hs (hgeo.2.2.2 _ le_rfl).2.1.1
        rw [Real.log_exp] at hcap; linarith
      obtain ⟨w, hw_mem, hw_far⟩ := Set.not_subset.1 hnot_sub
      have hw_ne : w ≠ 0 := by
        intro h0; subst h0; simp [mem_closedBall] at hw_far
        linarith [Real.exp_pos (x.1.exitTime V - 1)]
      have htr : (Z x).trace = range (Z x).rep :=
        (congrArg Curve.trace (N17_2Chart.ofRaw_rep (Z x))).symm.trans (N15_3G1Cut.trace_ofRaw _)
      have hfin : (Z x).finiteTrace = x.1.trace (x.1.exitTime V) := prefixTo_finiteTrace_eq hgeo
      have hw' : w ∈ (Z x).finiteTrace := by rw [hfin]; exact hw_mem
      obtain ⟨u, hu⟩ : pt w ∈ range (Z x).rep := by rw [← htr]; exact hw'
      have hune : (Z x).rep u ≠ pt 0 := fun h0 => hw_ne (OnePoint.coe_injective (hu.symm.trans h0))
      have hopen : IsOpen ((Z x).rep ⁻¹' {pt 0}ᶜ) := isOpen_compl_singleton.preimage (Z x).rep.continuous
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen u hune
      have hlt : max 0 ((u : ℝ) - ε / 2) < min 1 ((u : ℝ) + ε / 2) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith [u.2.2]⟩, ⟨by linarith [u.2.1], by linarith⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hqI : (q : ℝ) ∈ unitInterval := ⟨(le_max_left 0 _).trans hq1.le, hq2.le.trans (min_le_left 1 _)⟩
      refine ⟨q, hqI, hball ?_⟩
      change |(q : ℝ) - (u : ℝ)| < ε
      rw [abs_lt]
      have h1 := (le_max_right 0 ((u : ℝ) - ε / 2)).trans_lt hq1
      have h2 := hq2.trans_le (min_le_right 1 ((u : ℝ) + ε / 2))
      constructor <;> linarith
    exact ⟨hstart, hsub, hnontriv⟩
  have hGood_zm : ∀ᵐ z ∂J.map Zm, z ∈ GoodCurve O :=
    (ae_map_iff hZm_m.aemeasurable (measurableSet_goodCurve hO.2.2.1)).2 hGood_J
  -- Borel set `E_half ⊆ Curve × ℤ` where `W_half y = exp ((p.r / 2) * plateB m g (m_fn y) - (p.r / 2)^2 * plateQ / 2)`.
  let E_half : Set (Curve × ℤ) :=
    {y | W_half y = ENNReal.ofReal (Real.exp ((p.r / 2) * plateB m g (m_fn y) -
      (p.r / 2) ^ 2 * plateQ U y.1.finiteTrace g / 2))}
  have hE_half_m : MeasurableSet E_half := by
    have hB_m : Measurable (fun y : Curve × ℤ => plateB m g (m_fn y)) :=
      (measurable_distOn_apply (asTest U (negLap g))).comp ((measurable_sub_fld _).comp hm_fn_m)
    have hQ_m : Measurable (fun y : Curve × ℤ => plateQ U y.1.finiteTrace g) :=
      (measurable_plateQ_curve hu.1 hg).comp measurable_fst
    exact measurableSet_eq_fun hW_half_m
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((hB_m.const_mul (p.r / 2)).sub ((hQ_m.const_mul ((p.r / 2) ^ 2)).div_const 2))))
  have hE_half_J : ∀ᵐ x ∂J, ZNm x ∈ E_half := by
    filter_upwards [hCond_ZN, hGood_J, hZ_ae, hM_eq] with x ⟨ν, hν, hZν, hKeq⟩ hG hZ0 hMx
    letI := hν
    have hprops := goodCurve_capacity_props hu.1 hu.2.2.1 hg hG
    let K_tr := (Zm x).finiteTrace
    have hKcl : IsClosed K_tr := isClosed_finiteTrace (Zm x)
    let A : Window := win (points U \ K_tr)
    have hA_pts : points A = points U \ K_tr := (U.isOpen.sdiff hKcl).interior_eq
    have hAU : A ≤ U := fun z hz => by
      have h' : z ∈ points A := hz
      rw [hA_pts] at h'
      exact h'.1
    have hZν' : IsZBGFFExtOn A U id ν := by
      change IsZBGFFExtOn (win (points U \ (Zm x).finiteTrace)) U id ν
      first | exact hZν | (rw [← hZ0]; exact hZν)
    simp only [E_half, W_half, Set.mem_setOf_eq]
    rw [hKeq, show M x = m_fn (ZNm x) from hMx]
    exact integral_plateDensity_cond hu.1 hAU hKcl hA_pts hprops.2.1 (p.r / 2) hZν' (m_fn (ZNm x))
  have hE_half_comp : ∀ᵐ z ∂J.map Zm, ∀ᵐ j ∂ν_N z, (z, j) ∈ E_half := by
    have h1 : ∀ᵐ y ∂(J.map Zm) ⊗ₘ ν_N, y ∈ E_half := by
      rw [hcomp_N]
      exact (ae_map_iff hZNm_m.aemeasurable hE_half_m).2 hE_half_J
    exact (Measure.ae_compProd_iff hE_half_m).1 h1
  -- Also `ν_post z` is concentrated on `{(j, m_fn (z, j))}` for `(J.map Zm)`-a.e. `z`!
  have hPost_graph : ∀ᵐ z ∂J.map Zm, ∀ᵐ y ∂ν_post z, y.2 = m_fn (z, y.1) := by
    let E_gr : Set (Curve × (ℤ × Fld U)) := {w | w.2.2 = m_fn (w.1, w.2.1)}
    have hE_gr_m : MeasurableSet E_gr :=
      measurableSet_fld_eq measurable_snd.snd (hm_fn_m.comp (measurable_fst.prodMk measurable_snd.fst))
    have hJ_gr : ∀ᵐ x ∂J, (Zm x, (Nm x, M x)) ∈ E_gr := by
      filter_upwards [hM_eq] with x hx; exact hx
    have hGiven_m : Given J Zm (fun x => (Nm x, M x)) ν_post :=
      RMk.given_congr hGiven_post hZ_ae (by filter_upwards [hN_ae] with x hx; exact Prod.ext hx rfl)
    -- Using `hGiven_m`, `(J.map Zm) ⊗ₘ ν_post = J.map (fun x => (Zm x, (Nm x, M x)))` on rectangles,
    -- hence `∫⁻ z, ν_post z {y | y.2 ≠ m_fn (z, y.1)} ∂(J.map Zm) = J {x | M x ≠ m_fn (Zm x, Nm x)} = 0`!
    have hzero : J {x | (Zm x, (Nm x, M x)) ∉ E_gr} = 0 := ae_iff.1 hJ_gr
    have hcomp_p := compProd_map_condDistrib hZm_m.aemeasurable (hNm_m.prodMk hGG_M.1.measurable_mk).aemeasurable (μ := J)
    -- Let `K_p := condDistrib (Nm, M_mk) Zm J`; then `K_p z = ν_post z` a.e.
    let Mm : ExitPair U → Fld U := hGG_M.1.mk M
    have hMm_m : Measurable Mm := hGG_M.1.measurable_mk
    have hM_ae_mk : M =ᵐ[J] Mm := hGG_M.1.ae_eq_mk
    let K_p : Kernel Curve (ℤ × Fld U) := condDistrib (fun x => (Nm x, Mm x)) Zm J
    have hKp_eq : ∀ᵐ z ∂J.map Zm, K_p z = ν_post z := by
      have hG1 : Given J Zm (fun x => (Nm x, Mm x)) K_p :=
        given_condDistrib hZm_m.aemeasurable (hNm_m.prodMk hMm_m).aemeasurable
      have hG2 : Given J Zm (fun x => (Nm x, Mm x)) ν_post :=
        RMk.given_congr hGiven_m EventuallyEq.rfl (hM_ae_mk.mono fun x hx => Prod.ext rfl hx)
      have hrect : ∀ B : Set (ℤ × Fld U), MeasurableSet B →
          ∀ᵐ z ∂J.map Zm, K_p z B = ν_post z B := by
        intro B hB
        have hf_aem : AEMeasurable (fun z => ν_post z B) (J.map Zm) :=
          (Measure.measurable_coe hB).comp_aemeasurable hG2.2.2.1
        have hmk : ∀ᵐ z ∂J.map Zm, K_p z B = hf_aem.mk _ z := by
          refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
            (Kernel.measurable_coe K_p hB) hf_aem.measurable_mk (fun S hS _ => ?_)
          rw [setLIntegral_map hS (Kernel.measurable_coe K_p hB) hZm_m,
            ← hG1.2.2.2.2 S B hS hB, hG2.2.2.2.2 S B hS hB,
            setLIntegral_map hS hf_aem.measurable_mk hZm_m]
          refine setLIntegral_congr_fun_ae (hZm_m hS) ?_
          filter_upwards [ae_of_ae_map hZm_m.aemeasurable hf_aem.ae_eq_mk] with x hx _
          exact hx
        filter_upwards [hmk, hf_aem.ae_eq_mk] with z h1 h2; exact h1.trans h2.symm
      -- Equality on the countable π-system generating `ℤ × Fld U` via `embeddingReal`:
      let e := embeddingReal (ℤ × Fld U)
      have he := measurableEmbedding_embeddingReal (ℤ × Fld U)
      have hq : ∀ q : ℚ, ∀ᵐ z ∂J.map Zm, K_p z (e ⁻¹' Iic (q : ℝ)) = ν_post z (e ⁻¹' Iic (q : ℝ)) :=
        fun q => hrect _ (he.measurable measurableSet_Iic)
      filter_upwards [ae_all_iff.2 hq, hG2.2.2.2.1] with z hz hprob
      letI := hprob
      have hmap_e : (K_p z).map e = (ν_post z).map e := by
        refine ext_of_generate_finite (⋃ q : ℚ, {Iic (q : ℝ)})
          (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
          Real.isPiSystem_Iic_rat (fun s hs => ?_) ?_
        · obtain ⟨q, hq'⟩ := mem_iUnion.1 hs
          rw [mem_singleton_iff] at hq'
          subst hq'
          rw [Measure.map_apply he.measurable measurableSet_Iic,
            Measure.map_apply he.measurable measurableSet_Iic]
          exact hz q
        · rw [Measure.map_apply he.measurable MeasurableSet.univ,
            Measure.map_apply he.measurable MeasurableSet.univ,
            preimage_univ, measure_univ, measure_univ]
      ext B hB
      have h1 : (K_p z).map e (e '' B) = K_p z B := by
        rw [Measure.map_apply he.measurable (he.measurableSet_image.2 hB),
          he.injective.preimage_image]
      have h2 : (ν_post z).map e (e '' B) = ν_post z B := by
        rw [Measure.map_apply he.measurable (he.measurableSet_image.2 hB),
          he.injective.preimage_image]
      rw [← h1, hmap_e, h2]
    have hKp_gr : ∀ᵐ z ∂J.map Zm, ∀ᵐ y ∂K_p z, y.2 = m_fn (z, y.1) := by
      have h1 : ∀ᵐ w ∂(J.map Zm) ⊗ₘ K_p, w ∈ E_gr := by
        rw [hcomp_p]
        refine (ae_map_iff (hZm_m.prodMk (hNm_m.prodMk hMm_m)).aemeasurable hE_gr_m).2 ?_
        filter_upwards [hM_eq, hM_ae_mk] with x h1 h2
        change Mm x = m_fn (Zm x, Nm x)
        rw [← h2, h1]
        rfl
      exact (Measure.ae_compProd_iff hE_gr_m).1 h1
    filter_upwards [hKp_eq, hKp_gr] with z h1 h2
    rwa [← h1]
  -- Step 3: On every good fiber `z`, prove `ENNReal.ofReal (exp (p.r^2 * c / 8)) * (1 - ν_N z {k_hat z}) ≤ ∑' j, ν_N z {j} * W_half (z, j)`.
  have hPointwise : ∀ᵐ z ∂J.map Zm,
      ENNReal.ofReal (Real.exp (p.r ^ 2 * plateQ U z.finiteTrace g / 8)) * (1 - ν_N z {k_hat z}) ≤
        ∑' j : ℤ, ν_N z {j} * W_half (z, j) := by
    have hBank_zm : ∀ᵐ z ∂J.map Zm, BankLaw (p.r) m g z.finiteTrace (ν_post z) :=
      hmap_Z ▸ hBank_ae
    filter_upwards [hGood_zm, hBank_zm, hν_N_eq, hE_half_comp, hPost_graph] with z hGz hBank hνeq hEhalf hGr
    have hprops := goodCurve_capacity_props hu.1 hu.2.2.1 hg hGz
    set c : ℝ := capacity U z.finiteTrace
    have hc_pos : 0 < c := hprops.2.2.1
    rw [hprops.2.2.2.1]
    obtain ⟨_, _, hLaw_all⟩ := hBank
    obtain ⟨M₀, hM₀_ae, hpos_j, hLaw0⟩ := hLaw_all 0
    -- Identify `ν_N z = discreteLaw p.r (plateB m g M₀) c`.
    have hν_disc : ν_N z = discreteLaw p.r (plateB m g M₀) c := by
      rw [hνeq]
      have hsub0 : (fun y : ℤ × Fld U => y.1 - (0 : ℤ)) = Prod.fst := by funext y; simp
      simpa [hsub0] using hLaw0.2
    -- Identify `m_fn (z, j) = M₀ + (p.r * j) • plateU U z.finiteTrace g` for every `j : ℤ`.
    have hm_lin : ∀ j : ℤ, m_fn (z, j) = M₀ + (p.r * (j : ℝ)) • plateU U z.finiteTrace g := by
      intro j
      have hpos_z : 0 < ν_post z {y | y.1 = j} := hpos_j j
      have hboth : ∀ᵐ y ∂ν_post z, y.2 = M₀ + (p.r * ((y.1 - 0 : ℤ) : ℝ)) • plateU U z.finiteTrace g ∧
          y.2 = m_fn (z, y.1) := hM₀_ae.and hGr
      have hex : ∃ y : ℤ × Fld U, y.1 = j ∧
          y.2 = M₀ + (p.r * ((y.1 - 0 : ℤ) : ℝ)) • plateU U z.finiteTrace g ∧
          y.2 = m_fn (z, y.1) := by
        by_contra hno
        push_neg at hno
        have hsub : {y : ℤ × Fld U | y.1 = j} ⊆
            {y | ¬ (y.2 = M₀ + (p.r * ((y.1 - 0 : ℤ) : ℝ)) • plateU U z.finiteTrace g ∧
              y.2 = m_fn (z, y.1))} := fun y hy h => hno y hy h.1 h.2
        exact hpos_z.ne' (measure_mono_null hsub (ae_iff.1 hboth))
      obtain ⟨y, hy1, hy2, hy3⟩ := hex
      rw [← hy1, ← hy3, hy2]
      simp
    -- Also `(z, j) ∈ E_half` for EVERY `j : ℤ` since `0 < ν_N z {j}`!
    have hEhalf_all : ∀ j : ℤ, W_half (z, j) =
        ENNReal.ofReal (Real.exp ((p.r / 2) * plateB m g (m_fn (z, j)) - (p.r / 2) ^ 2 * c / 2)) := by
      intro j
      have hj_pos : 0 < ν_N z {j} := by
        rw [hνeq, Measure.map_apply measurable_fst (measurableSet_singleton j)]
        exact hpos_j j
      have hmem : (z, j) ∈ E_half := by
        by_contra hnot
        have hsub : ({j} : Set ℤ) ⊆ {i : ℤ | (z, i) ∉ E_half} := by rintro i rfl; exact hnot
        exact hj_pos.ne' (measure_mono_null hsub (ae_iff.1 hEhalf))
      simp only [E_half, Set.mem_setOf_eq] at hmem
      rwa [hprops.2.2.2.1] at hmem
    -- Now check term-by-term identity `ν_N z {j} * W_half (z, j) = ofReal (exp (p.r^2 * c / 8)) * ofReal (√(p_j * p_{j-1}))`.
    let pj : ℤ → ℝ := fun j => (ν_N z {j}).toReal
    let B₀ : ℝ := plateB m g M₀
    have hB_lin : ∀ j : ℤ, plateB m g (m_fn (z, j)) = B₀ + p.r * c * (j : ℝ) := fun j => by
      unfold plateB B₀
      rw [hm_lin j]
      have h1 : M₀ + (p.r * (j : ℝ)) • plateU U z.finiteTrace g - regular U m =
          (M₀ - regular U m) + (p.r * (j : ℝ)) • plateU U z.finiteTrace g := by abel
      rw [h1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hprops.2.2.2.2]
      unfold plateB
      ring
    have hterm : ∀ j : ℤ,
        ν_N z {j} * W_half (z, j) =
          ENNReal.ofReal (Real.exp (p.r ^ 2 * c / 8)) * ENNReal.ofReal (Real.sqrt (pj j * pj (j - 1))) := by
      intro j
      have hratio : pj (j - 1) = pj j * Real.exp (p.r * (B₀ + p.r * c * (j : ℝ)) - p.r ^ 2 * c / 2) := by
        -- From `hν_disc : ν_N z = discreteLaw p.r B₀ c`:
        let w := weight (Measure.count : Measure ℤ) (discreteGaussian p.r B₀ c)
        have hw_sing : ∀ i : ℤ, w {i} = ENNReal.ofReal (discreteGaussian p.r B₀ c i) := fun i => by
          unfold w weight; rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton]; simp
        have hZ_ne0 : w univ ≠ 0 := by
          intro h0
          have h1 := congrArg (fun ν : Measure ℤ => ν univ) hν_disc
          rw [measure_univ] at h1; unfold discreteLaw normalize at h1
          rw [Measure.smul_apply, smul_eq_mul, show w univ = 0 from h0, mul_zero] at h1
          exact one_ne_zero h1
        have hZ_neTop : w univ ≠ ∞ := by
          intro htop
          have h1 := congrArg (fun ν : Measure ℤ => ν univ) hν_disc
          rw [measure_univ] at h1; unfold discreteLaw normalize at h1
          rw [Measure.smul_apply, smul_eq_mul, show w univ = ∞ from htop, ENNReal.inv_top, zero_mul] at h1
          exact one_ne_zero h1
        have hpj_eq : ∀ i : ℤ, pj i = discreteGaussian p.r B₀ c i / (w univ).toReal := fun i => by
          dsimp only [pj]; rw [hν_disc]; unfold discreteLaw normalize
          rw [Measure.smul_apply, smul_eq_mul, hw_sing i, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ENNReal.toReal_ofReal (show 0 ≤ discreteGaussian p.r B₀ c i by unfold discreteGaussian; positivity),
            div_eq_inv_mul]
        rw [hpj_eq (j - 1), hpj_eq j, div_mul_eq_mul_div]
        congr 1
        unfold discreteGaussian
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      have hpj_nonneg : 0 ≤ pj j := ENNReal.toReal_nonneg
      have hsqrt : Real.sqrt (pj j * pj (j - 1)) =
          pj j * Real.exp ((p.r / 2) * (B₀ + p.r * c * (j : ℝ)) - p.r ^ 2 * c / 4) := by
        rw [hratio, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpj_nonneg]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1; ring
      rw [hEhalf_all j, hB_lin j, ← ENNReal.ofReal_toReal (measure_ne_top (ν_N z) {j}),
        ← ENNReal.ofReal_mul hpj_nonneg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hsqrt]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    simp_rw [hterm, ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    have hunim := unimodal_mode_error_le_affinity hr_pos hc_pos hν_disc
    have h1sub : 1 - ν_N z {k_hat z} = ENNReal.ofReal (1 - pj (k_hat z)) := by
      have hle1 : ν_N z {k_hat z} ≤ 1 := by
        rw [← measure_univ (μ := ν_N z)]; exact measure_mono (subset_univ _)
      have hne_top : 1 - ν_N z {k_hat z} ≠ ∞ :=
        ne_of_lt ((tsub_le_self).trans_lt ENNReal.one_lt_top)
      rw [← ENNReal.ofReal_toReal hne_top,
        ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [h1sub]
    calc ENNReal.ofReal (1 - pj (k_hat z))
        ≤ ENNReal.ofReal (∑' j : ℤ, Real.sqrt (pj j * pj (j - 1))) := ENNReal.ofReal_le_ofReal hunim
      _ ≤ ∑' j : ℤ, ENNReal.ofReal (Real.sqrt (pj j * pj (j - 1))) := by
          by_cases hs : Summable (fun j : ℤ => Real.sqrt (pj j * pj (j - 1)))
          · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _) hs]
          · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact zero_le
  -- Step 4: Integrate `hPointwise` over `S_C := {z | C ≤ plateQ U z.finiteTrace g}` to get the tail bound!
  let S_C : Set Curve := {z | C ≤ plateQ U z.finiteTrace g}
  have hSC_m : MeasurableSet S_C := measurableSet_le measurable_const (measurable_plateQ_curve hu.1 hg)
  have hEvt_eq : ({x : ExitPair U | N x ≠ k_hat (Z x) ∧ C ≤ capacity U (Z x).finiteTrace} : Set (ExitPair U)) =ᵐ[J]
      {x : ExitPair U | Zm x ∈ S_C ∧ Nm x ≠ k_hat (Zm x)} := by
    filter_upwards [hZ_ae, hN_ae, hGood_J] with x hZ0 hN0 hGz
    have hprops := goodCurve_capacity_props hu.1 hu.2.2.1 hg hGz
    simp only [mem_setOf_eq, S_C]
    rw [hZ0, hN0, ← hprops.2.2.2.1]
    first | tauto | exact propext and_comm
  have hEvt_m : MeasurableSet {x : ExitPair U | Zm x ∈ S_C ∧ Nm x ≠ k_hat (Zm x)} :=
    (hZm_m hSC_m).inter (measurableSet_eq_fun hNm_m (hk_hat_m.comp hZm_m)).compl
  have hJ_evt : J {x | Zm x ∈ S_C ∧ Nm x ≠ k_hat (Zm x)} =
      ∫⁻ z in S_C, (1 - ν_N z {k_hat z}) ∂(J.map Zm) := by
    let E_ne : Set (Curve × ℤ) := {y | y.1 ∈ S_C ∧ y.2 ≠ k_hat y.1}
    have hE_ne_m : MeasurableSet E_ne :=
      (hSC_m.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd (hk_hat_m.comp measurable_fst)).compl
    have h1 : J {x | Zm x ∈ S_C ∧ Nm x ≠ k_hat (Zm x)} = (J.map ZNm) E_ne := by
      rw [Measure.map_apply hZNm_m hE_ne_m]; rfl
    rw [h1, ← hcomp_N, Measure.compProd_apply hE_ne_m, ← lintegral_indicator hSC_m]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S_C
    · rw [indicator_of_mem hz]
      have hsec : Prod.mk z ⁻¹' E_ne = ({k_hat z} : Set ℤ)ᶜ := by ext j; simp [E_ne, hz]
      rw [hsec, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ]
    · rw [indicator_of_notMem hz]
      have hsec : Prod.mk z ⁻¹' E_ne = ∅ := by ext j; simp [E_ne, hz]
      rw [hsec, measure_empty]
  have hBound_mul : ENNReal.ofReal (Real.exp (p.r ^ 2 * C / 8)) *
      J {x | N x ≠ k_hat (Z x) ∧ C ≤ capacity U (Z x).finiteTrace} ≤ 1 := by
    rw [measure_congr hEvt_eq, hJ_evt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ z in S_C, ENNReal.ofReal (Real.exp (p.r ^ 2 * C / 8)) * (1 - ν_N z {k_hat z}) ∂(J.map Zm)
        ≤ ∫⁻ z in S_C, ENNReal.ofReal (Real.exp (p.r ^ 2 * plateQ U z.finiteTrace g / 8)) *
            (1 - ν_N z {k_hat z}) ∂(J.map Zm) := by
          refine lintegral_mono_ae ((ae_restrict_iff' hSC_m).2 (ae_of_all _ fun z hz => ?_))
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
          have hC_le : C ≤ plateQ U z.finiteTrace g := hz
          nlinarith [sq_nonneg p.r]
      _ ≤ ∫⁻ z in S_C, (∑' j : ℤ, ν_N z {j} * W_half (z, j)) ∂(J.map Zm) :=
          lintegral_mono_ae (ae_restrict_of_ae hPointwise)
      _ ≤ ∫⁻ z, (∑' j : ℤ, ν_N z {j} * W_half (z, j)) ∂(J.map Zm) :=
          setLIntegral_le_lintegral _ _
      _ = 1 := hTotal_dis
  have hExp_pos : 0 < Real.exp (p.r ^ 2 * C / 8) := Real.exp_pos _
  have hInv : (ENNReal.ofReal (Real.exp (p.r ^ 2 * C / 8)))⁻¹ =
      ENNReal.ofReal (Real.exp (-(p.r ^ 2 * C / 8))) := by
    rw [Real.exp_neg]
    exact (ENNReal.ofReal_inv_of_pos hExp_pos).symm
  calc J {x | N x ≠ k_hat (Z x) ∧ C ≤ capacity U (Z x).finiteTrace}
      = (ENNReal.ofReal (Real.exp (p.r ^ 2 * C / 8)))⁻¹ *
          (ENNReal.ofReal (Real.exp (p.r ^ 2 * C / 8)) *
            J {x | N x ≠ k_hat (Z x) ∧ C ≤ capacity U (Z x).finiteTrace}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hExp_pos).ne' ENNReal.ofReal_ne_top,
          one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (p.r ^ 2 * C / 8)))⁻¹ * 1 := mul_le_mul' le_rfl hBound_mul
    _ = ENNReal.ofReal (Real.exp (-(p.r ^ 2 * C / 8))) := by rw [mul_one, hInv]

/-! ### Discrete eventual limit and Clause 2 (`Recovers` on `{divergent U (Z y)}`) -/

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
        ENNReal.ofReal (Real.exp (-(p.r ^ 2 * C / 8))) :=
  exists_mode_bound_seed (flow_seed_good hk) (flow_seed_r_pos hk) hu hV hO hVO hg hUniq

/-- Explicit Borel-measurable eventual limit of a sequence of `ℤ`-valued functions. -/
def evLim {α : Type*} (f : ℕ → α → ℤ) (x : α) : ℤ :=
  if h : ∃ M : ℕ, ∀ m ≥ M, f m x = f M x then f (Nat.find h) x else 0

theorem evLim_eq_of_eventually {α : Type*} {f : ℕ → α → ℤ} {x : α} {a : ℤ}
    (h : ∀ᶠ m in atTop, f m x = a) : evLim f x = a := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h
  have hex : ∃ M : ℕ, ∀ m ≥ M, f m x = f M x := ⟨M₀, fun m hm => (hM₀ m hm).trans (hM₀ M₀ le_rfl).symm⟩
  rw [evLim, dif_pos hex]
  set M₁ := Nat.find hex
  have hM₁ : ∀ m ≥ M₁, f m x = f M₁ x := Nat.find_spec hex
  have hboth := hM₁ (max M₀ M₁) (le_max_right _ _)
  rw [← hboth, hM₀ (max M₀ M₁) (le_max_left _ _)]

theorem measurable_evLim {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℤ}
    (hf : ∀ n, Measurable (f n)) : Measurable (evLim f) := by
  let stab (M : ℕ) : Set α := ⋂ m : ℕ, ⋂ _ : M ≤ m, {x | f m x = f M x}
  have hstab_m : ∀ M, MeasurableSet (stab M) := fun M =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hf m) (hf M)
  let firstStab (M : ℕ) : Set α := stab M ∩ ⋂ k : ℕ, ⋂ _ : k < M, (stab k)ᶜ
  have hfirst_m : ∀ M, MeasurableSet (firstStab M) := fun M =>
    (hstab_m M).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hstab_m k).compl)
  refine measurable_to_countable' fun a => ?_
  have heq : evLim f ⁻¹' {a} =
      (⋃ M : ℕ, firstStab M ∩ {x | f M x = a}) ∪
      (if a = 0 then (⋃ M : ℕ, stab M)ᶜ else ∅) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq,
      mem_compl_iff]
    by_cases hex : ∃ M : ℕ, ∀ m ≥ M, f m x = f M x
    · have hmem_u : ∃ M : ℕ, x ∈ stab M := by
        obtain ⟨M, hM⟩ := hex; exact ⟨M, by simpa [stab] using hM⟩
      have hnot_c : ¬ (x ∈ if a = 0 then (⋃ M : ℕ, stab M)ᶜ else ∅) := by
        split_ifs <;> simp [hmem_u]
      rw [evLim, dif_pos hex]
      constructor
      · intro hfa
        refine Or.inl ⟨Nat.find hex, ⟨?_, ?_⟩, hfa⟩
        · simpa [stab] using Nat.find_spec hex
        · simp only [mem_iInter, mem_compl_iff]
          intro k hk hsk
          have hkx : ∀ m ≥ k, f m x = f k x := by simpa [stab] using hsk
          exact Nat.find_min hex hk hkx
      · rintro (⟨M, ⟨hM, hmin⟩, hfa⟩ | hcontra)
        · have hM_ex : ∀ m ≥ M, f m x = f M x := by simpa [stab] using hM
          have hfind_eq : Nat.find hex = M := by
            apply le_antisymm (Nat.find_min' hex hM_ex)
            by_contra! hlt
            have hspec : x ∈ stab (Nat.find hex) := by simpa [stab] using Nat.find_spec hex
            have hnot := (mem_iInter.1 (mem_iInter.1 hmin (Nat.find hex))) hlt
            exact hnot hspec
          rw [hfind_eq]; exact hfa
        · exact absurd hcontra hnot_c
    · rw [evLim, dif_neg hex]
      have hnot_s : ∀ M, x ∉ stab M := fun M hM => hex ⟨M, by simpa [stab] using hM⟩
      constructor
      · intro ha0; refine Or.inr ?_; subst ha0; simp [hnot_s]
      · rintro (⟨M, ⟨hM, _⟩, _⟩ | h0)
        · exact absurd hM (hnot_s M)
        · by_cases ha0 : a = 0
          · exact ha0.symm
          · simp [ha0] at h0
  rw [heq]
  refine (MeasurableSet.iUnion fun M => (hfirst_m M).inter (measurableSet_eq_fun (hf M) measurable_const)).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hstab_m).compl
  · exact MeasurableSet.empty

/-- **Main Stage 5 theorem (Clause 2 of `IGBlueprint.n26_1` under `ExitUniquePremise`).** -/
theorem recovers_indices_of_seed {p : Seed} (hp : p.good) (hr_pos : 0 < p.r) {U : Window} {m : ℂ → ℝ}
    (hu : properData U m) (hUniq : ExitUniquePremise p U m)
    {V : ℕ → Window} (hV : Exhausts U V)
    {J : Measure (MaxPair U)} (hJ : Maximal p U m V J) :
    let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
    Recovers (J.restrict {y | divergent U (Z y)}) Z
      (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) := by
  haveI := hJ.1
  let Z : MaxPair U → OpenPath := fun y i => (y.1 i).exitPath (V i)
  let N_idx : MaxPair U → ℕ → ℤ := fun y i => (y.1 i).index ((y.1 i).exitTime (V i))
  -- Step 1: For every level `n : ℕ`, construct a plateau `g_n` of `closure (points (V (n + 1)))` in `U`,
  -- a mode estimator `k_hat n : Curve → ℤ`, and a Borel decoder `dec n : Curve → ℝ × PlaneRay`.
  have hplat_ex : ∀ n : ℕ, ∃ g : ℂ → ℝ, plateau (closure (points (V (n + 1)))) U g 1 := by
    intro n
    have hO := (hV.1 (n + 1)).1
    obtain ⟨δ, hδ, hδU⟩ := hO.2.2.1.exists_cthickening_subset_open U.isOpen hO.2.2.2
    obtain ⟨g, hg, _, _⟩ := exists_seam_plateau hO.2.2.1 subset_rfl (half_pos hδ)
      (by linarith : δ / 2 < δ) ((thickening_subset_cthickening δ _).trans hδU)
    exact ⟨g, hg⟩
  choose g_seq hg_seq using hplat_ex
  have hmode_ex : ∀ n : ℕ, ∃ k_hat : Curve → ℤ, Measurable k_hat ∧
      ∀ C : ℝ, (exitJoint p m (V n) U) {x | x.1.index (x.1.exitTime (V n)) ≠ k_hat (x.1.exitPath (V n)) ∧
          C ≤ capacity U (x.1.exitPath (V n)).finiteTrace} ≤
        ENNReal.ofReal (Real.exp (-(p.r ^ 2 * C / 8))) :=
    fun n => exists_mode_bound_seed hp hr_pos hu (hV.1 n).1 (hV.1 (n + 1)).1 (hV.1 n).2 (hg_seq n) hUniq
  choose k_hat hk_hat_m hk_hat_bound using hmode_ex
  have hdec_ex : ∀ n : ℕ, Recovers (exitJoint p m (V n) U)
      (fun x => x.1.exitPath (V n))
      (fun x => (x.1.exitTime (V n), x.1.noLift (x.1.exitTime (V n)))) := fun n =>
    recovers_noLift_of_prefix (exitJoint_spec_of_premise hUniq (hV.1 n).1)
      (exitJoint_passive_ae hp hu (hV.1 n).1 (hV.1 (n + 1)).1 (hV.1 n).2 hUniq)
      (geometricExit_to_exitStop (exitTime_geometricExit (exitJoint_spec_of_premise hUniq (hV.1 n).1)))
  choose hZ_aem_n dec hdec_m hdec_ae using hdec_ex
  -- Measurability of `Z : MaxPair U → OpenPath` under `J`.
  have hZ_aem : AEMeasurable Z J := by
    refine AEMeasurable.of_eval fun n => ?_
    have hlaw := hJ.2.2 n
    have hcomp : (fun y : MaxPair U => Z y n) = (fun x : ExitPair U => x.1.exitPath (V n)) ∘
        (fun y : MaxPair U => (y.1 n, y.2)) := rfl
    rw [hcomp]
    exact (hlaw.2 ▸ hZ_aem_n n).comp_aemeasurable hlaw.1
  -- Step 2: Winding difference transport `Δ n i : Curve → ℤ` (for `i ≤ n`).
  let Δ : ℕ → ℕ → Curve → ℤ := fun n i c =>
    turnIndex ((planeContinuous (dec n c).2).U ((planeContinuous (dec n c).2).exitTime (V i)))
  have hΔ_m : ∀ n i, Measurable (Δ n i) := fun n i => by
    let R : Curve → PlaneRay := fun c => planeContinuous (dec n c).2
    have hR : Measurable R := measurable_planeContinuous.comp (measurable_snd.comp (hdec_m n))
    have hcR : ∀ c, R c ∈ planeCont := fun c => planeContinuous_cont _
    have ht_m : Measurable (fun c => (R c).exitTime (V i)) :=
      (N22_1.measurable_exitTime_version (V i)).comp (measurable_snd.comp (hdec_m n))
    exact measurable_turnIndex.comp (measurable_planeEval hR hcR ht_m).1
  -- Verify `J`-a.e. consistency across all `i ≤ n`: `N_idx y i = N_idx y n + Δ n i (Z y n)` and
  -- `capacity U (Z y n).finiteTrace = plateQ U (Z y n).finiteTrace (g_seq n)` and monotone traces!
  have hCoord_J : ∀ n : ℕ, ∀ᵐ y ∂J,
      (y.1 n) ∈ planeCont ∧ (y.1 n).stoppedAt (V n) ∧ (y.1 n).admissibleTo ((y.1 n).exitTime (V n)) ∧
      dec n (Z y n) = ((y.1 n).exitTime (V n), (y.1 n).noLift ((y.1 n).exitTime (V n))) ∧
      (Z y n).finiteTrace = (y.1 n).trace ((y.1 n).exitTime (V n)) ∧
      capacity U (Z y n).finiteTrace = plateQ U (Z y n).finiteTrace (g_seq n) := by
    intro n
    have hlaw := hJ.2.2 n
    have hspec := exitJoint_spec_of_premise hUniq (hV.1 n).1
    have hcont := exit_continuous hspec
    have hpair : ∀ᵐ x ∂exitJoint p m (V n) U,
        x.1 ∈ planeCont ∧ x.1.stoppedAt (V n) ∧ x.1.admissibleTo (x.1.exitTime (V n)) ∧
        dec n (x.1.exitPath (V n)) = (x.1.exitTime (V n), x.1.noLift (x.1.exitTime (V n))) ∧
        (x.1.exitPath (V n)).finiteTrace = x.1.trace (x.1.exitTime (V n)) ∧
        capacity U (x.1.exitPath (V n)).finiteTrace = plateQ U (x.1.exitPath (V n)).finiteTrace (g_seq n) := by
      filter_upwards [hcont, hspec.2.1, hdec_ae n] with x hcx hgx hdx
      have hgeo := hgx.2.1.1
      have hfin := prefixTo_finiteTrace_eq hgeo
      have hsubV : x.1.trace (x.1.exitTime (V n)) ⊆ closure (points (V n)) := by
        rintro w (rfl | ⟨u, hu, rfl⟩)
        · exact subset_closure (hV.1 n).1.1
        · rcases (Set.mem_Iic.1 hu).lt_or_eq with hlt | rfl
          · exact subset_closure (hgx.1.2.1 u hlt)
          · have hlim : Tendsto x.1.η (𝓝[<] (x.1.exitTime (V n))) (𝓝 (x.1.η (x.1.exitTime (V n)))) :=
              (hgeo.2.2.1 (x.1.exitTime (V n)) (Set.mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
            exact mem_closure_of_tendsto hlim
              (eventually_nhdsWithin_of_forall fun u hu => hgx.1.2.1 u hu)
      have hsubO : x.1.trace (x.1.exitTime (V n)) ⊆ closure (points (V (n + 1))) :=
        hsubV.trans ((hV.1 n).2.2.trans subset_closure)
      have hplat : plateau (x.1.trace (x.1.exitTime (V n))) U (g_seq n) 1 :=
        ⟨(hg_seq n).1, (hg_seq n).2.1, (hg_seq n).2.2.1, by
          obtain ⟨W₀, hW₀, hOW₀, hone⟩ := (hg_seq n).2.2.2
          exact ⟨W₀, hW₀, hsubO.trans hOW₀, hone⟩⟩
      have hcl := isClosed_trace x.1 _ hgeo.1 hgeo.2.2.1
      have hQ := plateQ_eq_capacity hu.1 hcl hplat
      exact ⟨hcx, hgx.1, hgx.2.1, hdx, hfin, hfin.symm ▸ hQ.symm⟩
    exact ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hpair)
  have hmono_V : Monotone (fun n => points (V n)) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hV.1 n).2.2
  have hTrans : ∀ᵐ y ∂J, ∀ i n : ℕ, i ≤ n →
      N_idx y i = N_idx y n + Δ n i (Z y n) ∧
      capacity U (Z y i).finiteTrace ≤ capacity U (Z y n).finiteTrace := by
    filter_upwards [ae_all_iff.2 hCoord_J, hJ.2.1] with y hC hCons
    have hNested : ∀ i n, i ≤ n → (y.1 n).exitRay (V i) = y.1 i := by
      intro i n hin
      induction n with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero hin; exact (hCons 0).1.2.2
      | succ n ih =>
        rcases eq_or_lt_of_le hin with rfl | hlt
        · exact (hCons (n + 1)).1.2.2
        · have hin' : i ≤ n := Nat.lt_succ_iff.mp hlt
          have hh := N22_1.exitRay_nested (e := y.1 (n + 1)) (V := V i) (O := V n) (W := V (n + 1))
            (hV.1 i).1.1 (hV.1 n).1.1 (hmono_V hin') (hmono_V (Nat.le_succ n))
            (hCons (n + 1)).1 (hC (n + 1)).1.1.2 (hC (n + 1)).2.2.1.1.1
          rw [(hCons n).2] at hh
          exact hh.symm.trans (ih hin')
    intro i n hin
    have hnest := hNested i n hin
    set e := y.1 n
    set tn := e.exitTime (V n)
    set ti := e.exitTime (V i)
    obtain ⟨hti_le, hti_eq, _⟩ := N22_1.stoppedAt_restrict (hV.1 i).1.1 (hmono_V hin)
      (hC n).2.1 (hC n).1.1.2 (hC n).2.2.1.1.1
    -- `y.1 i = e.exitRay (V i)` has exitTime `ti` and `U ti = e.U ti`.
    have hyi_t : (y.1 i).exitTime (V i) = ti := by rw [← hnest]; exact hti_eq
    have hyi_idx : N_idx y i = e.index ti := by
      dsimp only [N_idx]; rw [hyi_t, ← hnest]
      unfold PlaneRay.exitRay PlaneRay.absolute
      rw [turnIndex_eq, turnIndex_eq]
      simp [min_self]
      change turnIndex (e.U (min ti ti)) = turnIndex (e.U ti)
      rw [min_self]
    -- Compute `Δ n i (Z y n) = e.index ti - e.index tn`.
    have hnl_c : e.noLift tn ∈ planeCont :=
      ⟨⟨continuous_const.add (((hC n).1.1.1.comp (continuous_id.min continuous_const)).sub continuous_const),
        (hC n).1.1.2.comp (continuous_const.min continuous_id)⟩,
        (hC n).1.2.comp (continuous_const.min continuous_id)⟩
    have hnl_t : (e.noLift tn).exitTime (V i) = ti := by
      -- Since `(e.noLift tn).η = e.η ∘ min tn` and `ti ≤ tn`, its exit time from `V i` equals `ti`.
      have hset : {s | (e.noLift tn).η s ∉ points (V i)} = {s | e.η (min tn s) ∉ points (V i)} := rfl
      have hhit_i : e.η ti ∉ points (V i) := by
        have := (hC i).2.1.1
        rw [hyi_t, ← hnest] at this
        change e.η (min ti ti) ∉ points (V i) at this
        rwa [min_self] at this
      have hprev_i : ∀ s < ti, e.η s ∈ points (V i) := fun s hs => by
        have := (hC i).2.1.2.1 s (by rwa [hyi_t])
        rw [← hnest] at this
        change e.η (min ti s) ∈ points (V i) at this
        rwa [min_eq_right hs.le] at this
      apply le_antisymm
      · exact csInf_le ⟨ti, fun s hs => by
          by_contra! hlt
          have hmin : min tn s = s := min_eq_right (hlt.le.trans hti_le)
          exact hs (by simpa [PlaneRay.noLift, hmin] using hprev_i s hlt)⟩
          (by
            change e.η (min tn ti) ∉ points (V i)
            rw [min_eq_right (show ti ≤ tn from hti_le)]
            exact hhit_i)
      · refine le_csInf ⟨ti, (by
            change e.η (min tn ti) ∉ points (V i)
            rw [min_eq_right (show ti ≤ tn from hti_le)]
            exact hhit_i)⟩ fun s hs => ?_
        by_contra! hlt
        have hmin : min tn s = s := min_eq_right (hlt.le.trans hti_le)
        exact hs (by simpa [PlaneRay.noLift, hmin] using hprev_i s hlt)
    have hΔ_val : Δ n i (Z y n) = e.index ti - e.index tn := by
      dsimp only [Δ]
      rw [(hC n).2.2.2.1, show planeContinuous (e.noLift tn) = e.noLift tn from by simp [planeContinuous, hnl_c],
        hnl_t]
      have hU_nl : (e.noLift tn).U ti = fracTurn (e.U ti) + ((e.index ti - e.index tn : ℤ) : ℝ) * fullTurn := by
        change fracTurn (e.U tn) + (e.U (min ti tn) - e.U tn) = _
        rw [min_eq_left hti_le]
        have hi1 := N22_1.index_spec e ti
        have hi2 := N22_1.index_spec e tn
        push_cast; linarith
      have hft_eq : fracTurn ((e.noLift tn).U ti) = fracTurn (e.U ti) := by
        rw [hU_nl]; unfold fracTurn; rw [cis_add_int_fullTurn]
        have h := Complex.norm_mul_exp_arg_mul_I (cis (e.U ti))
        rw [norm_cis, Complex.ofReal_one, one_mul] at h
        change (Complex.exp (((cis (e.U ti)).arg : ℂ) * Complex.I)).arg = _
        rw [h]
      unfold turnIndex
      rw [hft_eq, hU_nl, add_sub_cancel_left]
      have hpi : fullTurn ≠ 0 := by unfold fullTurn; positivity
      rw [mul_div_cancel_right₀ _ hpi, add_comm, Int.floor_add_intCast]
      norm_num
    refine ⟨by rw [hyi_idx, hΔ_val]; change e.index ti = e.index tn + (e.index ti - e.index tn); omega, ?_⟩
    -- Monotonicity of capacity: `(Z y i).finiteTrace ⊆ (Z y n).finiteTrace`.
    have htr_sub : (Z y i).finiteTrace ⊆ (Z y n).finiteTrace := by
      rw [(hC i).2.2.2.2.1, (hC n).2.2.2.2.1, hyi_t, ← hnest]
      have htr_eq : (e.exitRay (V i)).trace ti = e.trace ti := by
        unfold PlaneRay.exitRay; rw [trace_absolute, min_self]
      rw [htr_eq]
      exact trace_mono e hti_le
    have hplat_n : ∃ g, plateau (Z y n).finiteTrace U g 1 := by
      refine ⟨g_seq n, (hg_seq n).1, (hg_seq n).2.1, (hg_seq n).2.2.1, ?_⟩
      obtain ⟨W₀, hW₀, hOW₀, hone⟩ := (hg_seq n).2.2.2
      refine ⟨W₀, hW₀, ?_, hone⟩
      rw [(hC n).2.2.2.2.1]
      have hsubV : e.trace tn ⊆ closure (points (V n)) := by
        rintro w (rfl | ⟨u, hu, rfl⟩)
        · exact subset_closure (hV.1 n).1.1
        · rcases (Set.mem_Iic.1 hu).lt_or_eq with hlt | rfl
          · exact subset_closure ((hC n).2.1.2.1 u hlt)
          · have hlim : Tendsto e.η (𝓝[<] tn) (𝓝 (e.η tn)) :=
              ((hC n).2.2.1.1.2.2.1 tn (Set.mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
            exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu => (hC n).2.1.2.1 u hu)
      exact hsubV.trans ((hV.1 n).2.2.trans (subset_closure.trans hOW₀))
    exact capacity_mono htr_sub hplat_n
  -- Step 3: Pick deterministic `N_m ≥ m` such that `J {y ∈ E_div | cap_n < m} ≤ (1/2)^m`,
  -- apply Borel–Cantelli, and build the Borel eventual-limit estimator `F : OpenPath → ℕ → ℤ`.
  let capM : ℕ → OpenPath → ℝ := fun n z => plateQ U (z n).finiteTrace (g_seq n)
  have hcapM_m : ∀ n, Measurable (capM n) := fun n =>
    (measurable_plateQ_curve hu.1 (hg_seq n)).comp (measurable_pi_apply n)
  let Zm : MaxPair U → OpenPath := hZ_aem.mk Z
  have hZm_m : Measurable Zm := hZ_aem.measurable_mk
  have hZ_ae : Z =ᵐ[J] Zm := hZ_aem.ae_eq_mk
  let E_div : Set (MaxPair U) := {y | Tendsto (fun n => capM n (Zm y)) atTop atTop}
  have hE_div_m : MeasurableSet E_div := by
    have heq : E_div = ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {y | (M : ℝ) ≤ capM n (Zm y)} := by
      ext y; simp only [E_div, mem_setOf_eq, mem_iInter, mem_iUnion, Filter.tendsto_atTop_atTop]
      constructor
      · intro h M; obtain ⟨N, hN⟩ := h (M : ℝ); exact ⟨N, fun n hn => hN n hn⟩
      · intro h b; obtain ⟨M, hM⟩ := exists_nat_ge b; obtain ⟨N, hN⟩ := h M
        exact ⟨N, fun n hn => hM.trans (hN n hn)⟩
    rw [heq]
    exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const ((hcapM_m n).comp hZm_m)
  have hE_eq_ae : ({y : MaxPair U | divergent U (Z y)} : Set (MaxPair U)) =ᵐ[J] E_div := by
    filter_upwards [ae_all_iff.2 hCoord_J, hZ_ae] with y hC hZy
    simp only [mem_setOf_eq, divergent, E_div, capM]
    have hfun : (fun n => capacity U (Z y n).finiteTrace) = fun n => plateQ U (Zm y n).finiteTrace (g_seq n) := by
      funext n; rw [(hC n).2.2.2.2.2, hZy]
    rw [hfun]
  have hNm_ex : ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧
      J (E_div ∩ {y | capM N (Zm y) < (m : ℝ)}) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    intro m
    let B : ℕ → Set (MaxPair U) := fun N => E_div ∩ ⋂ n : ℕ, ⋂ _ : N ≤ n, {y | (m : ℝ) ≤ capM n (Zm y)}ᶜ
    -- Wait: simpler! `E_div ∩ {y | ∀ n ≥ N, ...}` — even simpler: `A N := E_div ∩ {y | ∃ n ≥ N, capM n (Zm y) < m}`
    -- decreases to `∅` as `N → ∞`!
    let A : ℕ → Set (MaxPair U) := fun N => E_div ∩ ⋃ n : ℕ, ⋃ _ : N ≤ n, {y | capM n (Zm y) < (m : ℝ)}
    have hAm : ∀ N, MeasurableSet (A N) := fun N =>
      hE_div_m.inter (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
        measurableSet_lt ((hcapM_m n).comp hZm_m) measurable_const)
    have hA_anti : Antitone A := fun N₁ N₂ h12 y ⟨hyE, hyU⟩ => by
      refine ⟨hyE, ?_⟩
      simp only [mem_iUnion, mem_setOf_eq] at hyU ⊢
      obtain ⟨n, hn, hlt⟩ := hyU
      exact ⟨n, h12.trans hn, hlt⟩
    have hA_empty : (⋂ N, A N) = ∅ := by
      ext y; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases hyE : y ∈ E_div
      · obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.1 hyE) (m : ℝ)
        refine ⟨N₀, fun ⟨_, hU⟩ => ?_⟩
        simp only [mem_iUnion, mem_setOf_eq] at hU
        obtain ⟨n, hn, hlt⟩ := hU
        exact not_le_of_gt hlt (hN₀ n hn)
      · exact ⟨0, fun h => hyE h.1⟩
    have hlim : Tendsto (fun N => J (A N)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (fun N => (hAm N).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top J _⟩
      rwa [hA_empty, measure_empty] at h
    have hpos_eps : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ m := by
      exact ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by norm_num)) m
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hpos_eps))
    refine ⟨max m N₀, le_max_left _ _, ?_⟩
    have hsub : E_div ∩ {y | capM (max m N₀) (Zm y) < (m : ℝ)} ⊆ A (max m N₀) := by
      rintro y ⟨hyE, hlt⟩
      exact ⟨hyE, mem_iUnion.2 ⟨max m N₀, mem_iUnion.2 ⟨le_rfl, hlt⟩⟩⟩
    exact (measure_mono hsub).trans (hN₀ (max m N₀) (le_max_right _ _)).le
  choose N_seq hN_ge hN_small using hNm_ex
  -- Borel–Cantelli on `Bad m := E_div ∩ {y | N_idx y (N_seq m) ≠ k_hat (N_seq m) (Z y (N_seq m))}`.
  let Bad : ℕ → Set (MaxPair U) := fun m =>
    E_div ∩ {y | N_idx y (N_seq m) ≠ k_hat (N_seq m) (Z y (N_seq m))}
  let m0 : ℂ → ℝ := m
  have hBad_bound : ∀ m : ℕ, J (Bad m) ≤
      (1 / 2 : ℝ≥0∞) ^ m + ENNReal.ofReal (Real.exp (-(p.r ^ 2 * (m : ℝ) / 8))) := by
    intro m
    let n := N_seq m
    have hsplit : Bad m ⊆ (E_div ∩ {y | capM n (Zm y) < (m : ℝ)}) ∪
        {y | N_idx y n ≠ k_hat n (Z y n) ∧ (m : ℝ) ≤ capM n (Zm y)} := by
      rintro y ⟨hyE, hne⟩
      by_cases hlt : capM n (Zm y) < (m : ℝ)
      · exact Or.inl ⟨hyE, hlt⟩
      · exact Or.inr ⟨hne, le_of_not_gt hlt⟩
    have htail : J {y | N_idx y n ≠ k_hat n (Z y n) ∧ (m : ℝ) ≤ capM n (Zm y)} ≤
        ENNReal.ofReal (Real.exp (-(p.r ^ 2 * (m : ℝ) / 8))) := by
      have hcongr : ({y : MaxPair U | N_idx y n ≠ k_hat n (Z y n) ∧ (m : ℝ) ≤ capM n (Zm y)} : Set (MaxPair U)) =ᵐ[J]
          (fun y : MaxPair U => (y.1 n, y.2)) ⁻¹'
            {x : ExitPair U | x.1.index (x.1.exitTime (V n)) ≠ k_hat n (x.1.exitPath (V n)) ∧
              (m : ℝ) ≤ capacity U (x.1.exitPath (V n)).finiteTrace} := by
        filter_upwards [hCoord_J n, hZ_ae] with y hC hZy
        simp only [mem_setOf_eq, mem_preimage, N_idx, Z, capM]
        rw [← hZy, ← hC.2.2.2.2.2]
      rw [measure_congr hcongr]
      -- Pull back along `(y ↦ (y.1 n, y.2))` whose law is `exitJoint p m (V n) U`!
      have hlaw := hJ.2.2 n
      have hle_map : J ((fun y : MaxPair U => (y.1 n, y.2)) ⁻¹'
          {x : ExitPair U | x.1.index (x.1.exitTime (V n)) ≠ k_hat n (x.1.exitPath (V n)) ∧
            (m : ℝ) ≤ capacity U (x.1.exitPath (V n)).finiteTrace}) ≤
          (exitJoint p m0 (V n) U) {x | x.1.index (x.1.exitTime (V n)) ≠ k_hat n (x.1.exitPath (V n)) ∧
            (m : ℝ) ≤ capacity U (x.1.exitPath (V n)).finiteTrace} := by
        rw [← hlaw.2]
        exact Measure.le_map_apply hlaw.1 _
      exact hle_map.trans (hk_hat_bound n (m : ℝ))
    exact (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add (hN_small m) htail))
  have hSum_lt_top : (∑' m : ℕ, J (Bad m)) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hBad_bound) ?_)
    rw [ENNReal.tsum_add]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.2 (by norm_num)
    · let q : ℝ := Real.exp (-(p.r ^ 2 / 8))
      have hq_nonneg : 0 ≤ q := (Real.exp_pos _).le
      have hq_lt1 : q < 1 := Real.exp_lt_one_iff.2 (by have : 0 < p.r ^ 2 := sq_pos_of_pos hr_pos; linarith)
      have hpow : ∀ m : ℕ, ENNReal.ofReal (Real.exp (-(p.r ^ 2 * (m : ℝ) / 8))) = (ENNReal.ofReal q) ^ m := fun m => by
        rw [← ENNReal.ofReal_pow hq_nonneg]
        congr 1; dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [hpow]
      rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hq_lt1
  have hBC : ∀ᵐ y ∂J, ∀ᶠ m in atTop, y ∉ Bad m := ae_eventually_notMem hSum_lt_top
  -- Step 4: Build the Borel estimator `F : OpenPath → ℕ → ℤ` using `evLim`.
  let F : OpenPath → ℕ → ℤ := fun z i =>
    evLim (fun m z' => k_hat (N_seq m) (z' (N_seq m)) + Δ (N_seq m) i (z' (N_seq m))) z
  have hF_m : Measurable F := by
    refine measurable_pi_iff.2 fun i => measurable_evLim fun m => ?_
    exact ((hk_hat_m (N_seq m)).comp (measurable_pi_apply (N_seq m))).add
      ((hΔ_m (N_seq m) i).comp (measurable_pi_apply (N_seq m)))
  refine ⟨hZ_aem.mono_measure Measure.restrict_le_self, F, hF_m, ?_⟩
  -- Show `∀ᵐ y ∂J.restrict {y | divergent U (Z y)}, F (Z y) = N_idx y`.
  have hAE_J : ∀ᵐ y ∂J, divergent U (Z y) → F (Z y) = N_idx y := by
    filter_upwards [hBC, hTrans, hE_eq_ae] with y hbc htr hEeq hdiv
    have hyE : y ∈ E_div := Eq.mp hEeq hdiv
    funext i
    dsimp only [F]
    refine evLim_eq_of_eventually ?_
    filter_upwards [hbc, eventually_ge_atTop i] with m hm hmi
    have hkeq : N_idx y (N_seq m) = k_hat (N_seq m) (Z y (N_seq m)) := by
      by_contra hne
      exact hm ⟨hyE, hne⟩
    have htr_m := (htr i (N_seq m) (hmi.trans (hN_ge m))).1
    rw [htr_m, hkeq]
  -- Convert `∀ᵐ y ∂J, y ∈ S → P y` into `∀ᵐ y ∂J.restrict S, P y`!
  have hrest : ∀ᵐ y ∂J.restrict E_div, F (Z y) = N_idx y := by
    rw [ae_restrict_iff' hE_div_m]
    filter_upwards [hAE_J, hE_eq_ae] with y hy hEeq hyE
    exact hy (Eq.mpr hEeq hyE)
  have hrest_eq : J.restrict {y | divergent U (Z y)} = J.restrict E_div :=
    Measure.restrict_congr_set hE_eq_ae
  rwa [hrest_eq]

theorem recovers_indices_of_exitUnique {k : ℝ} (hk : flowing k) {U : Window} {m : ℂ → ℝ}
    (hu : properData U m) (hUniq : ExitUniquePremise (Seed.flow k 0 0) U m)
    {V : ℕ → Window} (hV : Exhausts U V)
    {J : Measure (MaxPair U)} (hJ : Maximal (Seed.flow k 0 0) U m V J) :
    let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
    Recovers (J.restrict {y | divergent U (Z y)}) Z
      (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i))) :=
  recovers_indices_of_seed (flow_seed_good hk) (flow_seed_r_pos hk) hu hUniq hV hJ

end IGBlueprint.Lib.N26_1