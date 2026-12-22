import IGBlueprint.Lib.N1_1QV
import IGBlueprint.Lib.N21_1DiskIto

/-!
# Node 21.1, survivor mean: the probabilistic estimates

* `ae_frequently`: events which fail only with small probability, in the limit and on a set `G`,
  occur infinitely often on `G`.
* `integral_elemSum_sq_le`: an elementary sum with coefficients at most `ε` against the Brownian
  motion stopped at `T` has second moment at most `ε² T`.
* `tendstoInMeasure_qv_grid`: the squared increments along the uniform grids cut at `σ` converge
  to `σ` in probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Survivor

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem ae_frequently {G : Set Ω} {E : ℕ → Set Ω}
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ V : ℕ → Set Ω, (∀ᶠ n in atTop, P (V n) ≤ η) ∧
      ∀ ω ∈ G, ∀ᶠ n in atTop, ω ∉ V n → ω ∈ E n) :
    ∀ᵐ ω ∂P, ω ∈ G → ∃ᶠ n in atTop, ω ∈ E n := by
  rw [ae_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) bot_le
  obtain ⟨V, hV, hE⟩ := h η hη
  rw [zero_add]
  set A : ℕ → Set Ω := fun N => ⋂ n ∈ Ici N, V n
  have hA : Monotone A := fun N M hNM => biInter_subset_biInter_left (Ici_subset_Ici.2 hNM)
  have hsub : {ω | ¬(ω ∈ G → ∃ᶠ n in atTop, ω ∈ E n)} ⊆ ⋃ N, A N := by
    intro ω hω
    simp only [mem_ofPred_eq, Classical.not_imp, not_frequently] at hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.2.and (hE ω hω.1))
    refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ?_⟩
    by_contra hc
    exact (hN n hn).1 ((hN n hn).2 hc)
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.1 hV
  exact (measure_mono (biInter_subset_of_mem (mem_Ici.2 (le_max_left N M)))).trans
    (hM _ (le_max_right N M))

end

/-! ### Small coefficients -/

theorem stepC_eq_of_mem (n : ℕ) (a : ℕ → ℝ) {i : ℕ} (hi : i < (n + 1) ^ 2) {u : ℝ}
    (hu : u ∈ blk n i) : stepC n a u = a i := by
  unfold stepC
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hu _
  · intro j _ hji
    exact indicator_of_notMem (Set.disjoint_left.1 (disjoint_blocks n hji.symm) hu) _
  · intro h; exact absurd (Finset.mem_range.2 hi) h

theorem stepC_sq_le (n : ℕ) {a : ℕ → ℝ} {ε : ℝ} (ha : ∀ i, |a i| ≤ ε) (u : ℝ) :
    stepC n a u * stepC n a u ≤ (Ioi (0:ℝ)).indicator (fun _ => ε^2) u := by
  by_cases h : ∃ i < (n+1)^2, u ∈ blk n i
  · obtain ⟨i, hi, hu⟩ := h
    have h0 : u ∈ Ioi (0:ℝ) := (grid_nonneg n i).trans_lt hu.1
    rw [stepC_eq_of_mem n a hi hu, indicator_of_mem h0, ← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  · push Not at h
    have : stepC n a u = 0 := Finset.sum_eq_zero fun i hi =>
      indicator_of_notMem (h i (Finset.mem_range.1 hi)) _
    rw [this, mul_zero]
    exact indicator_nonneg (fun _ _ => sq_nonneg ε) u

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

theorem integral_elemSum_sq_le [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : IsSqMart 𝓗 P X (clockA fun _ => (T:ℝ≥0∞))) {n : ℕ} {c : ℕ → Ω → ℝ}
    (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i)) {ε : ℝ} (hcε : ∀ i ω, |c i ω| ≤ ε) :
    ∫ ω, elemSum X n c ω ^ 2 ∂P ≤ ε^2 * T := by
  have e : ∀ ω, elemSum X n c ω ^ 2 = elemSum X n c ω * elemSum X n c ω := fun ω => sq _
  simp_rw [e]
  rw [hX.integral_elemSum_mul_eq measurable_const hc hc hcε hcε]
  have hS : ∀ ω : Ω, ∫ u in below (fun _ : Ω => (T:ℝ≥0∞)) ω,
      stepC n (fun i => c i ω) u * stepC n (fun j => c j ω) u ≤ ε^2 * T := by
    intro ω
    set S := below (fun _ : Ω => (T:ℝ≥0∞)) ω
    have hSm : MeasurableSet S := measurableSet_below _ ω
    have hsub : Ioi (0:ℝ) ∩ S ⊆ Ioc 0 (T:ℝ) := fun u hu => by
      have h2 : ENNReal.ofReal u < (T:ℝ≥0∞) := hu.2
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hu.1)] at h2
      exact ⟨hu.1, h2.le⟩
    have hvol : volume (Ioi (0:ℝ) ∩ S) ≤ ENNReal.ofReal T :=
      (measure_mono hsub).trans (by rw [Real.volume_Ioc, sub_zero])
    have hfin : volume (Ioi (0:ℝ) ∩ S) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
    have hi : Integrable ((Ioi (0:ℝ)).indicator (fun _ => ε^2)) (volume.restrict S) := by
      rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict measurableSet_Ioi]
      exact integrableOn_const hfin
    refine (integral_mono (integrable_stepC_mul S n n _ _) hi (stepC_sq_le n (hcε · ω))).trans ?_
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      setIntegral_const, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact ENNReal.toReal_le_of_le_ofReal T.2 hvol
  by_cases hint : Integrable (fun ω => ∫ u in below (fun _ : Ω => (T:ℝ≥0∞)) ω,
      stepC n (fun i => c i ω) u * stepC n (fun j => c j ω) u) P
  · refine (integral_mono hint (integrable_const (ε^2 * T)) hS).trans ?_
    simp
  · rw [integral_undef hint]; positivity

theorem measure_elemSum_ge_le [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : IsSqMart 𝓗 P X (clockA fun _ => (T:ℝ≥0∞))) {n : ℕ} {c : ℕ → Ω → ℝ}
    (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i)) {ε : ℝ} (hcε : ∀ i ω, |c i ω| ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    P {ω | δ ≤ |elemSum X n c ω|} ≤ ENNReal.ofReal (ε^2 * T / δ^2) := by
  have hm := hX.memLp_elemSum hc hcε
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => sq_nonneg (elemSum X n c ω)) hm.integrable_sq (δ^2)
  have hset : {ω | δ ≤ |elemSum X n c ω|} = {ω | δ^2 ≤ elemSum X n c ω ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [sq_le_sq, abs_of_pos hδ]
  rw [hset]
  have h2 : P.real {ω | δ^2 ≤ elemSum X n c ω ^ 2} ≤ ε^2 * T / δ^2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans (integral_elemSum_sq_le hX hc hcε)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal h2

/-! ### The quadratic variation along the grids -/

theorem tendstoInMeasure_qv_grid {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (σ : ℝ≥0) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range ((n+1)^2),
      (B (min (gridT n (i+1)) σ) ω - B (min (gridT n i) σ) ω)^2) atTop (fun _ => (σ:ℝ)) := by
  obtain ⟨n0, hn0⟩ := exists_nat_ge (σ:ℝ)
  have hF : N1_1.Fine σ (fun n => (n+n0+1)^2) (fun n i => min (gridT (n+n0) i) σ) := by
    refine ⟨fun n => ⟨fun i j hij => min_le_min_right σ (gridT_mono _ hij), ?_, ?_⟩, fun ε hε => ?_⟩
    · have h0 : gridT (n+n0) 0 = 0 := by apply NNReal.eq; rw [coe_gridT, grid_zero]; rfl
      simp only [h0]; exact min_eq_left bot_le
    · refine min_eq_right (NNReal.coe_le_coe.1 ?_)
      rw [coe_gridT, grid_sq]
      push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    · obtain ⟨m, hm⟩ := exists_nat_gt ((ε:ℝ)⁻¹)
      filter_upwards [eventually_ge_atTop m] with n hn i _
      have hmesh : mesh (n+n0) ≤ ε := by
        unfold mesh
        rw [inv_le_comm₀ (by positivity) (by exact_mod_cast hε)]
        have : (m:ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        linarith [(Nat.cast_nonneg n0 : (0:ℝ) ≤ n0)]
      have hg : gridT (n+n0) (i+1) ≤ gridT (n+n0) i + ε := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_gridT, coe_gridT, grid_succ]
        linarith
      rw [tsub_le_iff_right, add_comm]
      rw [add_comm n0 n, add_comm ε]
      rw [← min_add_add_right]
      exact le_min ((min_le_left _ _).trans hg) ((min_le_right _ _).trans le_self_add)
  have h := N1_1.bm_qv hB hBm hF
  intro ε hε
  exact (tendsto_add_atTop_iff_nat n0).1 (h ε hε)

end IGBlueprint.Lib.N21_1Survivor
