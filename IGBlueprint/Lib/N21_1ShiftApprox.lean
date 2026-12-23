import IGBlueprint.Lib.N21_1ShiftAdapt

/-!
# Node 21.1, Fact 5: the uniform `L²` bound and the approximation principle

The block-average sums are bounded in `L²` by the energy of the integrand, uniformly in the grid
(`integral_sq_predSum_le`). The mean energy of the error of the `m`-th step function tends to `0`
(`tendsto_errEnergy`). `tendstoInMeasure_of_approx` is the resulting three-epsilon argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Shift

open IGBlueprint.Lib.N2_2Avg IGBlueprint.Lib.N2_2Ito

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}
  {g : Ω → ℝ → ℝ} {K : ℝ}

/-- **The uniform `L²` bound of the block-average sums.** -/
theorem integral_sq_predSum_le [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    (hX : IsSqMart 𝓗 P X (clockA τ)) (hτ : Measurable τ) (hg : IsIntegrand 𝓗 g K)
    {Φ : Ω → ℝ} (hΦ : Integrable Φ P) (hle : ∀ ω, ∫ u in Ioi 0, g ω u ^ 2 ≤ Φ ω) (n : ℕ) :
    ∫ ω, predSum X g n ω ^ 2 ∂P ≤ ∫ ω, Φ ω ∂P := by
  have h := hX.integral_elemSum_mul_eq hτ (hg.adapted n) (hg.adapted n) (hg.abs_coef_le n)
    (hg.abs_coef_le n)
  have e : ∀ ω, predSum X g n ω ^ 2 =
      elemSum X n (fun i ω => avgB n (g ω) i) ω * elemSum X n (fun i ω => avgB n (g ω) i) ω :=
    fun ω => sq _
  simp_rw [e]
  rw [h]
  have e2 : ∀ ω, (∫ u in below τ ω, stepC n (fun i => avgB n (g ω) i) u *
      stepC n (fun j => avgB n (g ω) j) u) = ∫ u in below τ ω, stepF n (g ω) u ^ 2 := fun ω => by
    congr 1 with u; rw [stepF_eq_stepC, sq]
  simp_rw [e2]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => integral_nonneg fun u => sq_nonneg _)
    hΦ (Eventually.of_forall fun ω => ?_)
  exact ((setIntegral_le_integral (integrable_stepF_sq n (g ω))
    (Eventually.of_forall fun u => sq_nonneg _)).trans (integral_stepF_sq_le n (hg.memLp ω))).trans
      (hle ω)

/-! ### Measurability of the error energy -/

theorem integral_stepF_mul (hg : IsIntegrand 𝓗 g K) (k : ℕ) (ω : Ω) :
    ∫ u in Ioi 0, stepF k (g ω) u * g ω u = ∑ j ∈ Finset.range ((k + 1) ^ 2),
      avgB k (g ω) j * (prim g (gridT k (j + 1)) ω - prim g (gridT k j) ω) := by
  have hb : ∀ j, IntegrableOn (g ω) (blk k j) := fun j =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (grid_mono k (Nat.le_succ j))).1
      (intervalIntegrable_of_memLp (hg.memLp ω) (grid_nonneg k j) (grid_mono k (Nat.le_succ j)))
  have hsub : ∀ j, blk k j ⊆ Ioi 0 := fun j u hu => lt_of_le_of_lt (grid_nonneg k j) hu.1
  have e : ∀ u, stepF k (g ω) u * g ω u = ∑ j ∈ Finset.range ((k + 1) ^ 2),
      (blk k j).indicator (fun u => avgB k (g ω) j * g ω u) u := fun u => by
    unfold stepF
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hu : u ∈ blk k j
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Ioc _ _ from hu)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ Ioc _ _ from hu), zero_mul]
  simp_rw [e]
  have hi : ∀ j, IntegrableOn ((blk k j).indicator fun u => avgB k (g ω) j * g ω u) (Ioi 0) :=
    fun j => ((integrable_indicator_iff measurableSet_Ioc).2 ((hb j).const_mul _)).integrableOn
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_indicator (show MeasurableSet (blk k j) from measurableSet_Ioc), inter_eq_self_of_subset_right (hsub j),
    integral_const_mul]
  congr 1
  unfold prim
  rw [coe_gridT, coe_gridT, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_of_memLp (hg.memLp ω) le_rfl (grid_nonneg k _))
    (intervalIntegrable_of_memLp (hg.memLp ω) le_rfl (grid_nonneg k _)),
    intervalIntegral.integral_of_le (grid_mono k (Nat.le_succ j))]
  rfl

theorem errEnergy_eq (hg : IsIntegrand 𝓗 g K) (k : ℕ) (ω : Ω) :
    ∫ u in Ioi 0, stepErr k g ω u ^ 2 =
      pairSum (fun _ => ⊤) k k (coef g k) (coef g k) ω -
        2 * (∑ j ∈ Finset.range ((k + 1) ^ 2),
          avgB k (g ω) j * (prim g (gridT k (j + 1)) ω - prim g (gridT k j) ω)) +
        ∫ u in Ioi 0, g ω u ^ 2 := by
  have hs := memLp_stepF k (g ω)
  have hq : ∫ u in Ioi 0, stepF k (g ω) u ^ 2 =
      pairSum (fun _ => ⊤) k k (coef g k) (coef g k) ω := by
    have h1 := setIntegral_stepC_mul (Ioi 0) measurableSet_Ioi k k (fun i => coef g k i ω)
      (fun i => coef g k i ω)
    have h2 : ∀ u, stepF k (g ω) u ^ 2 =
        stepC k (fun i => coef g k i ω) u * stepC k (fun i => coef g k i ω) u := fun u => by
      rw [stepF_eq_stepC, sq]; rfl
    simp_rw [h2]
    rw [h1]
    unfold pairSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hb : below (fun _ : Ω => (⊤ : ℝ≥0∞)) ω = univ := by ext u; simp [below]
    have hs : blk k i ∩ blk k j ⊆ Ioi 0 := fun u hu => lt_of_le_of_lt (grid_nonneg k i) hu.1.1
    rw [hb, inter_univ, inter_eq_self_of_subset_left hs]
  have e : ∀ u, stepErr k g ω u ^ 2 =
      stepF k (g ω) u ^ 2 - 2 * (stepF k (g ω) u * g ω u) + g ω u ^ 2 := fun u => by
    unfold stepErr; ring
  simp_rw [e]
  have i2 : Integrable (fun u => stepF k (g ω) u * g ω u) (volume.restrict (Ioi 0)) :=
    hs.integrable_mul (hg.memLp ω)
  rw [integral_combo hs.integrable_sq i2 (hg.memLp ω).integrable_sq, hq, integral_stepF_mul hg]

theorem measurable_errEnergy [IsProbabilityMeasure P] (hg : IsIntegrand 𝓗 g K) (k : ℕ) :
    Measurable fun ω => ∫ u in Ioi 0, stepErr k g ω u ^ 2 := by
  have hc : ∀ k i, Measurable fun ω => avgB k (g ω) i := fun k i =>
    ((hg.adapted k i).mono (𝓗.le _)).measurable
  have hp : ∀ t, Measurable (prim g t) := fun t =>
    ((stronglyMeasurable_prim hg t).mono (𝓗.le _)).measurable
  have hA : ∀ k, Measurable (pairSum (fun _ : Ω => (⊤ : ℝ≥0∞)) k k (coef g k) (coef g k)) :=
    fun k => by
      have hb : ∀ ω, below (fun _ : Ω => (⊤ : ℝ≥0∞)) ω = univ := fun ω => by ext u; simp [below]
      unfold pairSum
      simp_rw [hb]
      exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
        ((hc k i).mul (hc k j)).mul_const _
  have hC : ∀ k, Measurable fun ω => ∑ j ∈ Finset.range ((k + 1) ^ 2),
      avgB k (g ω) j * (prim g (gridT k (j + 1)) ω - prim g (gridT k j) ω) := fun k =>
    Finset.measurable_fun_sum _ fun j _ => (hc k j).mul ((hp _).sub (hp _))
  have hE : Measurable fun ω => ∫ u in Ioi 0, g ω u ^ 2 := by
    refine measurable_of_tendsto_metrizable (fun k => ((hC k).const_mul 2).sub (hA k))
      (tendsto_pi_nhds.2 fun ω => ?_)
    have h := (tendsto_const_nhds (x := ∫ u in Ioi 0, g ω u ^ 2)).sub (tendsto_stepF (hg.memLp ω))
    rw [sub_zero] at h
    refine h.congr fun k => ?_
    have := errEnergy_eq hg k ω
    simp only [stepErr] at this
    rw [this]
    simp only [Pi.sub_apply]
    ring
  simp_rw [errEnergy_eq hg k]
  exact ((hA k).sub ((hC k).const_mul 2)).add hE

theorem integrable_errEnergy [IsProbabilityMeasure P] (hg : IsIntegrand 𝓗 g K) (k : ℕ) :
    Integrable (fun ω => ∫ u in Ioi 0, stepErr k g ω u ^ 2) P := by
  refine Integrable.of_bound (C := 4 * K) (measurable_errEnergy (P := P) hg k).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => sq_nonneg _)]
  exact (isIntegrand_stepErr hg k).bound ω

/-- **The mean energy of the step function error tends to `0`.** -/
theorem tendsto_errEnergy [IsProbabilityMeasure P] (hg : IsIntegrand 𝓗 g K) :
    Tendsto (fun k => ∫ ω, (∫ u in Ioi 0, stepErr k g ω u ^ 2) ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun k ω => ∫ u in Ioi 0, stepErr k g ω u ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => 4 * K)
    (fun k => (measurable_errEnergy (P := P) hg k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => tendsto_stepF (hg.memLp ω))
  · simpa using h
  · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => sq_nonneg _)]
    exact (isIntegrand_stepErr hg k).bound ω

/-! ### The approximation principle -/

/-- Limits in measure subtract. -/
theorem tendstoInMeasure_sub [IsProbabilityMeasure P] {f f' : ℕ → Ω → ℝ} {h h' : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop h) (hf' : TendstoInMeasure P f' atTop h') :
    TendstoInMeasure P (fun n ω => f n ω - f' n ω) atTop fun ω => h ω - h' ω := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hf' ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hlim := (hf _ hε2).add (hf' _ hε2)
  rw [add_zero] at hlim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
  have hω' : ε ≤ ‖f n ω - f' n ω - (h ω - h' ω)‖ := hω
  rw [sub_sub_sub_comm] at hω'
  linarith [norm_sub_le (f n ω - h ω) (f' n ω - h' ω), hn.1, hn.2]

/-- Convergence in measure from approximations with an error which is small in `L²` uniformly along
the sequence. -/
theorem tendstoInMeasure_of_approx [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {U V : ℕ → ℕ → Ω → ℝ}
    {D : ℕ → Ω → ℝ} {L : Ω → ℝ} {a : ℕ → ℝ} (hZ : ∀ m n ω, Z n ω = U m n ω - V m n ω)
    (hU : ∀ m, TendstoInMeasure P (U m) atTop (D m)) (hD : TendstoInMeasure P D atTop L)
    (hV : ∀ m n, MemLp (V m n) 2 P) (hVa : ∀ m n, ∫ ω, V m n ω ^ 2 ∂P ≤ a m)
    (ha : Tendsto a atTop (𝓝 0)) : TendstoInMeasure P Z atTop L := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hD ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  -- the error, by Markov's inequality
  have hM : ∀ m n, P.real {ω | ε / 3 ≤ ‖V m n ω‖} ≤ a m / (ε / 3) ^ 2 := fun m n => by
    have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Eventually.of_forall fun ω => sq_nonneg (V m n ω)) (hV m n).integrable_sq ((ε / 3) ^ 2)
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_)
      (by positivity)) (h.trans (hVa m n))
    have hω' : ε / 3 ≤ |V m n ω| := hω
    show (ε / 3) ^ 2 ≤ V m n ω ^ 2
    rw [← sq_abs (V m n ω)]
    exact pow_le_pow_left₀ hε3.le hω' 2
  have hsplit : ∀ m n, P.real {ω | ε ≤ ‖Z n ω - L ω‖} ≤ a m / (ε / 3) ^ 2 +
      P.real {ω | ε / 3 ≤ ‖U m n ω - D m ω‖} + P.real {ω | ε / 3 ≤ ‖D m ω - L ω‖} := fun m n => by
    have hsub : {ω | ε ≤ ‖Z n ω - L ω‖} ⊆ ({ω | ε / 3 ≤ ‖V m n ω‖} ∪
        {ω | ε / 3 ≤ ‖U m n ω - D m ω‖}) ∪ {ω | ε / 3 ≤ ‖D m ω - L ω‖} := by
      intro ω hω
      by_contra hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
      have hω' : ε ≤ ‖Z n ω - L ω‖ := hω
      have e : Z n ω - L ω = -V m n ω + (U m n ω - D m ω) + (D m ω - L ω) := by
        rw [hZ m n ω]; ring
      rw [e] at hω'
      have := (norm_add_le (-V m n ω + (U m n ω - D m ω)) (D m ω - L ω)).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_neg] at this
      linarith [hn.1.1, hn.1.2, hn.2]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add ((measureReal_union_le _ _).trans (add_le_add (hM m n) le_rfl)) le_rfl
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have ha' : Tendsto (fun m => a m / (ε / 3) ^ 2) atTop (𝓝 0) := by
    simpa using ha.div_const ((ε / 3) ^ 2)
  obtain ⟨m, hm1, hm2⟩ := ((ha'.eventually_lt_const (show (0 : ℝ) < δ / 3 by positivity)).and
    ((hD _ hε3).eventually_lt_const (show (0 : ℝ) < δ / 3 by positivity))).exists
  have hUm := (tendstoInMeasure_iff_measureReal_norm.1 (hU m)) _ hε3
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hUm.eventually_lt_const (show (0 : ℝ) < δ / 3 by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hsplit m n, hN n hn]

end IGBlueprint.Lib.N21_1Shift
