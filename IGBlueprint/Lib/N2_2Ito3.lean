import IGBlueprint.Lib.N2_2Ito2

/-!
# Node 2.2, item 3: the stochastic integral as the `L²` limit of block-average sums

`X` is a square integrable martingale whose square has compensator `t ∧ τ`, and `g ω` is a square
integrable function on the half-line with `∫ (g ω)² ≤ K` for every `ω`, whose block averages are
known at the right ends of their blocks. The sums `∑ᵢ avgᵢ (X_{tᵢ₊₁} − X_{tᵢ})` (previous-block
averages, `predSum`) are Cauchy in `L²(P)` (`tendsto_integral_sq_predSum_sub`), so they converge in
`L²` and in probability to a limit (`exists_limit_predSum`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

open IGBlueprint.Lib.N2_2Avg

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- The integrand: square integrable on the half-line with a uniform bound, with block averages
known at the right ends of their blocks. -/
structure IsIntegrand (𝓗 : Filtration ℝ≥0 mΩ) (g : Ω → ℝ → ℝ) (K : ℝ) : Prop where
  memLp : ∀ ω, MemLp (g ω) 2 (volume.restrict (Ioi 0))
  bound : ∀ ω, ∫ u in Ioi 0, g ω u ^ 2 ≤ K
  adapted : ∀ n i, StronglyMeasurable[𝓗 (gridT n i)] fun ω => avgB n (g ω) i

/-- The block averages as coefficients. -/
def coef (g : Ω → ℝ → ℝ) (n : ℕ) : ℕ → Ω → ℝ := fun i ω => avgB n (g ω) i

/-- The block-average sum. -/
def predSum (X : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (n : ℕ) : Ω → ℝ := elemSum X n (coef g n)

/-- The pairing integrand: the sum of products of coefficients times overlap lengths. -/
def pairSum (τ : Ω → ℝ≥0∞) (n m : ℕ) (c d : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) ^ 2), ∑ j ∈ Finset.range ((m + 1) ^ 2),
    c i ω * d j ω * volume.real (blk n i ∩ blk m j ∩ below τ ω)

variable {g : Ω → ℝ → ℝ} {K : ℝ}

theorem integral_combo {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {a b c : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ x, (a x - 2 * b x + c x) ∂μ = ∫ x, a x ∂μ - 2 * ∫ x, b x ∂μ + ∫ x, c x ∂μ := by
  have i1 : Integrable (fun x => 2 * b x) μ := hb.const_mul 2
  have i2 : Integrable (fun x => a x - 2 * b x) μ := ha.sub i1
  rw [integral_add i2 hc, integral_sub ha i1, integral_const_mul]

theorem integral_two_add {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {a b : α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) :
    ∫ x, (2 * a x + 2 * b x) ∂μ = 2 * ∫ x, a x ∂μ + 2 * ∫ x, b x ∂μ := by
  have i1 : Integrable (fun x => 2 * a x) μ := ha.const_mul 2
  have i2 : Integrable (fun x => 2 * b x) μ := hb.const_mul 2
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]

theorem IsIntegrand.abs_coef_le (hg : IsIntegrand 𝓗 g K) (n i : ℕ) (ω : Ω) :
    |coef g n i ω| ≤ 1 + K * ((n : ℝ) + 1) :=
  abs_avgB_le n i (hg.memLp ω) (hg.bound ω)

theorem IsIntegrand.K_nonneg (hg : IsIntegrand 𝓗 g K) [Nonempty Ω] : 0 ≤ K := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  exact (integral_nonneg fun u => sq_nonneg (g ω u)).trans (hg.bound ω)

section Limit

variable [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

theorem IsSqMart.memLp_elemSum (hX : IsSqMart 𝓗 P X (clockA τ)) {n : ℕ} {c : ℕ → Ω → ℝ}
    (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i)) {C : ℝ} (hcC : ∀ i ω, |c i ω| ≤ C) :
    MemLp (elemSum X n c) 2 P :=
  memLp_finsetSum _ fun i _ => memLp_bdd_mul (hc i) (hcC i)
    ((hX.memLp _).sub (hX.memLp _))

theorem integrable_pairSum (hτ : Measurable τ) {n m : ℕ} {c d : ℕ → Ω → ℝ}
    (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i))
    (hd : ∀ j, StronglyMeasurable[𝓗 (gridT m j)] (d j)) {C D : ℝ} (hcC : ∀ i ω, |c i ω| ≤ C)
    (hdD : ∀ j ω, |d j ω| ≤ D) : Integrable (pairSum τ n m c d) P := by
  have hA : ∀ t, Integrable (clockA τ t) P := integrable_clockA hτ
  have hvol : ∀ i j ω, volume.real (blk n i ∩ blk m j ∩ below τ ω) =
      clockA τ (max (max (gridT n i) (gridT m j)) (min (gridT n (i + 1)) (gridT m (j + 1)))) ω -
        clockA τ (max (gridT n i) (gridT m j)) ω := fun i j ω => by
    rw [clockA_overlap]; rfl
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  simp_rw [hvol]
  refine ((hA _).sub (hA _)).bdd_mul (c := C * D)
    (((hc i).mono (𝓗.le _)).mul ((hd j).mono (𝓗.le _))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hcC i ω) (hdD j ω) (abs_nonneg _) ((abs_nonneg _).trans (hcC i ω))

theorem integrable_stepC_mul (S : Set ℝ) (n m : ℕ) (a b : ℕ → ℝ) :
    Integrable (fun u => stepC n a u * stepC m b u) (volume.restrict S) := by
  have e : (fun u => stepC n a u * stepC m b u) = fun u => ∑ i ∈ Finset.range ((n + 1) ^ 2),
      ∑ j ∈ Finset.range ((m + 1) ^ 2), (blk n i ∩ blk m j).indicator (fun _ => a i * b j) u := by
    funext u
    rw [stepC, stepC, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : u ∈ blk n i <;> by_cases hj : u ∈ blk m j <;> simp [hi, hj, indicator]
  rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)).2
      (integrableOn_const ((measure_mono inter_subset_left).trans_lt
        (volume_blk_lt_top n i)).ne)).integrableOn

/-- `∫ (Sₙ − Sₘ)²` is the expected squared distance of the step functions before `τ`. -/
theorem IsSqMart.integral_sq_predSum_sub (hX : IsSqMart 𝓗 P X (clockA τ)) (hτ : Measurable τ)
    (hg : IsIntegrand 𝓗 g K) (n m : ℕ) :
    ∫ ω, (predSum X g n ω - predSum X g m ω) ^ 2 ∂P =
      ∫ ω, (∫ u in below τ ω, (stepF n (g ω) u - stepF m (g ω) u) ^ 2) ∂P := by
  have hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (coef g n i) := hg.adapted n
  have hd : ∀ i, StronglyMeasurable[𝓗 (gridT m i)] (coef g m i) := hg.adapted m
  have hcC := hg.abs_coef_le (𝓗 := 𝓗) n
  have hdD := hg.abs_coef_le (𝓗 := 𝓗) m
  have hSn := hX.memLp_elemSum hc hcC
  have hSm := hX.memLp_elemSum hd hdD
  -- expand the left side
  have e1 : ∀ ω, (predSum X g n ω - predSum X g m ω) ^ 2 =
      predSum X g n ω * predSum X g n ω - 2 * (predSum X g n ω * predSum X g m ω) +
        predSum X g m ω * predSum X g m ω := fun ω => by ring
  have i1 : Integrable (fun ω => predSum X g n ω * predSum X g n ω) P := hSn.integrable_mul hSn
  have i2 : Integrable (fun ω => predSum X g n ω * predSum X g m ω) P := hSn.integrable_mul hSm
  have i3 : Integrable (fun ω => predSum X g m ω * predSum X g m ω) P := hSm.integrable_mul hSm
  simp_rw [e1]
  rw [integral_combo i1 i2 i3]
  simp only [predSum]
  rw [hX.integral_elemSum_mul hτ hc hc hcC hcC, hX.integral_elemSum_mul hτ hc hd hcC hdD,
    hX.integral_elemSum_mul hτ hd hd hdD hdD]
  -- the right side as the same combination
  have j1 := integrable_pairSum (P := P) hτ hc hc hcC hcC
  have j2 := integrable_pairSum (P := P) hτ hc hd hcC hdD
  have j3 := integrable_pairSum (P := P) hτ hd hd hdD hdD
  have e2 : ∀ ω, (∫ u in below τ ω, (stepF n (g ω) u - stepF m (g ω) u) ^ 2) =
      pairSum τ n n (coef g n) (coef g n) ω - 2 * pairSum τ n m (coef g n) (coef g m) ω +
        pairSum τ m m (coef g m) (coef g m) ω := by
    intro ω
    have k1 := integrable_stepC_mul (below τ ω) n n (fun i => coef g n i ω) (fun i => coef g n i ω)
    have k2 := integrable_stepC_mul (below τ ω) n m (fun i => coef g n i ω) (fun i => coef g m i ω)
    have k3 := integrable_stepC_mul (below τ ω) m m (fun i => coef g m i ω) (fun i => coef g m i ω)
    have e : ∀ u, (stepF n (g ω) u - stepF m (g ω) u) ^ 2 =
        stepC n (fun i => coef g n i ω) u * stepC n (fun i => coef g n i ω) u -
          2 * (stepC n (fun i => coef g n i ω) u * stepC m (fun i => coef g m i ω) u) +
          stepC m (fun i => coef g m i ω) u * stepC m (fun i => coef g m i ω) u := fun u => by
      rw [stepF_eq_stepC, stepF_eq_stepC]; simp only [coef]; ring
    simp_rw [e]
    rw [integral_combo k1 k2 k3, setIntegral_stepC_mul _ (measurableSet_below τ ω),
      setIntegral_stepC_mul _ (measurableSet_below τ ω),
      setIntegral_stepC_mul _ (measurableSet_below τ ω)]
    rfl
  simp_rw [e2]
  rw [integral_combo j1 j2 j3]
  rfl

end Limit

/-! ### The deterministic bound -/

/-- The squared distance of two step functions before `τ` is controlled by their distances to `g`. -/
theorem setIntegral_sq_stepF_sub_le {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (S : Set ℝ) (hS : MeasurableSet S) (n m : ℕ) :
    ∫ u in S, (stepF n f u - stepF m f u) ^ 2 ≤
      2 * (∫ u in Ioi 0, (stepF n f u - f u) ^ 2) + 2 * ∫ u in Ioi 0, (stepF m f u - f u) ^ 2 := by
  have hsf : ∀ k, MemLp (stepF k f) 2 (volume.restrict (Ioi 0)) := fun k => by
    refine (memLp_two_iff_integrable_sq (measurable_stepF k f).aestronglyMeasurable).2 ?_
    exact (integrable_stepF_sq k f).integrableOn
  have hn := ((hsf n).sub hf).integrable_sq
  have hm := ((hsf m).sub hf).integrable_sq
  have hnm : Integrable (fun u => (stepF n f u - stepF m f u) ^ 2) := by
    have := ((integrable_stepF_sq n f).add (integrable_stepF_sq m f)).const_mul 2
    refine Integrable.mono' this (((measurable_stepF n f).sub (measurable_stepF m f)).pow_const
      2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (stepF n f u + stepF m f u)]
  -- outside the half-line both step functions vanish
  have h0 : ∀ u, u ≤ 0 → (stepF n f u - stepF m f u) ^ 2 = 0 := fun u hu => by
    rw [stepF_eq_zero_of_le n f hu, stepF_eq_zero_of_le m f hu]; simp
  calc ∫ u in S, (stepF n f u - stepF m f u) ^ 2
      ≤ ∫ u, (stepF n f u - stepF m f u) ^ 2 :=
        setIntegral_le_integral hnm (Eventually.of_forall fun u => sq_nonneg _)
    _ = ∫ u in Ioi 0, (stepF n f u - stepF m f u) ^ 2 := by
        rw [← integral_indicator measurableSet_Ioi]
        congr 1 with u
        by_cases hu : u ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hu]
        · rw [indicator_of_notMem hu, h0 u (not_lt.1 hu)]
    _ ≤ ∫ u in Ioi 0, (2 * (stepF n f u - f u) ^ 2 + 2 * (stepF m f u - f u) ^ 2) := by
        refine setIntegral_mono hnm.integrableOn ((hn.const_mul 2).add (hm.const_mul 2))
          fun u => ?_
        nlinarith [sq_nonneg (stepF n f u - f u + (stepF m f u - f u))]
    _ = _ := integral_two_add hn hm

theorem setIntegral_sq_stepF_sub_self_le {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    {K : ℝ} (hK : ∫ u in Ioi 0, f u ^ 2 ≤ K) (n : ℕ) :
    ∫ u in Ioi 0, (stepF n f u - f u) ^ 2 ≤ 4 * K := by
  have hsf : MemLp (stepF n f) 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq (measurable_stepF n f).aestronglyMeasurable).2
      (integrable_stepF_sq n f).integrableOn
  have h1 := (hsf.sub hf).integrable_sq
  have h2 := hsf.integrable_sq
  have h3 := hf.integrable_sq
  have hst : ∫ u in Ioi 0, stepF n f u ^ 2 ≤ K :=
    (setIntegral_le_integral (integrable_stepF_sq n f)
      (Eventually.of_forall fun u => sq_nonneg _)).trans ((integral_stepF_sq_le n hf).trans hK)
  calc ∫ u in Ioi 0, (stepF n f u - f u) ^ 2
      ≤ ∫ u in Ioi 0, (2 * stepF n f u ^ 2 + 2 * f u ^ 2) := by
        have i : Integrable (fun u => 2 * stepF n f u ^ 2 + 2 * f u ^ 2) (volume.restrict (Ioi 0)) :=
          (h2.const_mul 2).add (h3.const_mul 2)
        exact setIntegral_mono h1 i fun u => by nlinarith [sq_nonneg (stepF n f u + f u)]
    _ = 2 * (∫ u in Ioi 0, stepF n f u ^ 2) + 2 * ∫ u in Ioi 0, f u ^ 2 := integral_two_add h2 h3
    _ ≤ 4 * K := by linarith

/-! ### The Cauchy property and the limit -/

section Cauchy

variable [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}

/-- **The block-average sums are Cauchy in `L²`.** -/
theorem IsSqMart.tendsto_integral_sq_predSum_sub (hX : IsSqMart 𝓗 P X (clockA τ))
    (hτ : Measurable τ) (hg : IsIntegrand 𝓗 g K) :
    Tendsto (fun p : ℕ × ℕ => ∫ ω, (predSum X g p.1 ω - predSum X g p.2 ω) ^ 2 ∂P) atTop
      (𝓝 0) := by
  simp_rw [hX.integral_sq_predSum_sub hτ hg]
  set F : ℕ × ℕ → Ω → ℝ := fun p ω =>
    ∫ u in below τ ω, (stepF p.1 (g ω) u - stepF p.2 (g ω) u) ^ 2 with hF
  -- measurability through the pairing sums
  have hFeq : ∀ p ω, F p ω = pairSum τ p.1 p.1 (coef g p.1) (coef g p.1) ω -
      2 * pairSum τ p.1 p.2 (coef g p.1) (coef g p.2) ω +
        pairSum τ p.2 p.2 (coef g p.2) (coef g p.2) ω := by
    intro p ω
    simp only [hF]
    have k1 := integrable_stepC_mul (below τ ω) p.1 p.1 (fun i => coef g p.1 i ω)
      (fun i => coef g p.1 i ω)
    have k2 := integrable_stepC_mul (below τ ω) p.1 p.2 (fun i => coef g p.1 i ω)
      (fun i => coef g p.2 i ω)
    have k3 := integrable_stepC_mul (below τ ω) p.2 p.2 (fun i => coef g p.2 i ω)
      (fun i => coef g p.2 i ω)
    have e : ∀ u, (stepF p.1 (g ω) u - stepF p.2 (g ω) u) ^ 2 =
        stepC p.1 (fun i => coef g p.1 i ω) u * stepC p.1 (fun i => coef g p.1 i ω) u -
          2 * (stepC p.1 (fun i => coef g p.1 i ω) u * stepC p.2 (fun i => coef g p.2 i ω) u) +
          stepC p.2 (fun i => coef g p.2 i ω) u * stepC p.2 (fun i => coef g p.2 i ω) u :=
      fun u => by rw [stepF_eq_stepC, stepF_eq_stepC]; simp only [coef]; ring
    simp_rw [e]
    rw [integral_combo k1 k2 k3, setIntegral_stepC_mul _ (measurableSet_below τ ω),
      setIntegral_stepC_mul _ (measurableSet_below τ ω),
      setIntegral_stepC_mul _ (measurableSet_below τ ω)]
    rfl
  have hmeas : ∀ p, AEStronglyMeasurable (F p) P := fun p => by
    have j1 := integrable_pairSum (P := P) hτ (hg.adapted p.1) (hg.adapted p.1)
      (hg.abs_coef_le p.1) (hg.abs_coef_le p.1)
    have j2 := integrable_pairSum (P := P) hτ (hg.adapted p.1) (hg.adapted p.2)
      (hg.abs_coef_le p.1) (hg.abs_coef_le p.2)
    have j3 := integrable_pairSum (P := P) hτ (hg.adapted p.2) (hg.adapted p.2)
      (hg.abs_coef_le p.2) (hg.abs_coef_le p.2)
    have := ((j1.sub (j2.const_mul 2)).add j3).aestronglyMeasurable
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    exact (hFeq p ω).symm
  have hle : ∀ p ω, F p ω ≤ 2 * (∫ u in Ioi 0, (stepF p.1 (g ω) u - g ω u) ^ 2) +
      2 * ∫ u in Ioi 0, (stepF p.2 (g ω) u - g ω u) ^ 2 := fun p ω =>
    setIntegral_sq_stepF_sub_le (hg.memLp ω) _ (measurableSet_below τ ω) p.1 p.2
  have hF0 : ∀ p ω, 0 ≤ F p ω := fun p ω => integral_nonneg fun u => sq_nonneg _
  have hbd : ∀ p ω, ‖F p ω‖ ≤ 16 * K := fun p ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 p ω)]
    have a1 := setIntegral_sq_stepF_sub_self_le (hg.memLp ω) (hg.bound ω) p.1
    have a2 := setIntegral_sq_stepF_sub_self_le (hg.memLp ω) (hg.bound ω) p.2
    exact (hle p ω).trans (by linarith)
  have hlim : ∀ ω, Tendsto (fun p => F p ω) atTop (𝓝 0) := by
    intro ω
    have t1 := (tendsto_stepF (hg.memLp ω)).comp (tendsto_fst (f := (atTop : Filter ℕ))
      (g := (atTop : Filter ℕ)))
    have t2 := (tendsto_stepF (hg.memLp ω)).comp (tendsto_snd (f := (atTop : Filter ℕ))
      (g := (atTop : Filter ℕ)))
    rw [← prod_atTop_atTop_eq]
    have t3 : Tendsto (fun p : ℕ × ℕ => 2 * (∫ u in Ioi 0, (stepF p.1 (g ω) u - g ω u) ^ 2) +
        2 * ∫ u in Ioi 0, (stepF p.2 (g ω) u - g ω u) ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
      have := (t1.const_mul 2).add (t2.const_mul 2)
      rw [mul_zero, add_zero] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3 (hF0 · ω) (hle · ω)
  have := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := F) (f := fun _ => (0 : ℝ)) (fun _ => 16 * K) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun p => Eventually.of_forall (hbd p)) (integrable_const _)
    (Eventually.of_forall hlim)
  simpa using this

theorem eLpNorm_two_eq_sqrt {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, f ω ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  congr 2
  · congr 1 with ω
    simp [Real.norm_eq_abs]
  · norm_num

/-- **The limit of the block-average sums**, in `L²` and in probability. -/
theorem IsSqMart.exists_limit_predSum (hX : IsSqMart 𝓗 P X (clockA τ)) (hτ : Measurable τ)
    (hg : IsIntegrand 𝓗 g K) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm (predSum X g n - I) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predSum X g) atTop I := by
  have hS : ∀ n, MemLp (predSum X g n) 2 P := fun n =>
    hX.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n)
  set u : ℕ → Lp ℝ 2 P := fun n => (hS n).toLp with hu
  have hdist : ∀ n m, dist (u n) (u m) = Real.sqrt (∫ ω, (predSum X g n ω - predSum X g m ω) ^ 2 ∂P) := by
    intro n m
    rw [Lp.dist_def]
    have e : (⇑(u n) - ⇑(u m)) =ᵐ[P] (predSum X g n - predSum X g m) :=
      ((hS n).coeFn_toLp.sub (hS m).coeFn_toLp)
    rw [eLpNorm_congr_ae e, eLpNorm_two_eq_sqrt ((hS n).sub (hS m)),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rfl
  have hcauchy : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [hdist]
    have := (hX.tendsto_integral_sq_predSum_sub hτ hg).sqrt
    simpa using this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLe : Tendsto (fun n => eLpNorm (predSum X g n - ⇑L) 2 P) atTop (𝓝 0) := by
    have h1 := (tendsto_iff_edist_tendsto_0.1 hL)
    refine h1.congr fun n => ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hS n).coeFn_toLp.sub (EventuallyEq.refl _ _))
  refine ⟨L, Lp.memLp L, hLe, ?_⟩
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (hS n).aestronglyMeasurable)
    (Lp.memLp L).aestronglyMeasurable hLe

end Cauchy

end IGBlueprint.Lib.N2_2Ito
