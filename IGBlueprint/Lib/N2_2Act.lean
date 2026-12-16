import IGBlueprint.Lib.N2_2Ito3

/-!
# Node 2.2, item 4: pairing a block-average sum with a variable of known bracket

`Y` is a square integrable martingale stopped at `τ` (compensator `t ∧ τ`). A square integrable `Z` has the
bracket `θ` with `Y` (`HasCross`) when, against bounded variables `c` known at `s ≤ t`,
`E[c Z (Y_t − Y_s)] = E[c (D_t − D_s)]` with `D_t = ∫_{(0,t] ∩ [0,τ)} θ`. Then
`E[Z · Σ cᵢ ΔᵢY] = E ∫_{[0,τ)} (step function of the cᵢ) θ` (`integral_mul_elemSum`), and in the limit of the
block-average sums, `E[Z I] = E ∫_{[0,τ) ∩ (0,∞)} g θ` (`integral_mul_ilim`). The isometry for the limit is
`integral_sq_ilim`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

open N2_2Avg

/-! ### Cauchy–Schwarz -/

theorem sq_integral_mul_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, g x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, f x * g x ∂μ) * t +
      ∫ x, f x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x + t * g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (f x + t * g x) ^ 2 = f x ^ 2 + (2 * t) * (f x * g x) + (t * t) * g x ^ 2 :=
      fun x => by ring
    simp_rw [e] at h0
    have j1 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul _
    have j2 : Integrable (fun x => (t * t) * g x ^ 2) μ := hgg.const_mul _
    have j3 : Integrable (fun x => f x ^ 2 + (2 * t) * (f x * g x)) μ := hff.add j1
    rw [integral_add j3 j2, integral_add hff j1, integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

theorem abs_integral_mul_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact Real.abs_le_sqrt (sq_integral_mul_le hf hg)

/-- `L²` convergence in the form of the integral of the square. -/
theorem tendsto_integral_sq_of_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P) (h : Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, f n ω ^ 2 ∂P) atTop (𝓝 0) := by
  have e : ∀ n, eLpNorm (f n) 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, f n ω ^ 2 ∂P)) := fun n =>
    eLpNorm_two_eq_sqrt (hf n)
  simp_rw [e] at h
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_zero] at h1
  have h2 := h1.pow 2
  rw [zero_pow two_ne_zero] at h2
  refine h2.congr fun n => ?_
  exact Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-! ### The drift and the cross bracket -/

/-- The drift `D_t = ∫_{(0,t] ∩ [0,τ)} θ`. -/
def driftT (θ : Ω → ℝ → ℝ) (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in Ioc 0 (t : ℝ) ∩ below τ ω, θ ω u

/-- **The bracket of `Z` with `Y` is `θ`**, tested against bounded variables known at the left end. -/
def HasCross (𝓗 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z : Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ)
    (θ : Ω → ℝ → ℝ) (τ : Ω → ℝ≥0∞) : Prop :=
  ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ c : Ω → ℝ, StronglyMeasurable[𝓗 s] c → ∀ C : ℝ, (∀ ω, |c ω| ≤ C) →
    ∫ ω, c ω * (Z ω * (Y t ω - Y s ω)) ∂P = ∫ ω, c ω * (driftT θ τ t ω - driftT θ τ s ω) ∂P

variable {θ : Ω → ℝ → ℝ} {τ : Ω → ℝ≥0∞}

theorem driftT_sub {ω : Ω} (hθ : ∀ b, IntegrableOn (θ ω) (Ioc 0 b)) {s t : ℝ≥0} (hst : s ≤ t) :
    driftT θ τ t ω - driftT θ τ s ω = ∫ u in Ioc (s : ℝ) t ∩ below τ ω, θ ω u := by
  have hU : Ioc 0 (t : ℝ) ∩ below τ ω = (Ioc 0 (s : ℝ) ∩ below τ ω) ∪ (Ioc (s : ℝ) t ∩ below τ ω) := by
    rw [← union_inter_distrib_right, Ioc_union_Ioc_eq_Ioc s.coe_nonneg (by exact_mod_cast hst)]
  have hd : Disjoint (Ioc 0 (s : ℝ) ∩ below τ ω) (Ioc (s : ℝ) t ∩ below τ ω) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_left inter_subset_left
  have i1 : IntegrableOn (θ ω) (Ioc 0 (s : ℝ) ∩ below τ ω) := (hθ s).mono_set inter_subset_left
  have i2 : IntegrableOn (θ ω) (Ioc (s : ℝ) t ∩ below τ ω) :=
    (hθ t).mono_set (inter_subset_left.trans (Ioc_subset_Ioc_left s.coe_nonneg))
  rw [driftT, driftT, hU, setIntegral_union hd (measurableSet_Ioc.inter (measurableSet_below τ ω)) i1 i2]
  ring

theorem blk_subset (n i : ℕ) : blk n i ⊆ Ioc 0 (grid n (i + 1)) :=
  Ioc_subset_Ioc_left (grid_nonneg n i)

/-- The integral before `τ` of a step function times `θ`, as a sum of drift increments. -/
theorem setIntegral_stepC_mul_eq {ω : Ω} (hθ : ∀ b, IntegrableOn (θ ω) (Ioc 0 b)) (n : ℕ) (a : ℕ → ℝ) :
    ∫ u in below τ ω, stepC n a u * θ ω u =
      ∑ i ∈ Finset.range ((n + 1) ^ 2),
        a i * (driftT θ τ (gridT n (i + 1)) ω - driftT θ τ (gridT n i) ω) := by
  have e : ∀ u, stepC n a u * θ ω u =
      ∑ i ∈ Finset.range ((n + 1) ^ 2), (blk n i).indicator (fun u => a i * θ ω u) u := by
    intro u
    rw [stepC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ blk n i <;> simp [hu, indicator]
  have hint : ∀ i, Integrable ((blk n i).indicator (fun u => a i * θ ω u)) (volume.restrict (below τ ω)) :=
    fun i => ((integrable_indicator_iff measurableSet_Ioc).2
      (((hθ (grid n (i + 1))).mono_set (blk_subset n i)).const_mul (a i))).integrableOn
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator (show MeasurableSet (blk n i) from measurableSet_Ioc), integral_const_mul,
    driftT_sub hθ (gridT_mono n (Nat.le_succ i)), inter_comm]
  rfl

/-- **The pairing of `Z` with an elementary sum.** -/
theorem integral_mul_elemSum {Y : ℝ≥0 → Ω → ℝ} (hY : IsSqMart 𝓗 P Y (clockA τ)) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) (hcross : HasCross 𝓗 P Z Y θ τ) (hθ : ∀ ω b, IntegrableOn (θ ω) (Ioc 0 b))
    (hD : ∀ t, Integrable (driftT θ τ t) P) {n : ℕ} {c : ℕ → Ω → ℝ}
    (hc : ∀ i, StronglyMeasurable[𝓗 (gridT n i)] (c i)) {C : ℝ} (hcC : ∀ i ω, |c i ω| ≤ C) :
    ∫ ω, Z ω * elemSum Y n c ω ∂P =
      ∫ ω, (∫ u in below τ ω, stepC n (fun i => c i ω) u * θ ω u) ∂P := by
  have hterm : ∀ i, Integrable (fun ω => c i ω * (Z ω * (Y (gridT n (i + 1)) ω - Y (gridT n i) ω))) P := by
    intro i
    have := (memLp_bdd_mul (hc i) (hcC i) hZ).integrable_mul ((hY.memLp (gridT n (i + 1))).sub
      (hY.memLp (gridT n i)))
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have hterm2 : ∀ i, Integrable (fun ω => c i ω *
      (driftT θ τ (gridT n (i + 1)) ω - driftT θ τ (gridT n i) ω)) P := by
    intro i
    refine ((hD _).sub (hD _)).bdd_mul (c := C) ((hc i).mono (𝓗.le _)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hcC i ω
  have e1 : ∀ ω, Z ω * elemSum Y n c ω = ∑ i ∈ Finset.range ((n + 1) ^ 2),
      c i ω * (Z ω * (Y (gridT n (i + 1)) ω - Y (gridT n i) ω)) := by
    intro ω
    rw [elemSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e2 : ∀ ω, ∫ u in below τ ω, stepC n (fun i => c i ω) u * θ ω u =
      ∑ i ∈ Finset.range ((n + 1) ^ 2),
        c i ω * (driftT θ τ (gridT n (i + 1)) ω - driftT θ τ (gridT n i) ω) := fun ω =>
    setIntegral_stepC_mul_eq (hθ ω) n _
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun i _ => hterm i, integral_finsetSum _ fun i _ => hterm2 i]
  exact Finset.sum_congr rfl fun i _ =>
    hcross (gridT_mono n (Nat.le_succ i)) (c i) (hc i) C (hcC i)

/-! ### The limit -/

section Limit

variable [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ → ℝ} {K : ℝ}

theorem stepF_restrict_eq (n : ℕ) (f : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S) (h : ℝ → ℝ) :
    ∫ u in S, stepF n f u * h u = ∫ u in S ∩ Ioi 0, stepF n f u * h u := by
  rw [← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun hS fun u _ => ?_
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu, stepF_eq_zero_of_le n f (not_lt.1 hu), zero_mul]

theorem memLp_restrict_Ioi {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) (S : Set ℝ) :
    MemLp f 2 (volume.restrict (S ∩ Ioi 0)) :=
  hf.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)

theorem memLp_stepF (n : ℕ) (f : ℝ → ℝ) (S : Set ℝ) : MemLp (stepF n f) 2 (volume.restrict S) :=
  (memLp_two_iff_integrable_sq (measurable_stepF n f).aestronglyMeasurable).2
    (integrable_stepF_sq n f).integrableOn

theorem setIntegral_sq_sub_le_Ioi (n : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (S : Set ℝ) :
    ∫ u in S ∩ Ioi 0, (stepF n f u - f u) ^ 2 ≤ ∫ u in Ioi 0, (stepF n f u - f u) ^ 2 :=
  setIntegral_mono_set (((memLp_stepF n f _).sub hf).integrable_sq)
    (Eventually.of_forall fun u => sq_nonneg _) (Eventually.of_forall inter_subset_right)

/-- **The pairing with the limit.** -/
theorem integral_mul_ilim (hY : IsSqMart 𝓗 P Y (clockA τ)) (hg : IsIntegrand 𝓗 g K) {I : Ω → ℝ}
    (hIL : Tendsto (fun n => eLpNorm (predSum Y g n - I) 2 P) atTop (𝓝 0)) (hI : MemLp I 2 P)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hcross : HasCross 𝓗 P Z Y θ τ)
    (hθ : ∀ ω b, IntegrableOn (θ ω) (Ioc 0 b)) (hD : ∀ t, Integrable (driftT θ τ t) P)
    (hθ2 : ∀ ω, MemLp (θ ω) 2 (volume.restrict (below τ ω ∩ Ioi 0))) {K' : ℝ}
    (hθK : ∀ ω, ∫ u in below τ ω ∩ Ioi 0, θ ω u ^ 2 ≤ K') :
    ∫ ω, Z ω * I ω ∂P = ∫ ω, (∫ u in below τ ω ∩ Ioi 0, g ω u * θ ω u) ∂P := by
  have hS : ∀ n, MemLp (predSum Y g n) 2 P := fun n =>
    hY.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n)
  -- the left sides converge
  have hL : Tendsto (fun n => ∫ ω, Z ω * predSum Y g n ω ∂P) atTop (𝓝 (∫ ω, Z ω * I ω ∂P)) := by
    have h2 := tendsto_integral_sq_of_eLpNorm (fun n => (hS n).sub hI) hIL
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => Real.sqrt (∫ ω, Z ω ^ 2 ∂P) *
        Real.sqrt (∫ ω, (predSum Y g n - I) ω ^ 2 ∂P)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto _).comp h2).const_mul (Real.sqrt (∫ ω, Z ω ^ 2 ∂P))
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
    have i1 : Integrable (fun ω => Z ω * predSum Y g n ω) P := hZ.integrable_mul (hS n)
    have i2 : Integrable (fun ω => Z ω * I ω) P := hZ.integrable_mul hI
    rw [Real.norm_eq_abs, ← integral_sub i1 i2]
    have e : (fun ω => Z ω * predSum Y g n ω - Z ω * I ω) = fun ω => Z ω * (predSum Y g n - I) ω :=
      funext fun ω => by simp only [Pi.sub_apply]; ring
    rw [e]
    exact abs_integral_mul_le hZ ((hS n).sub hI)
  -- the right sides converge
  set F : ℕ → Ω → ℝ := fun n ω => ∫ u in below τ ω ∩ Ioi 0, stepF n (g ω) u * θ ω u with hF
  have hFe : ∀ n ω, F n ω = ∫ u in below τ ω, stepC n (fun i => coef g n i ω) u * θ ω u := by
    intro n ω
    rw [hF]
    simp only
    rw [← stepF_restrict_eq n (g ω) _ (measurableSet_below τ ω)]
    rfl
  have hFm : ∀ n, AEStronglyMeasurable (F n) P := by
    intro n
    have hsum : AEStronglyMeasurable (fun ω => ∑ i ∈ Finset.range ((n + 1) ^ 2),
        coef g n i ω * (driftT θ τ (gridT n (i + 1)) ω - driftT θ τ (gridT n i) ω)) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (((hg.adapted n i).mono (𝓗.le _)).aestronglyMeasurable).mul
          (((hD _).sub (hD _)).aestronglyMeasurable)
    refine hsum.congr (Eventually.of_forall fun ω => ?_)
    rw [hFe, setIntegral_stepC_mul_eq (hθ ω)]
  have hbd : ∀ n ω, ‖F n ω‖ ≤ Real.sqrt K * Real.sqrt K' := by
    intro n ω
    rw [Real.norm_eq_abs]
    refine (abs_integral_mul_le (memLp_stepF n (g ω) _) (hθ2 ω)).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hθK ω)) (Real.sqrt_nonneg _))
    refine (setIntegral_le_integral (integrable_stepF_sq n (g ω))
      (Eventually.of_forall fun u => sq_nonneg _)).trans ((integral_stepF_sq_le n (hg.memLp ω)).trans
        (hg.bound ω))
  have hlim : ∀ ω, Tendsto (fun n => F n ω) atTop
      (𝓝 (∫ u in below τ ω ∩ Ioi 0, g ω u * θ ω u)) := by
    intro ω
    have hgS := memLp_restrict_Ioi (hg.memLp ω) (below τ ω)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun n => Real.sqrt (∫ u in Ioi 0, (stepF n (g ω) u - g ω u) ^ 2) *
        Real.sqrt K') atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto _).comp (tendsto_stepF (hg.memLp ω))).mul_const
        (Real.sqrt K')
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
    rw [Real.norm_eq_abs, hF]
    simp only
    have i1 : Integrable (fun u => stepF n (g ω) u * θ ω u) (volume.restrict (below τ ω ∩ Ioi 0)) :=
      (memLp_stepF n (g ω) _).integrable_mul (hθ2 ω)
    have i2 : Integrable (fun u => g ω u * θ ω u) (volume.restrict (below τ ω ∩ Ioi 0)) :=
      hgS.integrable_mul (hθ2 ω)
    rw [← integral_sub i1 i2]
    have e : (fun u => stepF n (g ω) u * θ ω u - g ω u * θ ω u) =
        fun u => (stepF n (g ω) - g ω) u * θ ω u :=
      funext fun u => by simp only [Pi.sub_apply]; ring
    rw [e]
    refine (abs_integral_mul_le ((memLp_stepF n (g ω) _).sub hgS) (hθ2 ω)).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt (hθK ω)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    exact setIntegral_sq_sub_le_Ioi n (hg.memLp ω) (below τ ω)
  have hR := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
    (f := fun ω => ∫ u in below τ ω ∩ Ioi 0, g ω u * θ ω u) (fun _ => Real.sqrt K * Real.sqrt K')
    hFm (integrable_const _) (fun n => Eventually.of_forall (hbd n)) (Eventually.of_forall hlim)
  have hEq : ∀ n, ∫ ω, Z ω * predSum Y g n ω ∂P = ∫ ω, F n ω ∂P := by
    intro n
    rw [predSum]
    refine (integral_mul_elemSum hY hZ hcross hθ hD (c := coef g n) (hg.adapted n)
      (hg.abs_coef_le n)).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun ω => (hFe n ω).symm)
  simp_rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

/-- **The isometry for the limit.** -/
theorem integral_sq_ilim (hY : IsSqMart 𝓗 P Y (clockA τ)) (hτ : Measurable τ) (hg : IsIntegrand 𝓗 g K)
    {I : Ω → ℝ} (hIL : Tendsto (fun n => eLpNorm (predSum Y g n - I) 2 P) atTop (𝓝 0))
    (hI : MemLp I 2 P) :
    ∫ ω, I ω ^ 2 ∂P = ∫ ω, (∫ u in below τ ω ∩ Ioi 0, g ω u ^ 2) ∂P := by
  have hS : ∀ n, MemLp (predSum Y g n) 2 P := fun n =>
    hY.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n)
  -- the left sides
  have hL : Tendsto (fun n => ∫ ω, predSum Y g n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, I ω ^ 2 ∂P)) := by
    have h2 := tendsto_integral_sq_of_eLpNorm (fun n => (hS n).sub hI) hIL
    have hc : Tendsto (fun n => ∫ ω, I ω * (predSum Y g n - I) ω ∂P) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : Tendsto (fun n => Real.sqrt (∫ ω, I ω ^ 2 ∂P) *
          Real.sqrt (∫ ω, (predSum Y g n - I) ω ^ 2 ∂P)) atTop (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto _).comp h2).const_mul (Real.sqrt (∫ ω, I ω ^ 2 ∂P))
        simpa using this
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
      rw [sub_zero, Real.norm_eq_abs]
      exact abs_integral_mul_le hI ((hS n).sub hI)
    have hsum := h2.add (hc.const_mul 2)
    rw [mul_zero, add_zero] at hsum
    have hsum' := hsum.add_const (∫ ω, I ω ^ 2 ∂P)
    rw [zero_add] at hsum'
    refine hsum'.congr fun n => ?_
    have i1 : Integrable (fun ω => (predSum Y g n - I) ω ^ 2) P := ((hS n).sub hI).integrable_sq
    have i2 : Integrable (fun ω => I ω * (predSum Y g n - I) ω) P := hI.integrable_mul ((hS n).sub hI)
    have i2' : Integrable (fun ω => 2 * (I ω * (predSum Y g n - I) ω)) P := i2.const_mul 2
    have i12 : Integrable (fun ω => (predSum Y g n - I) ω ^ 2 + 2 * (I ω * (predSum Y g n - I) ω)) P :=
      i1.add i2'
    have i3 : Integrable (fun ω => I ω ^ 2) P := hI.integrable_sq
    rw [← integral_const_mul, ← integral_add i1 i2', ← integral_add i12 i3]
    congr 1 with ω
    simp only [Pi.sub_apply]
    ring
  -- the right sides
  set F : ℕ → Ω → ℝ := fun n ω => ∫ u in below τ ω, stepF n (g ω) u ^ 2 with hF
  have hFeq : ∀ n ω, F n ω = pairSum τ n n (coef g n) (coef g n) ω := by
    intro n ω
    rw [hF]
    simp only
    have e : ∀ u, stepF n (g ω) u ^ 2 =
        stepC n (fun i => coef g n i ω) u * stepC n (fun i => coef g n i ω) u := fun u => by
      rw [stepF_eq_stepC, sq]; rfl
    simp_rw [e]
    rw [setIntegral_stepC_mul _ (measurableSet_below τ ω)]
    rfl
  have hFm : ∀ n, AEStronglyMeasurable (F n) P := fun n => by
    have j := integrable_pairSum (P := P) hτ (hg.adapted n) (hg.adapted n) (hg.abs_coef_le n)
      (hg.abs_coef_le n)
    exact j.aestronglyMeasurable.congr (Eventually.of_forall fun ω => (hFeq n ω).symm)
  have hbd : ∀ n ω, ‖F n ω‖ ≤ K := by
    intro n ω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => sq_nonneg _)]
    exact (setIntegral_le_integral (integrable_stepF_sq n (g ω))
      (Eventually.of_forall fun u => sq_nonneg _)).trans ((integral_stepF_sq_le n (hg.memLp ω)).trans
        (hg.bound ω))
  have hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (∫ u in below τ ω ∩ Ioi 0, g ω u ^ 2)) := by
    intro ω
    have hgS := memLp_restrict_Ioi (hg.memLp ω) (below τ ω)
    set S := below τ ω ∩ Ioi 0 with hSdef
    have hFS : ∀ n, F n ω = ∫ u in S, stepF n (g ω) u ^ 2 := by
      intro n
      rw [hF]
      simp only
      have := stepF_restrict_eq n (g ω) (below τ ω) (measurableSet_below τ ω) (stepF n (g ω))
      simp only [← sq] at this
      exact this
    have hd := tendsto_stepF (hg.memLp ω)
    have hdS : Tendsto (fun n => ∫ u in S, (stepF n (g ω) u - g ω u) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
        (fun n => integral_nonneg fun u => sq_nonneg _)
        (fun n => setIntegral_sq_sub_le_Ioi n (hg.memLp ω) (below τ ω))
    have hc : Tendsto (fun n => ∫ u in S, g ω u * (stepF n (g ω) - g ω) u) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : Tendsto (fun n => Real.sqrt (∫ u in S, g ω u ^ 2) *
          Real.sqrt (∫ u in S, (stepF n (g ω) - g ω) u ^ 2)) atTop (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto _).comp hdS).const_mul
          (Real.sqrt (∫ u in S, g ω u ^ 2))
        simpa using this
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
      rw [sub_zero, Real.norm_eq_abs]
      exact abs_integral_mul_le hgS ((memLp_stepF n (g ω) S).sub hgS)
    have hsum := (hdS.add (hc.const_mul 2)).add_const (∫ u in S, g ω u ^ 2)
    rw [mul_zero, add_zero, zero_add] at hsum
    refine hsum.congr fun n => ?_
    rw [hFS]
    have i1 : Integrable (fun u => (stepF n (g ω) u - g ω u) ^ 2) (volume.restrict S) :=
      ((memLp_stepF n (g ω) S).sub hgS).integrable_sq
    have i2 : Integrable (fun u => g ω u * (stepF n (g ω) - g ω) u) (volume.restrict S) :=
      hgS.integrable_mul ((memLp_stepF n (g ω) S).sub hgS)
    have i2' : Integrable (fun u => 2 * (g ω u * (stepF n (g ω) - g ω) u)) (volume.restrict S) :=
      i2.const_mul 2
    have i12 : Integrable (fun u => (stepF n (g ω) u - g ω u) ^ 2 +
        2 * (g ω u * (stepF n (g ω) - g ω) u)) (volume.restrict S) := i1.add i2'
    have i3 : Integrable (fun u => g ω u ^ 2) (volume.restrict S) := hgS.integrable_sq
    rw [← integral_const_mul, ← integral_add i1 i2', ← integral_add i12 i3]
    congr 1 with u
    simp only [Pi.sub_apply]
    ring
  have hR := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
    (f := fun ω => ∫ u in below τ ω ∩ Ioi 0, g ω u ^ 2) (fun _ => K)
    hFm (integrable_const _) (fun n => Eventually.of_forall (hbd n)) (Eventually.of_forall hlim)
  have hEq : ∀ n, ∫ ω, predSum Y g n ω ^ 2 ∂P = ∫ ω, F n ω ∂P := by
    intro n
    have := hY.integral_elemSum_mul_eq hτ (c := coef g n) (d := coef g n) (hg.adapted n)
      (hg.adapted n) (hg.abs_coef_le n) (hg.abs_coef_le n)
    rw [predSum]
    simp only [sq]
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hF, sq, stepF_eq_stepC]
    rfl
  simp_rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

end Limit

end IGBlueprint.Lib.N2_2Ito
