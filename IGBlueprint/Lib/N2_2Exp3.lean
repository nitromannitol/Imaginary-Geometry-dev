import IGBlueprint.Lib.N2_2Exp2

/-!
# Node 2.2, item 3: the exponential martingale of the stochastic integral

On the grid `i / (n + 1)` with the block averages of `g` as coefficients, the product of the
exponential cells of the Brownian motion is bounded by `exp (K / 2)`, and at a stop `σ` it equals
`exp(-i Sₙ(σ) + ½ ∫_{[0,σ)} stepFₙ²)`, where `Sₙ(σ)` is the block-average sum against the
Brownian motion stopped at `σ`. Passing to the limit gives, for stops `σ ≤ σ'` and `A` known at `σ`,
`∫_A exp(-i I(σ') + ½ Q(σ')) = ∫_A exp(-i I(σ) + ½ Q(σ))` (`setIntegral_expMart_eq`), where `I` is
the stochastic integral and `Q(σ) = ∫_{(0,σ)} g²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

open IGBlueprint.Lib.N2_2Avg InteractingSLE InteractingSLE.WholeField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Deterministic facts -/

/-- Increments over the clamped time are increments over the times stopped at `r`. -/
theorem sub_clampT {α : Type*} [AddGroup α] (F : ℝ≥0 → α) {a b : ℝ≥0} (hab : a ≤ b) (r : ℝ≥0) :
    F (clampT a b r) - F a = F (min b r) - F (min a r) := by
  rcases le_total r a with hra | har
  · rw [clampT_of_le_left hab hra, min_eq_right hra, min_eq_right (hra.trans hab), sub_self,
      sub_self]
  rcases le_total r b with hrb | hbr
  · have : clampT a b r = r := by simp [clampT, hrb, har]
    rw [this, min_eq_right hrb, min_eq_left har]
  · rw [clampT_of_ge_right hab hbr, min_eq_left hbr, min_eq_left (hab.trans hbr)]

theorem clampT_sub_coe {a b : ℝ≥0} (hab : a ≤ b) (r : ℝ≥0) :
    ((clampT a b r : ℝ≥0) : ℝ) - a = ((min b r : ℝ≥0) : ℝ) - ((min a r : ℝ≥0) : ℝ) :=
  sub_clampT (fun t : ℝ≥0 => (t : ℝ)) hab r

theorem stepF_eq_zero_of_nonpos' (n : ℕ) (f : ℝ → ℝ) {u : ℝ} (hu : u ∉ Ioi (0 : ℝ)) :
    stepF n f u = 0 := stepF_eq_zero_of_le n f (not_lt.1 hu)

theorem setIntegral_stepF_sq_eq_inter (n : ℕ) (f : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ u in S, stepF n f u ^ 2 = ∫ u in S ∩ Ioi 0, stepF n f u ^ 2 := by
  rw [← setIntegral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun hS fun u _ => ?_
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hu]
  · rw [indicator_of_notMem hu, stepF_eq_zero_of_nonpos' n f hu]; simp

/-- The squares integrated over a set converge along an `L²` convergent sequence. -/
theorem tendsto_setIntegral_sq_of_tendsto {ν : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν) {M : ℝ} (hfM : ∀ n, ∫ u, f n u ^ 2 ∂ν ≤ M)
    (h : Tendsto (fun n => ∫ u, (f n u - g u) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, f n u ^ 2 ∂ν) atTop (𝓝 (∫ u, g u ^ 2 ∂ν)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set b := ∫ u, g u ^ 2 ∂ν
  have hb0 : 0 ≤ b := integral_nonneg fun u => sq_nonneg _
  set M' := max M b + 1 with hM'
  have hM'pos : 0 < M' := by have := le_max_right M b; linarith
  set δ := η / (2 * M') with hδ
  have hδpos : 0 < δ := by positivity
  have hδM : δ * M' = η / 2 := by rw [hδ]; field_simp
  have hlim := (h.const_mul (1 + 1 / δ))
  rw [mul_zero, Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim (η / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  have he0 : 0 ≤ ∫ u, (f n u - g u) ^ 2 ∂ν := integral_nonneg fun u => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
  have i1 := (hf n).integrable_sq
  have i2 := hg.integrable_sq
  have i3 := ((hf n).sub hg).integrable_sq
  -- the two one-sided bounds
  have key : ∀ x y : ℝ, x ^ 2 ≤ (1 + δ) * y ^ 2 + (1 + 1 / δ) * (x - y) ^ 2 := by
    intro x y
    have h2 : 2 * (y * (x - y)) ≤ δ * y ^ 2 + 1 / δ * (x - y) ^ 2 := by
      have := sq_nonneg (δ * y - (x - y))
      have e : δ * y ^ 2 + 1 / δ * (x - y) ^ 2 - 2 * (y * (x - y)) =
          (δ * y - (x - y)) ^ 2 / δ := by field_simp; ring
      nlinarith [div_nonneg this hδpos.le]
    nlinarith
  have h1 : ∫ u, f n u ^ 2 ∂ν ≤ (1 + δ) * b + (1 + 1 / δ) * ∫ u, (f n u - g u) ^ 2 ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    have i4 : Integrable (fun u => (1 + δ) * g u ^ 2) ν := i2.const_mul _
    have i5 : Integrable (fun u => (1 + 1 / δ) * (f n u - g u) ^ 2) ν := i3.const_mul _
    rw [← integral_add i4 i5]
    exact integral_mono i1 (i4.add i5) fun u => key (f n u) (g u)
  have h2 : b ≤ (1 + δ) * ∫ u, f n u ^ 2 ∂ν + (1 + 1 / δ) * ∫ u, (f n u - g u) ^ 2 ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul]
    have i4 : Integrable (fun u => (1 + δ) * f n u ^ 2) ν := i1.const_mul _
    have i5 : Integrable (fun u => (1 + 1 / δ) * (f n u - g u) ^ 2) ν := i3.const_mul _
    rw [← integral_add i4 i5]
    refine integral_mono i2 (i4.add i5) fun u => ?_
    have := key (g u) (f n u)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (g u - f n u), sq_nonneg (f n u - g u)]
  have hbM : b ≤ M' := by have := le_max_right M b; linarith
  have hfM' : ∫ u, f n u ^ 2 ∂ν ≤ M' := by have := le_max_left M b; linarith [hfM n]
  have hf0 : 0 ≤ ∫ u, f n u ^ 2 ∂ν := integral_nonneg fun u => sq_nonneg _
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hbM hδpos.le,
    mul_le_mul_of_nonneg_left hfM' hδpos.le]

/-- **The squares of the step functions integrated over a set converge.** -/
theorem tendsto_setIntegral_stepF_sq {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n => ∫ u in S, stepF n f u ^ 2) atTop (𝓝 (∫ u in S ∩ Ioi 0, f u ^ 2)) := by
  simp_rw [setIntegral_stepF_sq_eq_inter _ f hS]
  have hsub : S ∩ Ioi 0 ⊆ Ioi (0 : ℝ) := inter_subset_right
  have hν : volume.restrict (S ∩ Ioi 0) ≤ volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_mono hsub le_rfl
  have hsf : ∀ n, MemLp (stepF n f) 2 (volume.restrict (Ioi 0)) := fun n =>
    (memLp_two_iff_integrable_sq (measurable_stepF n f).aestronglyMeasurable).2
      (integrable_stepF_sq n f).integrableOn
  refine tendsto_setIntegral_sq_of_tendsto (fun n => (hsf n).mono_measure hν)
    (hf.mono_measure hν) (M := ∫ u in Ioi 0, f u ^ 2) (fun n => ?_) ?_
  · exact (setIntegral_le_integral (integrable_stepF_sq n f)
      (Eventually.of_forall fun u => sq_nonneg _)).trans (integral_stepF_sq_le n hf)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_stepF hf)
      (fun n => integral_nonneg fun u => sq_nonneg _) fun n => ?_
    exact setIntegral_mono_set (((hsf n).sub hf).integrable_sq)
      (Eventually.of_forall fun u => sq_nonneg _) (Eventually.of_forall hsub)

theorem setIntegral_stepF_sq_eq_sum (n : ℕ) (f : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ u in S, stepF n f u ^ 2 = ∑ i ∈ Finset.range ((n + 1) ^ 2),
      avgB n f i ^ 2 * volume.real (blk n i ∩ S) := by
  simp_rw [stepF_sq]
  have hint : ∀ i, Integrable ((Ioc (grid n i) (grid n (i + 1))).indicator
      (fun _ : ℝ => avgB n f i ^ 2)) (volume.restrict S) := fun i =>
    ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).integrableOn
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm,
    inter_comm]
  rfl

/-! ### The grid exponential -/

theorem gridT_monotone (n : ℕ) : Monotone (gridT n) := fun _ _ h => gridT_mono n h

theorem continuous_cellC {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : Continuous (X · ω)) (a b : ℝ≥0)
    (c : Ω → ℝ) : Continuous fun t => cellC X a b c t ω := by
  have hcl : Continuous (clampT a b) := continuous_const.max (continuous_const.min continuous_id)
  have h1 : Continuous fun t => X (clampT a b t) ω := hX.comp hcl
  unfold cellC
  refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (h1.sub continuous_const))).mul continuous_const)).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp ?_))
  exact ((continuous_const.mul ((NNReal.continuous_coe.comp hcl).sub continuous_const)).div_const 2)

theorem continuous_cellProd {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : Continuous (X · ω)) (T : ℕ → ℝ≥0)
    (c : ℕ → Ω → ℝ) (N : ℕ) : Continuous fun t => cellProd X T c N t ω := by
  unfold cellProd
  exact continuous_finset_prod _ fun i _ => continuous_cellC hX _ _ _

/-- **The sharp bound** `exp (K / 2)` on the grid exponential. -/
theorem norm_cellProd_grid_le {𝓔 : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand 𝓔 g K) (X : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    ‖cellProd X (gridT n) (coef g n) ((n + 1) ^ 2) t ω‖ ≤ Real.exp (K / 2) := by
  rw [cellProd, norm_prod]
  simp_rw [norm_cellC]
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  have hmesh : ∀ i, ((gridT n (i + 1) : ℝ≥0) : ℝ) - gridT n i = mesh n := fun i => by
    rw [coe_gridT, coe_gridT, grid_succ]; ring
  calc ∑ i ∈ Finset.range ((n + 1) ^ 2),
        coef g n i ω ^ 2 * (((clampT (gridT n i) (gridT n (i + 1)) t : ℝ≥0) : ℝ) - gridT n i) / 2
      ≤ ∑ i ∈ Finset.range ((n + 1) ^ 2), avgB n (g ω) i ^ 2 * mesh n / 2 := by
        refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ two_pos.le
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← hmesh i]
        have : ((clampT (gridT n i) (gridT n (i + 1)) t : ℝ≥0) : ℝ) ≤ gridT n (i + 1) := by
          exact_mod_cast clampT_le (gridT_mono n (Nat.le_succ i)) t
        linarith
    _ = (∫ u, stepF n (g ω) u ^ 2) / 2 := by
        rw [integral_stepF_sq, Finset.sum_div]
    _ ≤ K / 2 := by
        refine div_le_div_of_nonneg_right ?_ two_pos.le
        exact (integral_stepF_sq_le n (hg.memLp ω)).trans (hg.bound ω)

/-- The compensator sum of the grid exponential. -/
def qsum (g : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range ((n + 1) ^ 2),
    coef g n i ω ^ 2 * (clockA σ (gridT n (i + 1)) ω - clockA σ (gridT n i) ω)

theorem qsum_eq (g : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    qsum g σ n ω = ∫ u in below σ ω, stepF n (g ω) u ^ 2 := by
  rw [setIntegral_stepF_sq_eq_sum n _ (measurableSet_below σ ω), qsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show blk n i = Ioc ((gridT n i : ℝ≥0) : ℝ) ((gridT n (i + 1) : ℝ≥0) : ℝ) from rfl,
    volume_Ioc_inter_below (gridT_mono n (Nat.le_succ i))]
  rfl

theorem measurable_qsum {𝓔 : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand 𝓔 g K) {σ : Ω → ℝ≥0∞} (hσ : Measurable σ) (n : ℕ) :
    Measurable (qsum g σ n) :=
  Finset.measurable_sum _ fun i _ =>
    ((((hg.adapted n i).mono (𝓔.le _)).measurable.pow_const 2)).mul
      ((measurable_clockA hσ _).sub (measurable_clockA hσ _))

/-- The integral of `g²` before `σ`. -/
def Qf (g : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0∞) (ω : Ω) : ℝ := ∫ u in below σ ω ∩ Ioi 0, g ω u ^ 2

theorem tendsto_qsum {𝓔 : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand 𝓔 g K) (σ : Ω → ℝ≥0∞) (ω : Ω) :
    Tendsto (fun n => qsum g σ n ω) atTop (𝓝 (Qf g σ ω)) := by
  simp_rw [qsum_eq]
  exact tendsto_setIntegral_stepF_sq (hg.memLp ω) (measurableSet_below σ ω)

theorem qsum_le {𝓔 : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand 𝓔 g K) (σ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : qsum g σ n ω ≤ K := by
  rw [qsum_eq]
  exact (setIntegral_le_integral (integrable_stepF_sq n _)
    (Eventually.of_forall fun u => sq_nonneg _)).trans
    ((integral_stepF_sq_le n (hg.memLp ω)).trans (hg.bound ω))

theorem untopA_coe' (a : ℝ≥0) : ((a : WithTop ℝ≥0)).untopA = a := rfl

theorem untopA_min_of_le {t T : ℝ≥0} (htT : t ≤ T) (x : WithTop ℝ≥0) :
    (min (t : WithTop ℝ≥0) x).untopA = min t (min x (T : WithTop ℝ≥0)).untopA := by
  induction x using WithTop.recTopCoe with
  | top =>
    rw [min_top_right, show min ⊤ (T : WithTop ℝ≥0) = T from min_eq_right le_top,
      untopA_coe', untopA_coe', min_eq_left htT]
  | coe s =>
    rw [← WithTop.coe_min, ← WithTop.coe_min, untopA_coe', untopA_coe', ← min_assoc,
      min_eq_left ((min_le_left t s).trans htT)]

/-- **The grid exponential at a stop.** -/
theorem stoppedValue_cellProd_grid (W : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (n : ℕ)
    (σ : Ω → ℝ≥0∞) (ω : Ω) :
    stoppedValue (cellProd W (gridT n) (coef g n) ((n + 1) ^ 2))
      (fun ω => min (σ ω : WithTop ℝ≥0) ((gridT n ((n + 1) ^ 2) : ℝ≥0) : WithTop ℝ≥0)) ω =
      Complex.exp ((((-predSum (stoppedProcess W σ) g n ω) : ℝ) : ℂ) * Complex.I +
        ((qsum g σ n ω / 2 : ℝ) : ℂ)) := by
  set N := (n + 1) ^ 2 with hN
  set T := gridT n N with hT
  set r : ℝ≥0 := (min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA with hr
  have hX : ∀ j, j ≤ N → stoppedProcess W σ (gridT n j) ω = W (min (gridT n j) r) ω := by
    intro j hj
    simp only [stoppedProcess]
    exact congrArg (fun s => W s ω) (untopA_min_of_le (gridT_mono n hj) (σ ω))
  have hA : ∀ j, j ≤ N → clockA σ (gridT n j) ω = ((min (gridT n j) r : ℝ≥0) : ℝ) := by
    intro j hj
    simp only [clockA]
    rw [← untopA_min_coe_toReal]
    exact congrArg (fun s : ℝ≥0 => (s : ℝ)) (untopA_min_of_le (gridT_mono n hj) (σ ω))
  have hsv : stoppedValue (cellProd W (gridT n) (coef g n) N)
      (fun ω => min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)) ω =
      cellProd W (gridT n) (coef g n) N r ω := rfl
  rw [hsv, cellProd]
  have hcell : ∀ i ∈ Finset.range N, cellC W (gridT n i) (gridT n (i + 1)) (coef g n i) r ω =
      Complex.exp ((((-(coef g n i ω * (stoppedProcess W σ (gridT n (i + 1)) ω -
        stoppedProcess W σ (gridT n i) ω))) : ℝ) : ℂ) * Complex.I +
        ((coef g n i ω ^ 2 * (clockA σ (gridT n (i + 1)) ω - clockA σ (gridT n i) ω) / 2 : ℝ) : ℂ)) := by
    intro i hi
    have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
    have hab := gridT_mono n (Nat.le_succ i)
    rw [cellC, ← Complex.exp_add, hX (i + 1) hi', hX i (Nat.le_of_succ_le hi'),
      hA (i + 1) hi', hA i (Nat.le_of_succ_le hi'), sub_clampT (fun t => W t ω) hab r,
      clampT_sub_coe hab r]
    simp only [Nat.succ_eq_add_one, neg_mul]
  rw [Finset.prod_congr rfl hcell, ← Complex.exp_sum]
  congr 1
  simp only [predSum, elemSum, qsum]
  rw [Finset.sum_add_distrib]
  push_cast
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_div]

/-! ### Passing to the limit -/

theorem norm_exp_mix (x y : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I + (y : ℂ))‖ = Real.exp y := by
  rw [Complex.norm_exp]; simp

/-- The grid exponential at the stop `σ`, as a function of the sums. -/
def expGrid (W : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℂ :=
  Complex.exp ((((-predSum (stoppedProcess W σ) g n ω) : ℝ) : ℂ) * Complex.I +
    ((qsum g σ n ω / 2 : ℝ) : ℂ))

/-- The limiting exponential `exp(-i I + ½ Q(σ))`. -/
def expLim (g : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0∞) (I : Ω → ℝ) (ω : Ω) : ℂ :=
  Complex.exp ((((-I ω) : ℝ) : ℂ) * Complex.I + ((Qf g σ ω / 2 : ℝ) : ℂ))

theorem norm_expGrid_le {𝓔 : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ} {K : ℝ}
    (hg : IsIntegrand 𝓔 g K) (W : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    ‖expGrid W g σ n ω‖ ≤ Real.exp (K / 2) := by
  rw [expGrid, norm_exp_mix]
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (qsum_le hg σ n ω) two_pos.le)

theorem integrable_stoppedValue_of_mulMart [IsProbabilityMeasure P] {𝓔 : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℂ} {C : ℝ} (hY : MulMart 𝓔 P Y)
    (hYa : ∀ u, StronglyMeasurable[𝓔 u] (Y u)) (hYb : ∀ u ω, ‖Y u ω‖ ≤ C)
    (hYc : ∀ ω, Continuous (Y · ω)) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓔 ρ) {T : ℝ≥0}
    (hρT : ∀ ω, ρ ω ≤ T) : Integrable (stoppedValue Y ρ) P := by
  have hre := martingale_re_of_mulMart hY hYa hYb
  have him := martingale_im_of_mulMart hY hYa hYb
  have hrc_re : ∀ ω t, ContinuousWithinAt (fun u => (Y u ω).re) (Ici t) t := fun ω t =>
    (Complex.continuous_re.comp (hYc ω)).continuousWithinAt
  have hrc_im : ∀ ω t, ContinuousWithinAt (fun u => (Y u ω).im) (Ici t) t := fun ω t =>
    (Complex.continuous_im.comp (hYc ω)).continuousWithinAt
  have i1 := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime hre.supermartingale
    hrc_re hρ hρT).2.1
  have i2 := (InteractingSLE.tendsto_lintegral_stoppedValue_dyadicUpperTime him.supermartingale
    hrc_im hρ hρT).2.1
  have e : stoppedValue Y ρ = fun ω => ((stoppedValue (fun t ω => (Y t ω).re) ρ ω : ℝ) : ℂ) +
      ((stoppedValue (fun t ω => (Y t ω).im) ρ ω : ℝ) : ℂ) * Complex.I := by
    funext ω; simp [stoppedValue, Complex.re_add_im]
  rw [e]
  exact i1.ofReal.add (i2.ofReal.mul_const _)

section Grid

variable [IsProbabilityMeasure P] {𝓔 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {g : Ω → ℝ → ℝ} {K : ℝ}

theorem expGrid_eq_stoppedValue (W : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (σ : Ω → ℝ≥0∞) (n : ℕ) :
    expGrid W g σ n = stoppedValue (cellProd W (gridT n) (coef g n) ((n + 1) ^ 2))
      (fun ω => min (σ ω : WithTop ℝ≥0) ((gridT n ((n + 1) ^ 2) : ℝ≥0) : WithTop ℝ≥0)) := by
  funext ω
  rw [stoppedValue_cellProd_grid]
  rfl

variable (hW : HasFreeze 𝓔 P W) (hWa : ∀ u, StronglyMeasurable[𝓔 u] (W u))
  (hWc : ∀ ω, Continuous (W · ω)) (hg : IsIntegrand 𝓔 g K)
include hW hWa hWc hg

theorem integrable_expGrid {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime 𝓔 σ) (n : ℕ) :
    Integrable (expGrid W g σ n) P := by
  rw [expGrid_eq_stoppedValue]
  exact integrable_stoppedValue_of_mulMart
    (mulMart_cellProd hW hWa (gridT_monotone n) (hg.adapted n) (fun i ω => hg.abs_coef_le n i ω) _)
    (stronglyMeasurable_cellProd hWa (gridT_monotone n) (hg.adapted n) _)
    (fun u ω => norm_cellProd_grid_le hg W n u ω)
    (fun ω => continuous_cellProd (hWc ω) _ _ _) (hσ.min_const _) fun ω => min_le_right _ _

/-- **Optional sampling for the grid exponential.** -/
theorem setIntegral_expGrid_eq {σ σ' : Ω → ℝ≥0∞} (hσ : IsStoppingTime 𝓔 σ)
    (hσ' : IsStoppingTime 𝓔 σ') (hle : σ ≤ σ') {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) (n : ℕ) :
    ∫ ω in A, expGrid W g σ' n ω ∂P = ∫ ω in A, expGrid W g σ n ω ∂P := by
  set T := gridT n ((n + 1) ^ 2)
  set Y := cellProd W (gridT n) (coef g n) ((n + 1) ^ 2)
  have hY : MulMart 𝓔 P Y :=
    mulMart_cellProd hW hWa (gridT_monotone n) (hg.adapted n) (fun i ω => hg.abs_coef_le n i ω) _
  have hYa := stronglyMeasurable_cellProd hWa (gridT_monotone n) (hg.adapted n) ((n + 1) ^ 2)
  have hYb : ∀ u ω, ‖Y u ω‖ ≤ Real.exp (K / 2) := fun u ω => norm_cellProd_grid_le hg W n u ω
  have hYc : ∀ ω, Continuous (Y · ω) := fun ω => continuous_cellProd (hWc ω) _ _ _
  have hc := isStoppingTime_const 𝓔 T
  set A' := A ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)} with hA'
  have hA'm : MeasurableSet[(hσ.min hc).measurableSpace] A' :=
    hσ.measurableSet_inter_le hc A hA
  have hAm : MeasurableSet A := hσ.measurableSpace_le A hA
  have hA'm' : MeasurableSet A' := (hσ.min hc).measurableSpace_le A' hA'm
  have opt := setIntegral_stoppedValue_eq_of_mulMart hY hYa hYb hYc (hσ.min hc) (hσ'.min hc)
    (fun ω => min_le_min_right _ (hle ω)) (T := T) (fun ω => min_le_right _ _) hA'm
  have i1 := integrable_expGrid hW hWa hWc hg hσ n
  have i2 := integrable_expGrid hW hWa hWc hg hσ' n
  rw [expGrid_eq_stoppedValue] at i1 i2
  rw [expGrid_eq_stoppedValue, expGrid_eq_stoppedValue]
  rw [← sub_eq_zero, ← integral_sub i2.integrableOn i1.integrableOn]
  have hcongr : ∀ ω ∈ A, stoppedValue Y (fun ω => min (σ' ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)) ω -
      stoppedValue Y (fun ω => min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)) ω =
      A'.indicator (fun ω => stoppedValue Y (fun ω => min (σ' ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)) ω -
        stoppedValue Y (fun ω => min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)) ω) ω := by
    intro ω hω
    by_cases h : (σ ω : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0)
    · rw [indicator_of_mem (show ω ∈ A' from ⟨hω, h⟩)]
    · rw [indicator_of_notMem fun h' => h h'.2]
      have h1 : min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0) = T := min_eq_right (not_le.1 h).le
      have h2 : min (σ' ω : WithTop ℝ≥0) (T : WithTop ℝ≥0) = T :=
        min_eq_right ((not_le.1 h).le.trans (hle ω))
      show Y (min (σ' ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA ω -
        Y (min (σ ω : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA ω = 0
      rw [h1, h2, sub_self]
  rw [setIntegral_congr_fun hAm hcongr, setIntegral_indicator hA'm']
  have hAA : A ∩ A' = A' := inter_eq_right.2 inter_subset_left
  rw [hAA, integral_sub i2.integrableOn i1.integrableOn, opt, sub_self]

/-- **The exponential martingale at stops.** For stops `σ ≤ σ'`, limits `I`, `I'` in measure of the
block-average sums against the motion stopped at `σ`, `σ'`, and `A` known at `σ`,
`∫_A exp(-i I' + ½ Q(σ')) = ∫_A exp(-i I + ½ Q(σ))`. -/
theorem setIntegral_expLim_eq {σ σ' : Ω → ℝ≥0∞} (hσ : IsStoppingTime 𝓔 σ)
    (hσ' : IsStoppingTime 𝓔 σ') (hle : σ ≤ σ') {I I' : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum (stoppedProcess W σ) g) atTop I)
    (hI' : TendstoInMeasure P (predSum (stoppedProcess W σ') g) atTop I') {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, expLim g σ' I' ω ∂P = ∫ ω in A, expLim g σ I ω ∂P := by
  obtain ⟨ns, hns, hae⟩ := hI.exists_seq_tendsto_ae
  obtain ⟨ms, hms, hae'⟩ := (hI'.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  set ks : ℕ → ℕ := fun k => ns (ms k)
  have hks : Tendsto ks atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
  have hcont : Continuous fun p : ℝ × ℝ =>
      Complex.exp ((((-p.1) : ℝ) : ℂ) * Complex.I + ((p.2 / 2 : ℝ) : ℂ)) := by fun_prop
  have hlim : ∀ (ρ : Ω → ℝ≥0∞) (J : Ω → ℝ),
      (∀ᵐ ω ∂P, Tendsto (fun k => predSum (stoppedProcess W ρ) g (ks k) ω) atTop (𝓝 (J ω))) →
      ∀ᵐ ω ∂P, Tendsto (fun k => expGrid W g ρ (ks k) ω) atTop (𝓝 (expLim g ρ J ω)) := by
    intro ρ J h
    filter_upwards [h] with ω hω
    have hq := (tendsto_qsum hg ρ ω).comp hks
    have ht := (hcont.tendsto (J ω, Qf g ρ ω)).comp (hω.prodMk_nhds hq)
    simp only [Function.comp_def] at ht
    unfold expGrid expLim
    exact ht
  have h1 : ∀ᵐ ω ∂P, Tendsto (fun k => predSum (stoppedProcess W σ) g (ks k) ω) atTop
      (𝓝 (I ω)) := by
    filter_upwards [hae] with ω hω using hω.comp hms.tendsto_atTop
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun k => predSum (stoppedProcess W σ') g (ks k) ω) atTop
      (𝓝 (I' ω)) := hae'
  have hdom : ∀ (ρ : Ω → ℝ≥0∞) (J : Ω → ℝ), IsStoppingTime 𝓔 ρ →
      (∀ᵐ ω ∂P, Tendsto (fun k => predSum (stoppedProcess W ρ) g (ks k) ω) atTop (𝓝 (J ω))) →
      Tendsto (fun k => ∫ ω in A, expGrid W g ρ (ks k) ω ∂P) atTop
        (𝓝 (∫ ω in A, expLim g ρ J ω ∂P)) := by
    intro ρ J hρ h
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (K / 2))
      (fun k => (integrable_expGrid hW hWa hWc hg hρ (ks k)).aestronglyMeasurable.restrict)
      (integrable_const _) (fun k => Eventually.of_forall fun ω => norm_expGrid_le hg W ρ _ ω)
      (ae_restrict_of_ae (hlim ρ J h))
  have e : ∀ k, ∫ ω in A, expGrid W g σ' (ks k) ω ∂P = ∫ ω in A, expGrid W g σ (ks k) ω ∂P :=
    fun k => setIntegral_expGrid_eq hW hWa hWc hg hσ hσ' hle hA (ks k)
  have t1 := hdom σ' I' hσ' h2
  simp_rw [e] at t1
  exact tendsto_nhds_unique t1 (hdom σ I hσ h1)

end Grid

end IGBlueprint.Lib.N2_2Ito
