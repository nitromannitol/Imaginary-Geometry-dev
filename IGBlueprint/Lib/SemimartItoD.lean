import IGBlueprint.Lib.SemimartItoC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # The multidimensional Itô formula: the limit

* `ItoData.integral_decomp`: `E[ξ (F(X_t) − F(X_s))] = E[ξ mainSum] + E[ξ errSum]` on every grid;
* `ItoData.tendsto_integral_mainSum`, `ItoData.tendsto_integral_errSum`: the two limits;
* **`ItoData.integral_mul_ito_eq_zero`**: the Itô formula in martingale-problem form. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

variable {s t : ℝ≥0}

theorem measurable_genInt {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hst : s ≤ t) :
    Measurable (genInt F X b a s t) :=
  measurable_of_tendsto_metrizable (fun n => h.measurable_mainSum hF s t n)
    (tendsto_pi_nhds.2 fun ω => h.tendsto_mainSum hF hst ω)

theorem abs_genInt_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hst : s ≤ t) (ω : Ω) :
    |genInt F X b a s t ω| ≤
      C * K * ((t : ℝ) - s) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) :=
  le_of_tendsto' (h.tendsto_mainSum hF hst ω).abs fun n => h.abs_mainSum_le hC hD1 hD2 hst n ω

/-- **The decomposition on one grid.** -/
theorem integral_decomp {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hF0 : ∀ x, |F x| ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (hst : s ≤ t) {n : ℕ} (hn : n ≠ 0)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * (F (X t ω) - F (X s ω)) ∂P =
      ∫ ω, ξ ω * mainSum F X b a s t n ω ∂P + ∫ ω, ξ ω * errSum F X M b a s t n ω ∂P := by
  have hξm : Measurable ξ := (hξ.mono (𝓕.le s)).measurable
  have hpath : ∀ ω, F (X t ω) - F (X s ω) = mainSum F X b a s t n ω +
      ∑ k ∈ Finset.range n, martStep F X M a s t n k ω + errSum F X M b a s t n ω := by
    intro ω
    have htel : ∑ k ∈ Finset.range n, (F (X (grid s t n (k + 1)) ω) - F (X (grid s t n k) ω)) =
        F (X t ω) - F (X s ω) :=
      (Finset.sum_range_sub (fun k => F (X (grid s t n k) ω)) n).trans
        (by simp only [grid_self hst hn, grid_zero])
    rw [← htel, mainSum, errSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [errTerm, martStep]
    ring
  have hmain : Integrable (fun ω => ξ ω * mainSum F X b a s t n ω) P :=
    integrable_of_abs_le (hξm.mul (h.measurable_mainSum hF s t n))
      (fun ω => abs_mul_le_of_le_one (hξb ω) (h.abs_mainSum_le hC hD1 hD2 hst n ω))
  have hmart : ∀ k, Integrable (fun ω => ξ ω * martStep F X M a s t n k ω) P := fun k =>
    integrable_of_abs_le (hξm.mul (h.measurable_martTerm hF _ _))
      (fun ω => abs_mul_le_of_le_one (hξb ω) (h.abs_martStep_le hC hD1 hD2 hst n k ω))
  have hsum : Integrable (fun ω => ∑ k ∈ Finset.range n, ξ ω * martStep F X M a s t n k ω) P :=
    integrable_finsetSum _ fun k _ => hmart k
  have hFF : Integrable (fun ω => ξ ω * (F (X t ω) - F (X s ω))) P :=
    integrable_of_abs_le (hξm.mul ((hF.continuous.measurable.comp (h.measurable_X t)).sub
      (hF.continuous.measurable.comp (h.measurable_X s))))
      (fun ω => abs_mul_le_of_le_one (hξb ω) ((abs_sub _ _).trans (add_le_add (hF0 _) (hF0 _))))
  have herr : Integrable (fun ω => ξ ω * errSum F X M b a s t n ω) P := by
    refine ((hFF.sub hmain).sub hsum).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hpath ω, mul_add, Finset.mul_sum]
    ring
  calc ∫ ω, ξ ω * (F (X t ω) - F (X s ω)) ∂P
      = ∫ ω, (ξ ω * mainSum F X b a s t n ω +
          ∑ k ∈ Finset.range n, ξ ω * martStep F X M a s t n k ω +
          ξ ω * errSum F X M b a s t n ω) ∂P :=
        integral_congr_ae (.of_forall fun ω => by
          simp only [hpath ω, mul_add, Finset.mul_sum])
    _ = _ := by
      have hms : Integrable (fun ω => ξ ω * mainSum F X b a s t n ω +
          ∑ k ∈ Finset.range n, ξ ω * martStep F X M a s t n k ω) P := hmain.add hsum
      rw [integral_add hms herr, integral_add hmain hsum,
        integral_finsetSum _ fun k _ => hmart k]
      rw [Finset.sum_eq_zero fun k _ => ?_, add_zero]
      exact h.integral_mul_martTerm_eq_zero hF hD1 hD2 (grid_le_succ n k)
        (hξ.mono (𝓕.mono (le_grid n k))) hξb

/-- **The main sums converge in expectation.** -/
theorem tendsto_integral_mainSum {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (hst : s ≤ t)
    {ξ : Ω → ℝ} (hξm : Measurable ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    Tendsto (fun n => ∫ ω, ξ ω * mainSum F X b a s t n ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * genInt F X b a s t ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun _ => C * K * ((t : ℝ) - s) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2))
    (fun n => (hξm.mul (h.measurable_mainSum hF s t n)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_mul_le_of_le_one (hξb ω) (h.abs_mainSum_le hC hD1 hD2 hst n ω)
  · exact (h.tendsto_mainSum hF hst ω).const_mul (ξ ω)

theorem measurable_cubeSum (i : ι) (n : ℕ) : Measurable (cubeSum M s t i n) := by
  unfold cubeSum
  exact Finset.measurable_sum _ fun k _ =>
    (((h.measurable_M i _).sub (h.measurable_M i _)).abs).pow_const 3

theorem measurable_varSum (n : ℕ) : Measurable (varSum M s t n) := by
  unfold varSum
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    ((h.measurable_Mv _).sub (h.measurable_Mv _)).norm)

theorem varSum_nonneg (hst : s ≤ t) (n : ℕ) (ω : Ω) : 0 ≤ varSum M s t n ω :=
  mul_nonneg (div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun k _ => norm_nonneg _)

theorem varSum_le (hst : s ≤ t) (n : ℕ) (ω : Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hk : ∀ k < n, ‖Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω‖ ≤ ε) :
    varSum M s t n ω ≤ ((t : ℝ) - s) * ε := by
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  unfold varSum
  have hs : ∑ k ∈ Finset.range n, ‖Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω‖ ≤
      n * ε := by
    refine (Finset.sum_le_sum fun k hk' => hk k (Finset.mem_range.1 hk')).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (((t : ℝ) - s) / n) * ∑ k ∈ Finset.range n,
        ‖Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω‖
      ≤ (((t : ℝ) - s) / n) * (n * ε) :=
        mul_le_mul_of_nonneg_left hs (div_nonneg hT (Nat.cast_nonneg n))
    _ = ((n : ℝ) * (((t : ℝ) - s) / n)) * ε := by ring
    _ ≤ ((t : ℝ) - s) * ε := mul_le_mul_of_nonneg_right (nat_mul_mesh_le hT n) hε

theorem tendsto_varSum (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n => varSum M s t n ω) atTop (𝓝 0) := by
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hcont : Continuous fun r : ℝ≥0 => Mv M r ω := continuous_pi fun i => h.cont i ω
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / ((t : ℝ) - s + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_dist_grid_le hcont hst hε')
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.varSum_nonneg hst n ω)]
  have hle := h.varSum_le hst n ω hε'.le fun k hk => by
    rw [← dist_eq_norm]; exact hN n hn k hk
  refine hle.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem abs_varSum_le (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    |varSum M s t n ω| ≤ ((t : ℝ) - s) * (2 * K) := by
  rw [abs_of_nonneg (h.varSum_nonneg hst n ω)]
  exact h.varSum_le hst n ω (by linarith [h.K_nonneg]) fun k _ => h.norm_Mv_sub_le _ _ ω

theorem abs_cubeSum_le (i : ι) (n : ℕ) (ω : Ω) :
    |cubeSum M s t i n ω| ≤ n * (2 * K) ^ 3 := by
  unfold cubeSum
  rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)]
  refine (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (abs_nonneg _) (h.abs_M_sub_le i _ _ ω) 3).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The error sums vanish in expectation.** -/
theorem tendsto_integral_errSum {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) {ξ : Ω → ℝ} (hξb : ∀ ω, |ξ ω| ≤ 1) :
    Tendsto (fun n => ∫ ω, ξ ω * errSum F X M b a s t n ω ∂P) atTop (𝓝 0) := by
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  -- the cubic sums
  have hQ : ∀ i, Martingale (fun r ω => M i r ω ^ 2 - ∫ u in (0 : ℝ)..r, a i i u ω) 𝓕 P := by
    intro i
    have e : (fun r ω => M i r ω ^ 2 - ∫ u in (0 : ℝ)..r, a i i u ω) =
        fun r ω => M i r ω * M i r ω - Ab a i i r ω := by
      funext r ω; simp only [Ab]; ring
    rw [e]; exact h.bracket i i
  have hcube : ∀ i, Tendsto (fun n => ∫ ω, cubeSum M s t i n ω ∂P) atTop (𝓝 0) := by
    intro i
    refine (tendsto_sum_integral_abs_cube_density (h.mart i) (h.bdd i) (h.cont i) (hQ i)
      (h.a_nonneg i) (fun u ω => (le_abs_self _).trans (h.a_bdd i i u ω)) (h.a_meas i i)
      hst).congr fun n => ?_
    have hint : ∀ k, Integrable
        (fun ω => |M i (grid s t n (k + 1)) ω - M i (grid s t n k) ω| ^ 3) P := fun k =>
      integrable_of_abs_le (((h.measurable_M i _).sub (h.measurable_M i _)).abs.pow_const 3)
        (fun ω => by
          rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_M_sub_le i _ _ ω) 3)
    unfold cubeSum
    exact (integral_finsetSum _ fun k _ => hint k).symm
  -- the variation part
  have hvar : Tendsto (fun n => ∫ ω, varSum M s t n ω ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => ((t : ℝ) - s) * (2 * K))
      (fun n => (h.measurable_varSum (s := s) (t := t) n).aestronglyMeasurable)
      (integrable_const _)
      (fun n => .of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.abs_varSum_le hst n ω)
      (.of_forall fun ω => h.tendsto_varSum hst ω)
    simpa using this
  -- the deterministic part
  have hdet : Tendsto (fun n : ℕ => (n : ℝ) * (C * (4 * (K * (((t : ℝ) - s) / n)) ^ 3 +
      1 / 2 * (K * (((t : ℝ) - s) / n)) ^ 2))) atTop (𝓝 0) := by
    have hm := tendsto_mesh (s := s) (t := t)
    have hl : Tendsto (fun x : ℝ => C * (4 * K ^ 3 * ((t : ℝ) - s) * x ^ 2 +
        1 / 2 * K ^ 2 * ((t : ℝ) - s) * x)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun x : ℝ => C * (4 * K ^ 3 * ((t : ℝ) - s) * x ^ 2 +
          1 / 2 * K ^ 2 * ((t : ℝ) - s) * x) := by continuity
      simpa using hc.tendsto 0
    refine (hl.comp hm).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [Function.comp]
    field_simp
  -- the bound
  have hR : ∀ n, Integrable (fun ω => 4 * C * (Fintype.card ι : ℝ) ^ 2 *
      ∑ i, cubeSum M s t i n ω + C * K * varSum M s t n ω +
      n * (C * (4 * (K * (((t : ℝ) - s) / n)) ^ 3 + 1 / 2 * (K * (((t : ℝ) - s) / n)) ^ 2))) P :=
    fun n => (((integrable_finsetSum _ fun i _ => integrable_of_abs_le
      (h.measurable_cubeSum i n) (h.abs_cubeSum_le i n)).const_mul _).add
      ((integrable_of_abs_le (h.measurable_varSum n) (h.abs_varSum_le hst n)).const_mul _)).add
      (integrable_const _)
  have hbound : ∀ n, ‖∫ ω, ξ ω * errSum F X M b a s t n ω ∂P‖ ≤
      4 * C * (Fintype.card ι : ℝ) ^ 2 * ∑ i, ∫ ω, cubeSum M s t i n ω ∂P +
        C * K * ∫ ω, varSum M s t n ω ∂P +
        n * (C * (4 * (K * (((t : ℝ) - s) / n)) ^ 3 +
          1 / 2 * (K * (((t : ℝ) - s) / n)) ^ 2)) := by
    intro n
    refine (norm_integral_le_of_norm_le (hR n) (.of_forall fun ω => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact abs_mul_le_of_le_one (hξb ω) (h.abs_errSum_le hF hC hD2 hLip hst n ω)
    · have hc : ∀ i, Integrable (cubeSum M s t i n) P := fun i =>
        integrable_of_abs_le (h.measurable_cubeSum i n) (h.abs_cubeSum_le i n)
      have hv : Integrable (varSum M s t n) P :=
        integrable_of_abs_le (h.measurable_varSum n) (h.abs_varSum_le hst n)
      have hA : Integrable (fun ω => 4 * C * (Fintype.card ι : ℝ) ^ 2 *
          ∑ i, cubeSum M s t i n ω) P := (integrable_finsetSum _ fun i _ => hc i).const_mul _
      have hB : Integrable (fun ω => C * K * varSum M s t n ω) P := hv.const_mul _
      have hAB : Integrable (fun ω => 4 * C * (Fintype.card ι : ℝ) ^ 2 *
          ∑ i, cubeSum M s t i n ω + C * K * varSum M s t n ω) P := hA.add hB
      rw [integral_add hAB (integrable_const _), integral_add hA hB, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hc i,
        integral_const]
      simp
  refine squeeze_zero_norm hbound ?_
  have hlim := (((tendsto_finset_sum Finset.univ fun i _ => hcube i).const_mul
    (4 * C * (Fintype.card ι : ℝ) ^ 2)).add (hvar.const_mul (C * K))).add hdet
  simpa using hlim

/-- **Itô's formula in martingale-problem form, in an arbitrary filtration.** For `F ∈ C³`
with bounded derivatives up to order two and Lipschitz second derivative, and every bounded
`𝓕_s`-measurable `ξ`, `E[ξ (F(X_t) − F(X_s) − ∫ₛᵗ itoGen F X b a)] = 0`. -/
theorem integral_mul_ito_eq_zero {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ}
    (hC : 0 ≤ C) (hF0 : ∀ x, |F x| ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * (F (X t ω) - F (X s ω) - ∫ u in (s : ℝ)..t,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) ∂P = 0 := by
  have hξm : Measurable ξ := (hξ.mono (𝓕.le s)).measurable
  have hFF : Integrable (fun ω => ξ ω * (F (X t ω) - F (X s ω))) P :=
    integrable_of_abs_le (hξm.mul ((hF.continuous.measurable.comp (h.measurable_X t)).sub
      (hF.continuous.measurable.comp (h.measurable_X s))))
      (fun ω => abs_mul_le_of_le_one (hξb ω) ((abs_sub _ _).trans (add_le_add (hF0 _) (hF0 _))))
  have hG : Integrable (fun ω => ξ ω * genInt F X b a s t ω) P :=
    integrable_of_abs_le (hξm.mul (h.measurable_genInt hF hst))
      (fun ω => abs_mul_le_of_le_one (hξb ω) (h.abs_genInt_le hF hC hD1 hD2 hst ω))
  have hlim := (h.tendsto_integral_mainSum hF hC hD1 hD2 hst hξm hξb).add
    (h.tendsto_integral_errSum hF hC hD2 hLip hst hξb)
  rw [add_zero] at hlim
  have hconst : Tendsto (fun _ : ℕ => ∫ ω, ξ ω * (F (X t ω) - F (X s ω)) ∂P) atTop
      (𝓝 (∫ ω, ξ ω * genInt F X b a s t ω ∂P)) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact (h.integral_decomp hF hC hF0 hD1 hD2 hst hn hξ hξb).symm
  have heq := tendsto_nhds_unique tendsto_const_nhds hconst
  calc ∫ ω, ξ ω * (F (X t ω) - F (X s ω) - ∫ u in (s : ℝ)..t,
        itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) ∂P
      = ∫ ω, (ξ ω * (F (X t ω) - F (X s ω)) - ξ ω * genInt F X b a s t ω) ∂P :=
        integral_congr_ae (.of_forall fun ω => by simp only [genInt]; ring)
    _ = 0 := by rw [integral_sub hFF hG, heq, sub_self]

end ItoData

end IGBlueprint.Lib.Semimart
