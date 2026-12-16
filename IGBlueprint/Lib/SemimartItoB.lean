import IGBlueprint.Lib.SemimartIto

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Bounds on one step, and the Riemann limit of the main sums

* `abs_mainTerm_le`, `abs_martTerm_le`: crude bounds of the step terms;
* `ItoData.abs_errTerm_le`: the Taylor error of one step, split into the cubic martingale part,
  the cross part `C K Δ ‖ΔM‖` and the deterministic part;
* `ItoData.tendsto_mainSum`: pathwise, the sums of the main terms on the uniform grids converge
  to `∫ₛᵗ itoGen`. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_abs_le_card {f : ι → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    ∑ i, |f i| ≤ (Fintype.card ι : ℝ) * B := by
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hf i).trans_eq ?_
  simp

theorem abs_sum_le_card {f : ι → ℝ} {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ (Fintype.card ι : ℝ) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le_card hf)

theorem abs_sum_sum_le_card {f : ι → ι → ℝ} {B : ℝ} (hf : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, f i j| ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  refine (abs_sum_le_card fun i => abs_sum_le_card (hf i)).trans_eq ?_
  ring

theorem intervalIntegrable_sum {f : ι → ℝ → ℝ} {p q : ℝ}
    (hf : ∀ i, IntervalIntegrable (f i) volume p q) :
    IntervalIntegrable (fun u => ∑ i, f i u) volume p q := by
  have := IntervalIntegrable.sum Finset.univ fun i _ => hf i
  rwa [Finset.sum_fn] at this

theorem abs_mainTerm_le {F : (ι → ℝ) → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (x d : ι → ℝ) (A : ι → ι → ℝ) (hd : ∀ i, |d i| ≤ δ) (hA : ∀ i j, |A i j| ≤ δ) :
    |mainTerm F x d A| ≤ C * δ * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by
  have h1 : |∑ i, d i * D1 F x i| ≤ (Fintype.card ι : ℝ) * (δ * C) :=
    abs_sum_le_card fun i => by
      rw [abs_mul]; exact mul_le_mul (hd i) (abs_D1_le hD1 x i) (abs_nonneg _) hδ
  have h2 : |∑ i, ∑ j, A i j * D2 F x i j| ≤ (Fintype.card ι : ℝ) ^ 2 * (δ * C) :=
    abs_sum_sum_le_card fun i j => by
      rw [abs_mul]; exact mul_le_mul (hA i j) (abs_D2_le hD2 x i j) (abs_nonneg _) hδ
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 * (δ * C) := by positivity
  unfold mainTerm
  calc _ ≤ |∑ i, d i * D1 F x i| + |(1 / 2) * ∑ i, ∑ j, A i j * D2 F x i j| := abs_add_le _ _
    _ ≤ (Fintype.card ι : ℝ) * (δ * C) + (Fintype.card ι : ℝ) ^ 2 * (δ * C) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
    _ = _ := by ring

theorem abs_martTerm_le {F : (ι → ℝ) → ℝ} {C μ δ : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (x m : ι → ℝ) (A : ι → ι → ℝ) (hm : ∀ i, |m i| ≤ μ) (hA : ∀ i j, |A i j| ≤ δ) :
    |martTerm F x m A| ≤
      C * ((Fintype.card ι : ℝ) * μ + (Fintype.card ι : ℝ) ^ 2 * (μ * μ + δ)) := by
  have h1 : |∑ i, m i * D1 F x i| ≤ (Fintype.card ι : ℝ) * (μ * C) :=
    abs_sum_le_card fun i => by
      rw [abs_mul]; exact mul_le_mul (hm i) (abs_D1_le hD1 x i) (abs_nonneg _) hμ
  have h2 : |∑ i, ∑ j, D2 F x i j * (m i * m j - A i j)| ≤
      (Fintype.card ι : ℝ) ^ 2 * (C * (μ * μ + δ)) :=
    abs_sum_sum_le_card fun i j => by
      rw [abs_mul]
      refine mul_le_mul (abs_D2_le hD2 x i j) ?_ (abs_nonneg _) hC
      refine (abs_sub _ _).trans (add_le_add ?_ (hA i j))
      rw [abs_mul]; exact mul_le_mul (hm i) (hm j) (abs_nonneg _) hμ
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 * (C * (μ * μ + δ)) := by positivity
  unfold martTerm
  calc _ ≤ |∑ i, m i * D1 F x i| +
        |(1 / 2) * ∑ i, ∑ j, D2 F x i j * (m i * m j - A i j)| := abs_add_le _ _
    _ ≤ (Fintype.card ι : ℝ) * (μ * C) + (Fintype.card ι : ℝ) ^ 2 * (C * (μ * μ + δ)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
    _ = _ := by ring

/-- The Taylor error of one step from `p` to `q`. -/
def errTerm (F : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (b : ι → ℝ → Ω → ℝ) (a : ι → ι → ℝ → Ω → ℝ) (p q : ℝ≥0) (ω : Ω) : ℝ :=
  F (X q ω) - F (X p ω) -
    mainTerm F (X p ω) (Dv b q ω - Dv b p ω) (fun i j => Ab a i j q ω - Ab a i j p ω) -
    martTerm F (X p ω) (Mv M q ω - Mv M p ω) (fun i j => Ab a i j q ω - Ab a i j p ω)

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

/-- **The error of one step.** -/
theorem abs_errTerm_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    {p q : ℝ≥0} (hpq : p ≤ q) (ω : Ω) :
    |errTerm F X M b a p q ω| ≤
      4 * C * (Fintype.card ι : ℝ) ^ 2 * ∑ i, |M i q ω - M i p ω| ^ 3 +
      C * (K * ((q : ℝ) - p)) * ‖Mv M q ω - Mv M p ω‖ +
      C * (4 * (K * ((q : ℝ) - p)) ^ 3 + (1 / 2) * (K * ((q : ℝ) - p)) ^ 2) := by
  have hX : X q ω = X p ω + ((Mv M q ω - Mv M p ω) + (Dv b q ω - Dv b p ω)) := h.X_succ p q ω
  unfold errTerm
  rw [hX]
  set m := Mv M q ω - Mv M p ω with hm
  set d := Dv b q ω - Dv b p ω with hd
  set δ := K * ((q : ℝ) - p) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg h.K_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hpq))
  have hdδ : ‖d‖ ≤ δ := h.norm_Dv_sub_le hpq ω
  have hstep := abs_step_err_le hF hC hD2 hLip (X p ω) m d
    (fun i j => Ab a i j q ω - Ab a i j p ω)
  have hcube : ‖m‖ ^ 3 ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ i, |M i q ω - M i p ω| ^ 3 :=
    norm_cube_le m
  have hmd : ‖m + d‖ ^ 3 ≤ 4 * (‖m‖ ^ 3 + δ ^ 3) := by
    have h1 : ‖m + d‖ ^ 3 ≤ (‖m‖ + ‖d‖) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le m d) 3
    have h2 := add_cube_le (norm_nonneg m) (norm_nonneg d)
    have h3 : ‖d‖ ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hdδ 3
    linarith
  have e1 : C * ‖m + d‖ ^ 3 ≤ C * (4 * (‖m‖ ^ 3 + δ ^ 3)) := mul_le_mul_of_nonneg_left hmd hC
  have e2 : C * ‖m‖ ^ 3 ≤ C * ((Fintype.card ι : ℝ) ^ 2 * ∑ i, |M i q ω - M i p ω| ^ 3) :=
    mul_le_mul_of_nonneg_left hcube hC
  have e3 : C * (‖m‖ * ‖d‖) ≤ C * (‖m‖ * δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdδ (norm_nonneg _)) hC
  have e4 : C * ‖d‖ ^ 2 ≤ C * δ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdδ 2) hC
  refine hstep.trans ?_
  linarith

/-- **Pathwise Riemann limit of the main sums.** -/
theorem tendsto_mainSum {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {s t : ℝ≥0} (hst : s ≤ t)
    (ω : Ω) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, mainTerm F (X (grid s t n k) ω)
      (Dv b (grid s t n (k + 1)) ω - Dv b (grid s t n k) ω)
      (fun i j => Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω)) atTop
      (𝓝 (∫ u in (s : ℝ)..t,
        itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω))) := by
  have hc1 : ∀ i, Continuous fun u : ℝ => D1 F (X u.toNNReal ω) i :=
    fun i => (continuous_D1 hF i).comp (h.continuous_X_real ω)
  have hc2 : ∀ i j, Continuous fun u : ℝ => D2 F (X u.toNNReal ω) i j :=
    fun i j => (continuous_D2 hF i j).comp (h.continuous_X_real ω)
  have R1 := fun i => tendsto_riemann_density hst (hc1 i).continuousOn (h.b_meas i ω)
    (fun u => h.b_bdd i u ω)
  have R2 := fun i j => tendsto_riemann_density hst (hc2 i j).continuousOn (h.a_meas i j ω)
    (fun u => h.a_bdd i j u ω)
  have hlim := (tendsto_finset_sum Finset.univ fun i _ => R1 i).add
    ((tendsto_finset_sum Finset.univ fun i _ =>
      tendsto_finset_sum Finset.univ fun j _ => R2 i j).const_mul (1 / 2))
  have hI1 : ∀ i, IntervalIntegrable (fun u => D1 F (X u.toNNReal ω) i * b i u ω) volume
      (s : ℝ) t := fun i =>
    (intervalIntegrable_of_bdd (h.b_meas i ω) (fun u => h.b_bdd i u ω) _ _).continuousOn_mul
      (hc1 i).continuousOn
  have hI2 : ∀ i j, IntervalIntegrable (fun u => D2 F (X u.toNNReal ω) i j * a i j u ω) volume
      (s : ℝ) t := fun i j =>
    (intervalIntegrable_of_bdd (h.a_meas i j ω) (fun u => h.a_bdd i j u ω) _ _).continuousOn_mul
      (hc2 i j).continuousOn
  have hA : IntervalIntegrable (fun u => ∑ i, D1 F (X u.toNNReal ω) i * b i u ω) volume
      (s : ℝ) t := intervalIntegrable_sum hI1
  have hB : IntervalIntegrable
      (fun u => 1 / 2 * ∑ i, ∑ j, D2 F (X u.toNNReal ω) i j * a i j u ω) volume (s : ℝ) t :=
    (intervalIntegrable_sum fun i => intervalIntegrable_sum fun j => hI2 i j).const_mul _
  have hg : ∀ u : ℝ, itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω) =
      ∑ i, D1 F (X u.toNNReal ω) i * b i u ω +
        1 / 2 * ∑ i, ∑ j, D2 F (X u.toNNReal ω) i j * a i j u ω := by
    intro u
    rw [itoGen_eq]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hL : (∫ u in (s : ℝ)..t,
      itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)) =
      ∑ i, (∫ u in (s : ℝ)..t, D1 F (X u.toNNReal ω) i * b i u ω) +
        1 / 2 * ∑ i, ∑ j, ∫ u in (s : ℝ)..t, D2 F (X u.toNNReal ω) i j * a i j u ω := by
    simp_rw [hg]
    rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_finsetSum fun i _ => hI1 i,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_sum fun j => hI2 i j]
    congr 2
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ => hI2 i j
  rw [hL]
  refine hlim.congr fun n => ?_
  simp only [Real.toNNReal_coe, mainTerm, Pi.sub_apply, h.Dv_sub, h.Ab_sub]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  · congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

end ItoData

end IGBlueprint.Lib.Semimart
