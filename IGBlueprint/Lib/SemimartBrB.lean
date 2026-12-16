import IGBlueprint.Lib.SemimartBrA

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # Brackets of Itô processes: sums on the grid

* `brMainSum`, `brMartStep`, `brErrSum`: the bracket, martingale and error parts of
  `∑ ΔU ΔV` on the uniform grid;
* `ItoData.tendsto_brMainSum`: pathwise Riemann limit `→ ∫ₛᵗ brGen F G X a`;
* `ItoData.abs_brErrSum_le`: the pathwise bound by cubic, variation and deterministic sums. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bracket sums. -/
def brMainSum (F G : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (a : ι → ι → ℝ → Ω → ℝ)
    (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i, ∑ j,
    (Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω) *
      (D1 F (X (grid s t n k) ω) i * D1 G (X (grid s t n k) ω) j)

/-- The martingale part of one cell. -/
def brMartStep (F G : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (n k : ℕ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, (D1 F (X (grid s t n k) ω) i * D1 G (X (grid s t n k) ω) j) *
    ((Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω) i *
      (Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω) j -
      (Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω))

/-- The error part of one cell. -/
def brErrStep (F G : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (b : ι → ℝ → Ω → ℝ) (a : ι → ι → ℝ → Ω → ℝ) (p q : ℝ≥0) (ω : Ω) : ℝ :=
  (itoProc F X b a q ω - itoProc F X b a p ω) * (itoProc G X b a q ω - itoProc G X b a p ω) -
    fderiv ℝ F (X p ω) (Mv M q ω - Mv M p ω) * fderiv ℝ G (X p ω) (Mv M q ω - Mv M p ω)

/-- The error sums. -/
def brErrSum (F G : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (b : ι → ℝ → Ω → ℝ) (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, brErrStep F G X M b a (grid s t n k) (grid s t n (k + 1)) ω

/-- The integral of the bracket density along the path. -/
def brInt (F G : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (a : ι → ι → ℝ → Ω → ℝ)
    (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (s : ℝ)..t, brGen F G (X u.toNNReal ω) (fun i j => a i j u ω)

theorem mesh_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : T / n ≤ T := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn, hT]
  · exact div_le_self hT (by exact_mod_cast hn)

theorem brMartStep_add (F G : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (n k : ℕ) (ω : Ω) :
    fderiv ℝ F (X (grid s t n k) ω) (Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω) *
      fderiv ℝ G (X (grid s t n k) ω) (Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω) =
      (∑ i, ∑ j, (Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω) *
        (D1 F (X (grid s t n k) ω) i * D1 G (X (grid s t n k) ω) j)) +
      brMartStep F G X M a s t n k ω := by
  rw [fderiv_mul_fderiv, brMartStep, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem abs_brGen_le {F G : (ι → ℝ) → ℝ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (x : ι → ℝ)
    (α : ι → ι → ℝ) (hα : ∀ i j, |α i j| ≤ K) :
    |brGen F G x α| ≤ (Fintype.card ι : ℝ) ^ 2 * (K * (C * C)) :=
  abs_sum_sum_le_card fun i j => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hα i j) (mul_le_mul (abs_D1_le hD1 x i) (abs_D1_le hD1' x j)
      (abs_nonneg _) hC) (by positivity) hK

theorem measurable_fderiv_apply {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {x m : Ω → ι → ℝ}
    (hx : Measurable x) (hm : Measurable m) :
    Measurable fun ω => fderiv ℝ F (x ω) (m ω) := by
  have e : (fun ω => fderiv ℝ F (x ω) (m ω)) = fun ω => ∑ i, m ω i * D1 F (x ω) i :=
    funext fun ω => clm_apply_eq_sum _ _
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hm).mul ((continuous_D1 hF i).measurable.comp hx)

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

variable {s t : ℝ≥0}

theorem tendsto_brMainSum {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n => brMainSum F G X a s t n ω) atTop (𝓝 (brInt F G X a s t ω)) := by
  have hc : ∀ i j, Continuous fun u : ℝ =>
      D1 F (X u.toNNReal ω) i * D1 G (X u.toNNReal ω) j := fun i j =>
    ((continuous_D1 hF i).comp (h.continuous_X_real ω)).mul
      ((continuous_D1 hG j).comp (h.continuous_X_real ω))
  have R := fun i j => tendsto_riemann_density hst (hc i j).continuousOn (h.a_meas i j ω)
    (fun u => h.a_bdd i j u ω)
  have hlim := tendsto_finset_sum Finset.univ fun i _ =>
    tendsto_finset_sum Finset.univ fun j _ => R i j
  have hI : ∀ i j, IntervalIntegrable (fun u => a i j u ω *
      (D1 F (X u.toNNReal ω) i * D1 G (X u.toNNReal ω) j)) volume (s : ℝ) t := fun i j =>
    (intervalIntegrable_of_bdd (h.a_meas i j ω) (fun u => h.a_bdd i j u ω) _ _).mul_continuousOn
      (hc i j).continuousOn
  have hL : brInt F G X a s t ω = ∑ i, ∑ j, ∫ u in (s : ℝ)..t,
      D1 F (X u.toNNReal ω) i * D1 G (X u.toNNReal ω) j * a i j u ω := by
    unfold brInt brGen
    rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_sum fun j => hI i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hI i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hL]
  refine hlim.congr fun n => ?_
  unfold brMainSum
  simp only [Real.toNNReal_coe, h.Ab_sub]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem abs_brMainSum_le {F G : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hst : s ≤ t) (n : ℕ)
    (ω : Ω) :
    |brMainSum F G X a s t n ω| ≤ (Fintype.card ι : ℝ) ^ 2 * (K * ((t : ℝ) - s) * (C * C)) := by
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hδ : 0 ≤ K * (((t : ℝ) - s) / n) :=
    mul_nonneg h.K_nonneg (div_nonneg hT (Nat.cast_nonneg n))
  unfold brMainSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => abs_brGen_le hC hδ hD1 hD1' (X (grid s t n k) ω)
    (fun i j => Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω)
    (fun i j => h.abs_Ab_grid_le hst n k i j ω)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have := nat_mul_mesh_le hT n
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 * (K * (C * C)) :=
    mul_nonneg (by positivity) (mul_nonneg h.K_nonneg (by positivity))
  calc (n : ℝ) * ((Fintype.card ι : ℝ) ^ 2 * (K * (((t : ℝ) - s) / n) * (C * C)))
      = ((Fintype.card ι : ℝ) ^ 2 * (K * (C * C))) * ((n : ℝ) * (((t : ℝ) - s) / n)) := by ring
    _ ≤ ((Fintype.card ι : ℝ) ^ 2 * (K * (C * C))) * ((t : ℝ) - s) :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

theorem measurable_brMainSum {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    (n : ℕ) : Measurable (brMainSum F G X a s t n) := by
  unfold brMainSum
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ =>
      ((h.measurable_Ab i j _).sub (h.measurable_Ab i j _)).mul
        (((continuous_D1 hF i).measurable.comp (h.measurable_X _)).mul
          ((continuous_D1 hG j).measurable.comp (h.measurable_X _)))

theorem measurable_brInt {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    (hst : s ≤ t) : Measurable (brInt F G X a s t) :=
  measurable_of_tendsto_metrizable (fun n => h.measurable_brMainSum hF hG n)
    (tendsto_pi_nhds.2 fun ω => h.tendsto_brMainSum hF hG hst ω)

theorem abs_brInt_le {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G) {C : ℝ}
    (hC : 0 ≤ C) (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C)
    (hst : s ≤ t) (ω : Ω) :
    |brInt F G X a s t ω| ≤ (Fintype.card ι : ℝ) ^ 2 * (K * ((t : ℝ) - s) * (C * C)) :=
  le_of_tendsto' (h.tendsto_brMainSum hF hG hst ω).abs fun n =>
    h.abs_brMainSum_le hC hD1 hD1' hst n ω

/-- **The pathwise bound of the bracket error sums.** -/
theorem abs_brErrSum_le {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (hG : ContDiff ℝ 3 G)
    {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hD1' : ∀ x, ‖fderiv ℝ G x‖ ≤ C) (hD2' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C)
    (hLip' : ∀ x y, ‖iteratedFDeriv ℝ 2 G x - iteratedFDeriv ℝ 2 G y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    let T := (t : ℝ) - s
    let c2 := (1 / 2) * C + C * (2 * K + K * T)
    let c4 := 2 * c2 * K ^ 2 * T + C * K * (1 + (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2)
    |brErrSum F G X M b a s t n ω| ≤
      (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 * ∑ i, cubeSum M s t i n ω +
        2 * C * c4 * varSum M s t n ω + 2 * c4 ^ 2 * (n * (T / n) ^ 2) := by
  intro T c2 c4
  have hT : (0 : ℝ) ≤ T := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  unfold brErrSum cubeSum varSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ k ∈ Finset.range n, |brErrStep F G X M b a (grid s t n k) (grid s t n (k + 1)) ω|
      ≤ (4 * C * c2 + 16 * K * c2 ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
          ∑ i, |M i (grid s t n (k + 1)) ω - M i (grid s t n k) ω| ^ 3 +
        2 * C * c4 * ((T / n) * ‖Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω‖) +
        2 * c4 ^ 2 * (T / n) ^ 2 := by
    intro k _
    have hq : ((grid s t n (k + 1) : ℝ≥0) : ℝ) - grid s t n k ≤ T := by
      rw [grid_sub hst]; exact mesh_le hT n
    have := h.abs_prod_err_le hF hG hC hD1 hD2 hLip hD1' hD2' hLip'
      (grid_le_succ (s := s) (t := t) n k) hq ω
    rw [grid_sub hst] at this
    exact this
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  ring

end ItoData

end IGBlueprint.Lib.Semimart
