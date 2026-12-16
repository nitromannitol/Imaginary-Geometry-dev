import IGBlueprint.Lib.SemimartItoB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IGBlueprint.Lib.Semimart

/-! # The multidimensional Itô formula in martingale-problem form

**`ItoData.integral_mul_ito_eq_zero`**: under `ItoData P 𝓕 X M b a K`, for `F ∈ C³` with
`|F|, ‖DF‖, ‖D²F‖ ≤ C`, `D²F` `C`-Lipschitz, `s ≤ t` and bounded `𝓕_s`-measurable `ξ`,
`E[ξ (F(X_t) − F(X_s) − ∫ₛᵗ itoGen F (X_u) (b_u) (a_u) du)] = 0`.

Proof: on the uniform grid with `n` cells, `F(X_t) − F(X_s)` is the sum of the main terms
(`mainSum`), the martingale terms (orthogonal to `ξ`) and the Taylor errors (`errSum`).
`E[ξ mainSum] → E[ξ ∫ itoGen]` by dominated convergence, and `E|errSum| → 0` by the cubic
sums, the pathwise vanishing of `Δ ∑ ‖ΔM‖` and the deterministic part. -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nat_mul_mesh_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : (n : ℝ) * (T / n) ≤ T := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn, hT]
  · have : (n : ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp)

theorem integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)

theorem abs_mul_le_of_le_one {x y B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ B) : |x * y| ≤ B := by
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_right hx (abs_nonneg y)
  linarith

theorem grid_le_succ {s t : ℝ≥0} (n k : ℕ) : grid s t n k ≤ grid s t n (k + 1) :=
  grid_mono n (Nat.le_succ k)

theorem le_grid {s t : ℝ≥0} (n k : ℕ) : s ≤ grid s t n k :=
  calc s = grid s t n 0 := (grid_zero n).symm
    _ ≤ grid s t n k := grid_mono n (Nat.zero_le k)

/-- The main sums on the uniform grid. -/
def mainSum (F : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (b : ι → ℝ → Ω → ℝ)
    (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, mainTerm F (X (grid s t n k) ω)
    (Dv b (grid s t n (k + 1)) ω - Dv b (grid s t n k) ω)
    (fun i j => Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω)

/-- The martingale term of the `k`-th cell. -/
def martStep (F : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (n k : ℕ) (ω : Ω) : ℝ :=
  martTerm F (X (grid s t n k) ω) (Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω)
    (fun i j => Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω)

/-- The error sums on the uniform grid. -/
def errSum (F : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ)
    (b : ι → ℝ → Ω → ℝ) (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, errTerm F X M b a (grid s t n k) (grid s t n (k + 1)) ω

/-- The cubic sums of one coordinate. -/
def cubeSum (M : ι → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (i : ι) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, |M i (grid s t n (k + 1)) ω - M i (grid s t n k) ω| ^ 3

/-- The mesh times the variation sums. -/
def varSum (M : ι → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (((t : ℝ) - s) / n) * ∑ k ∈ Finset.range n, ‖Mv M (grid s t n (k + 1)) ω - Mv M (grid s t n k) ω‖

/-- The integral of the generator along the path. -/
def genInt (F : (ι → ℝ) → ℝ) (X : ℝ≥0 → Ω → ι → ℝ) (b : ι → ℝ → Ω → ℝ)
    (a : ι → ι → ℝ → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (s : ℝ)..t, itoGen F (X u.toNNReal ω) (fun i => b i u ω) (fun i j => a i j u ω)

namespace ItoData

variable {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
  {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P 𝓕 X M b a K)
include h

section Bounds

variable {s t : ℝ≥0}

theorem abs_Dv_grid_le (hst : s ≤ t) (n k : ℕ) (i : ι) (ω : Ω) :
    |(Dv b (grid s t n (k + 1)) ω - Dv b (grid s t n k) ω) i| ≤ K * (((t : ℝ) - s) / n) := by
  have := h.abs_Dv_sub_le i (grid_le_succ (s := s) (t := t) n k) ω
  rw [grid_sub hst] at this
  exact this

theorem abs_Ab_grid_le (hst : s ≤ t) (n k : ℕ) (i j : ι) (ω : Ω) :
    |Ab a i j (grid s t n (k + 1)) ω - Ab a i j (grid s t n k) ω| ≤ K * (((t : ℝ) - s) / n) := by
  have := h.abs_Ab_sub_le i j (grid_le_succ (s := s) (t := t) n k) ω
  rw [grid_sub hst] at this
  exact this

theorem measurable_mainTerm {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (p q : ℝ≥0) :
    Measurable fun ω => mainTerm F (X p ω) (Dv b q ω - Dv b p ω)
      (fun i j => Ab a i j q ω - Ab a i j p ω) := by
  unfold mainTerm
  refine (Finset.measurable_sum _ fun i _ => ?_).add (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_))
  · exact ((measurable_pi_apply i).comp ((h.measurable_Dv q).sub (h.measurable_Dv p))).mul
      ((continuous_D1 hF i).measurable.comp (h.measurable_X p))
  · exact ((h.measurable_Ab i j q).sub (h.measurable_Ab i j p)).mul
      ((continuous_D2 hF i j).measurable.comp (h.measurable_X p))

theorem measurable_martTerm {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (p q : ℝ≥0) :
    Measurable fun ω => martTerm F (X p ω) (Mv M q ω - Mv M p ω)
      (fun i j => Ab a i j q ω - Ab a i j p ω) := by
  unfold martTerm
  refine (Finset.measurable_sum _ fun i _ => ?_).add (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_))
  · exact ((h.measurable_M i q).sub (h.measurable_M i p)).mul
      ((continuous_D1 hF i).measurable.comp (h.measurable_X p))
  · exact ((continuous_D2 hF i j).measurable.comp (h.measurable_X p)).mul
      ((((h.measurable_M i q).sub (h.measurable_M i p)).mul
        ((h.measurable_M j q).sub (h.measurable_M j p))).sub
        ((h.measurable_Ab i j q).sub (h.measurable_Ab i j p)))

theorem measurable_mainSum {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (s t : ℝ≥0) (n : ℕ) :
    Measurable fun ω => mainSum F X b a s t n ω := by
  unfold mainSum
  exact Finset.measurable_sum _ fun k _ => h.measurable_mainTerm hF _ _

theorem abs_mainSum_le {F : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    |mainSum F X b a s t n ω| ≤
      C * K * ((t : ℝ) - s) * ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hδ : 0 ≤ K * (((t : ℝ) - s) / n) :=
    mul_nonneg h.K_nonneg (div_nonneg hT (Nat.cast_nonneg n))
  unfold mainSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => abs_mainTerm_le hC hδ hD1 hD2 _ _ _
    (fun i => h.abs_Dv_grid_le hst n k i ω) (fun i j => h.abs_Ab_grid_le hst n k i j ω)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2 := by positivity
  calc (n : ℝ) * (C * (K * (((t : ℝ) - s) / n)) *
        ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2))
      = C * K * ((n : ℝ) * (((t : ℝ) - s) / n)) *
        ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (nat_mul_mesh_le hT n) (mul_nonneg hC h.K_nonneg)) hc

theorem abs_martStep_le {F : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C) (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hst : s ≤ t) (n k : ℕ) (ω : Ω) :
    |martStep F X M a s t n k ω| ≤ C * ((Fintype.card ι : ℝ) * (2 * K) +
      (Fintype.card ι : ℝ) ^ 2 * (2 * K * (2 * K) + K * (((t : ℝ) - s) / n))) := by
  have hT : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hδ : 0 ≤ K * (((t : ℝ) - s) / n) :=
    mul_nonneg h.K_nonneg (div_nonneg hT (Nat.cast_nonneg n))
  exact abs_martTerm_le hC (by linarith [h.K_nonneg]) hδ hD1 hD2 _ _ _
    (fun i => h.abs_M_sub_le i _ _ ω) (fun i j => h.abs_Ab_grid_le hst n k i j ω)

/-- **The pathwise bound of the error sums.** -/
theorem abs_errSum_le {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) {C : ℝ} (hC : 0 ≤ C)
    (hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hLip : ∀ x y, ‖iteratedFDeriv ℝ 2 F x - iteratedFDeriv ℝ 2 F y‖ ≤ C * ‖x - y‖)
    (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    |errSum F X M b a s t n ω| ≤
      4 * C * (Fintype.card ι : ℝ) ^ 2 * ∑ i, cubeSum M s t i n ω + C * K * varSum M s t n ω +
        n * (C * (4 * (K * (((t : ℝ) - s) / n)) ^ 3 + 1 / 2 * (K * (((t : ℝ) - s) / n)) ^ 2)) := by
  unfold errSum cubeSum varSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ =>
    h.abs_errTerm_le hF hC hD2 hLip (grid_le_succ (s := s) (t := t) n k) ω).trans_eq ?_
  simp only [grid_sub hst]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  ring

end Bounds

end ItoData

end IGBlueprint.Lib.Semimart
