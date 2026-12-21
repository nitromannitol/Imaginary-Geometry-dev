import IGBlueprint.Lib.N4_1ItoTrade
import IGBlueprint.Lib.SemimartItoC
import IGBlueprint.Lib.N2_2Ito

/-! Predictable trades against a bounded martingale have uniformly bounded
second moments, even when pathwise Taylor estimates have random constants. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open Semimart N2_2Ito
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M D : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

set_option maxHeartbeats 500000 in
theorem integral_trade_sq_le {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hm : Martingale M F P) (hM : ∀ u ω, |M u ω| ≤ K)
    (hd : StronglyAdapted F D) (hD : ∀ u ω, |D u ω| ≤ L)
    (n : ℕ) : ∫ ω, trade M D s t n ω ^ 2 ∂P ≤ L^2*K^2 := by
  let A := fun u ω => M u ω ^ 2
  have hA (u : ℝ≥0) : Integrable (A u) P :=
    integrable_of_abs_le (((hm.stronglyAdapted u).mono (F.le u)).measurable.pow_const 2) (B := K^2) (fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq.2 (by simpa [abs_of_nonneg hK] using hM u ω))
  have hsq : IsSqMart F P M A := ⟨hm,by simp only [A,sub_self]; exact martingale_const F P (0 : ℝ),fun u =>
    MemLp.of_bound ((hm.stronglyAdapted u).mono (F.le u)).aestronglyMeasurable K (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hM u ω)⟩
  let u := grid s t n
  let Y (i : ℕ) (ω : Ω) := D (u i) ω * (M (u (i+1)) ω - M (u i) ω)
  have hY (i : ℕ) : MemLp (Y i) 2 P := memLp_bdd_mul (hd _) (hD _) ((hsq.memLp _).sub (hsq.memLp _))
  have hi (i j : ℕ) : Integrable (fun ω => Y i ω*Y j ω) P := (hY i).integrable_mul (hY j)
  have horth (i j : ℕ) (hij : i ≠ j) : ∫ ω, Y i ω*Y j ω ∂P = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · have hle : u (i+1) ≤ u j := grid_mono n h
      have he := hsq.integral_pair_of_le hA (grid_mono n (Nat.le_succ i)) (grid_mono n (Nat.le_succ j)) (grid_mono n h.le)
        (hd (u i)) (hd (u j)) (hD (u i)) (hD (u j))
      rw [max_eq_left ((min_le_left _ _).trans hle)] at he
      simp only [u,sub_self,mul_zero,integral_zero] at he
      have eq : (fun ω => Y i ω*Y j ω) = fun ω => D (u i) ω*D (u j) ω*(M (u (i+1)) ω-M (u i) ω)*(M (u (j+1)) ω-M (u j) ω) := by
        funext ω; dsimp [Y]; ring
      rw [eq,he]
    · have hle : u (j+1) ≤ u i := grid_mono n h
      have he := hsq.integral_pair_of_le hA (grid_mono n (Nat.le_succ j)) (grid_mono n (Nat.le_succ i)) (grid_mono n h.le)
        (hd (u j)) (hd (u i)) (hD (u j)) (hD (u i))
      rw [max_eq_left ((min_le_left _ _).trans hle)] at he
      simp only [u,sub_self,mul_zero,integral_zero] at he
      have eq : (fun ω => Y i ω*Y j ω) = fun ω => D (u j) ω*D (u i) ω*(M (u (j+1)) ω-M (u j) ω)*(M (u (i+1)) ω-M (u i) ω) := by
        funext ω; dsimp [Y]; ring
      rw [eq,he]
  have hdiag (i : ℕ) : ∫ ω, Y i ω*Y i ω ∂P ≤ L^2*((∫ ω, A (u (i+1)) ω ∂P) - ∫ ω, A (u i) ω ∂P) := by
    have hs := hsq.integral_mul_sq_incr hA (s := u i) (t := u (i+1)) (grid_mono n (Nat.le_succ i)) (Y := fun _ => 1) stronglyMeasurable_const
      (C := 1) (by simp)
    simp only [one_mul] at hs
    have hInc : Integrable (fun ω => (M (u (i+1)) ω-M (u i) ω)^2) P := ((hsq.memLp (u (i+1))).sub (hsq.memLp (u i))).integrable_sq
    have hAdiff : Integrable (fun ω => A (u (i+1)) ω-A (u i) ω) P := (hA _).sub (hA _)
    rw [integral_sub hInc hAdiff,sub_eq_zero,integral_sub (hA _) (hA _)] at hs
    rw [← hs,← integral_const_mul]
    apply integral_mono (hi i i) (hInc.const_mul _)
    intro ω
    simp only [Y,← sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (by simpa [abs_of_nonneg hL] using hD (u i) ω)) (sq_nonneg _)
  have hdiagSum : ∫ ω, trade M D s t n ω ^ 2 ∂P = ∑ i ∈ range n, ∫ ω, Y i ω*Y i ω ∂P := by
    change ∫ ω, (∑ i ∈ range n, Y i ω)^2 ∂P = _
    simp only [sq,sum_mul_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine sum_congr rfl fun i hii => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact sum_eq_single_of_mem i hii fun j _ hji => horth i j hji.symm
  rw [hdiagSum]
  refine (sum_le_sum fun i _ => hdiag i).trans ?_
  rw [← mul_sum, sum_range_sub (fun i => ∫ ω, A (u i) ω ∂P) n]
  have hAt : ∫ ω, A (u n) ω ∂P ≤ K^2 := by
    calc
      _ ≤ ∫ _ : Ω, K^2 ∂P := integral_mono (hA _) (integrable_const _) fun ω => sq_le_sq.2 (by simpa [abs_of_nonneg hK] using hM (u n) ω)
      _ = _ := by simp
  have hAs : 0 ≤ ∫ ω, A (u 0) ω ∂P := integral_nonneg fun ω => sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.integral_trade_sq_le
