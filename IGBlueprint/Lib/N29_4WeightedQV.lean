import InteractingSLE.Spec.Ito.GenCvQuadratic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE.Ito.GenCont MathFin MathFin.LevyQuadraticSums

/-- Predictable bounded weights preserve the mean-square convergence of
centered quadratic sums for general bounded continuous brackets. -/
theorem integral_weighted_quadError_sq_le {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ} {K L C : ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x => M t x^2-A t x) F P)
    (hK : ∀ t x, |M t x| ≤ K) (hL : ∀ t x, |A t x| ≤ L)
    {π : ℕ → ℝ≥0} (hπ : Monotone π) (n : ℕ) {θ : ℕ → Ω → ℝ}
    (hθ : ∀ k, StronglyMeasurable[F (π k)] (θ k)) (hC : ∀ k x, |θ k x| ≤ C) :
    (∫ x, (∑ k ∈ range n, θ k x*((M (π (k+1)) x-M (π k) x)^2-(A (π (k+1)) x-A (π k) x)))^2 ∂P)
      ≤ C^2*(∫ x, quadError M A π n x ^ 2 ∂P) := by
  let Y := fun k x => (M (π (k+1)) x-M (π k) x)^2-(A (π (k+1)) x-A (π k) x)
  let Z := fun k x => θ k x*Y k x
  have hAm := stronglyAdapted_of_martingale_sq_sub hM hM2
  have hYa (k : ℕ) : StronglyMeasurable[F (π (k+1))] (Y k) :=
    (((hM.1 _).sub ((hM.1 _).mono (F.mono (hπ (Nat.le_succ k))))).pow 2).sub
      ((hAm _).sub ((hAm _).mono (F.mono (hπ (Nat.le_succ k)))))
  have hYb (k : ℕ) (x : Ω) : |Y k x| ≤ (2*K)^2+2*L :=
    abs_centred_le hK hL _ _ _
  have hZa (k : ℕ) : StronglyMeasurable[F (π (k+1))] (Z k) :=
    ((hθ k).mono (F.mono (hπ (Nat.le_succ k)))).mul (hYa k)
  have hZb (k : ℕ) (x : Ω) : |Z k x| ≤ C*((2*K)^2+2*L) := by
    dsimp [Z]; rw [abs_mul]
    exact mul_le_mul (hC k x) (hYb k x) (abs_nonneg _) ((abs_nonneg _).trans (hC k x))
  have hZ (k : ℕ) : MemLp (Z k) 2 P :=
    memLp_of_abs_le ((hZa k).mono (F.le _)).aestronglyMeasurable (hZb k) 2
  have hYi (k : ℕ) : MemLp (Y k) 2 P := memLp_centred hM hM2 hK hL _ _ 2
  have hi (k l : ℕ) : Integrable (fun x => Z k x*Z l x) P := (hZ k).integrable_mul (hZ l)
  have hz (k l : ℕ) (hlk : l < k) : (∫ x, Z l x*Z k x ∂P) = 0 := by
    have h₁ : π (l+1) ≤ π k := hπ hlk
    have hpa := ((hZa l).mono (F.mono h₁)).mul (hθ k)
    have hpb (x : Ω) : |Z l x*θ k x| ≤ (C*((2*K)^2+2*L))*C := by
      rw [abs_mul]
      exact mul_le_mul (hZb l x) (hC k x) (abs_nonneg _) ((abs_nonneg _).trans (hZb l x))
    have h := integral_mul_sq_increment_sub hM hM2 hK (hπ (Nat.le_succ k)) hpa hpb
    simpa only [Z,Y,mul_assoc,Pi.mul_apply,Nat.succ_eq_add_one] using h
  have he : (∫ x, (∑ k ∈ range n, Z k x)^2 ∂P) = ∑ k ∈ range n, ∫ x, Z k x^2 ∂P := by
    calc
      (∫ x, (∑ k ∈ range n, Z k x)^2 ∂P) =
          ∫ x, ∑ k ∈ range n, ∑ l ∈ range n, Z k x*Z l x ∂P := by simp_rw [sq,sum_mul_sum]
      _ = ∑ k ∈ range n, ∑ l ∈ range n, ∫ x, Z k x*Z l x ∂P := by
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
        exact sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hi k l
      _ = ∑ k ∈ range n, ∫ x, Z k x^2 ∂P := by
        refine sum_congr rfl fun k hk => ?_
        rw [sum_eq_single k (fun l _ hlk => ?_) (fun h => (h hk).elim)]
        · simp_rw [sq]
        · rcases lt_or_gt_of_ne hlk with hlt | hgt
          · exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans (hz k l hlt)
          · exact hz l k hgt
  change (∫ x, (∑ k ∈ range n, Z k x)^2 ∂P) ≤ _
  rw [he]
  have h := integral_sq_sum_centred hM hM2 hK hL hπ n
  change (∫ x, quadError M A π n x^2 ∂P) = ∑ k ∈ range n, ∫ x, Y k x^2 ∂P at h
  rw [h,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [←integral_const_mul]
  apply integral_mono (hZ k).integrable_sq ((hYi k).integrable_sq.const_mul _)
  intro x
  dsimp [Z]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hC k x)).1 (abs_le.1 (hC k x)).2) (sq_nonneg _)

end IGBlueprint.Lib.N29_4
