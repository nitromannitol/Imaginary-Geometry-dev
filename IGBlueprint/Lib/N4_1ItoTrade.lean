import IGBlueprint.Lib.SemimartStep

/-! The centered part of a one-dimensional Taylor increment is a pair
of bounded predictable trades against the martingale and its compensated
square. The coefficients may depend on the past field of charts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

def trade (M D : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, D (grid s t n i) ω *
    (M (grid s t n (i+1)) ω - M (grid s t n i) ω)

theorem trade_zero {M D : ℝ≥0 → Ω → ℝ} {K : ℝ} (hM : Martingale M 𝓕 P)
    (hm : StronglyAdapted 𝓕 D) (hb : ∀ t ω, |D t ω| ≤ K)
    (hst : s ≤ t) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 s] ξ)
    (hξb : ∀ ω, |ξ ω| ≤ 1) (n : ℕ) :
    Integrable (fun ω => ξ ω * trade M D s t n ω) P ∧
      ∫ ω, ξ ω * trade M D s t n ω ∂P = 0 := by
  let X := fun i ω => (ξ ω * D (grid s t n i) ω) *
    (M (grid s t n (i+1)) ω - M (grid s t n i) ω)
  have h (i : ℕ) (hi : i ∈ Finset.range n) :
      Integrable (X i) P ∧ ∫ ω, X i ω ∂P = 0 := by
    let u := grid s t n i
    let v := grid s t n (i+1)
    have hsu : s ≤ u := (grid_mem hst (Finset.mem_range.mp hi).le).1
    have huv : u ≤ v := grid_mono n (Nat.le_succ i)
    have ha : StronglyMeasurable[𝓕 u] (fun ω => ξ ω * D u ω) :=
      (hξ.mono (𝓕.mono hsu)).mul (hm u)
    have hk (ω) : |ξ ω * D u ω| ≤ K := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hξb ω)).trans (hb u ω)
    exact ⟨((hM.integrable v).sub (hM.integrable u)).bdd_mul
      (ha.mono (𝓕.le u)).aestronglyMeasurable (.of_forall hk),
      MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero hM huv ha hk⟩
  have e : (fun ω => ξ ω * trade M D s t n ω) = fun ω => ∑ i ∈ Finset.range n, X i ω := by
    funext ω
    simp only [trade,Finset.mul_sum,X,mul_assoc]
  rw [e]
  refine ⟨integrable_finsetSum _ fun i hi => (h i hi).1,?_⟩
  rw [integral_finsetSum _ fun i hi => (h i hi).1]
  exact Finset.sum_eq_zero fun i hi => (h i hi).2

end IGBlueprint.Lib.N4_1
