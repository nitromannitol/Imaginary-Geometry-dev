import IGBlueprint.Lib.N21_1DiskVCovLimit
import IGBlueprint.Lib.N2_2Mix

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Radial} {N : ℕ} {ω : Ω}

/-- Finite sums of arbitrary real test coefficients in the limiting
remaining covariance. -/
theorem diskVCov_sum_sum (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → DiskTest) :
    diskVCov N X τ (∑ i∈s,c i • φ i) (∑ i∈s,c i • φ i) ω=
      ∑ i∈s,∑ j∈s,c i*c j*diskVCov N X τ (φ i) (φ j) ω := by
  have hl (ψ : DiskTest) : diskVCov N X τ (∑ i∈s,c i • φ i) ψ ω=
      ∑ i∈s,c i*diskVCov N X τ (φ i) ψ ω := by
    induction s using Finset.induction_on with
    | empty =>
      have h := diskVCov_smul_left hc hInt τ 0 (0:DiskTest) ψ
      simpa using h
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,diskVCov_add_left hc hInt,diskVCov_smul_left hc hInt,ih,Finset.sum_insert hi]
  have hr (i : ι) : diskVCov N X τ (φ i) (∑ j∈s,c j • φ j) ω=
      ∑ j∈s,c j*diskVCov N X τ (φ i) (φ j) ω := by
    rw [diskVCov_comm,hl]
    apply Finset.sum_congr rfl
    intro j _
    rw [diskVCov_comm τ (φ j) (φ i)]
  rw [hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The remaining covariance on any countable collection of tests is a
positive semidefinite kernel, including at the lifetime. -/
theorem diskVCov_psd (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) (φ : ℕ → DiskTest) (S : Finset ℕ) :
    LQGDimension.PSDOn S (fun n m => diskVCov N X τ (φ n) (φ m) ω) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    exact diskVCov_comm τ _ _
  · have he : dotProduct (star x) (Matrix.mulVec (Matrix.of (fun i j : S => diskVCov N X τ (φ i) (φ j) ω)) x)=
        diskVCov N X τ (∑ i : S,x i • φ i) (∑ i : S,x i • φ i) ω := by
      rw [diskVCov_sum_sum hc hInt]
      simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,star_trivial,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    exact diskVCov_self_nonneg hc hInt τ _

/-- The countable generating tests of the frozen disk distribution
space use the existing integer-combination coordinate system. -/
def diskGen (n : ℕ) : DiskTest := LQGMetric.distGen dWin (Nat.unpair n)

end IGBlueprint.Lib.N21_1Pair
