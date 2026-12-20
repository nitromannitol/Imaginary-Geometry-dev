import IGBlueprint.Lib.N30_2MeshGrid
import IGBlueprint.Lib.N30_2CutoffIdentity

/-! Sum the actual square Poincaré bounds over a finite disjoint mesh
of cells selected by a cutoff-gradient support. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open QuantumZipper QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2GridEnergy

open N30_2PlanarSquare N30_2MeshGrid

/-- The zero-average mesh estimate on a finite union of disjoint
cells, with the exact same constant as on each individual square. -/
theorem grid_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f)
    {a c l : ℝ} {N : ℕ} (hl : 0 < l) (S : Finset (Fin N × Fin N))
    (hzero : ∀ i ∈ S, ∫ z in cell a c l i, f z = 0) :
    ∫ z in ⋃ i ∈ S, cell a c l i, f z^2 ≤
      2*l^2*∫ z in ⋃ i ∈ S, cell a c l i, ‖fderiv ℝ f z‖^2 := by
  have hfsqK : HasCompactSupport (fun z => f z^2) := hK.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hfc : Integrable (fun z => f z^2) := (hf.continuous.pow 2).integrable_of_hasCompactSupport hfsqK
  have hfdK : HasCompactSupport (fun z => ‖fderiv ℝ f z‖^2) :=
    (hK.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hfd : Integrable (fun z => ‖fderiv ℝ f z‖^2) :=
    ((hf.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hfdK
  have hm (i : Fin N × Fin N) : MeasurableSet (cell a c l i) := measurableSet_meshSquare _ _ _
  have hpair : Set.Pairwise (↑S : Set (Fin N × Fin N)) (Disjoint on cell a c l) := by
    intro i hi j hj hij
    exact grid_pairwise_disjoint hl hij
  rw [integral_biUnion_finset S (fun i _ => hm i) hpair (fun _ _ => hfc.integrableOn),
    integral_biUnion_finset S (fun i _ => hm i) hpair (fun _ _ => hfd.integrableOn),Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => planar_square_poincare hf hl (hzero i hi))

/-- Where the gradient of a cutoff vanishes off the mesh and has a
uniform bound, its weighted square integral is controlled by the
unweighted square integral on those mesh cells. -/
theorem weighted_sq_le {f ψ : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hψ : ContDiff ℝ 1 ψ) {U K : Set ℂ} (hK : MeasurableSet K)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L)
    (hsupp : ∀ z ∉ K, fderiv ℝ ψ z = 0) :
    ∫ z in U, f z^2 * ‖fderiv ℝ ψ z‖^2 ≤ L^2 * ∫ z in K, f z^2 := by
  have hfsqK : HasCompactSupport (fun z => f z^2) := hfc.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have hfsq : Integrable (fun z => f z^2) := (hf.continuous.pow 2).integrable_of_hasCompactSupport hfsqK
  have hft : Integrable (fun z => f z^2*‖fderiv ℝ ψ z‖^2) :=
    ((hf.continuous.pow 2).mul ((hψ.continuous_fderiv one_ne_zero).norm.pow 2)).integrable_of_hasCompactSupport
      hfsqK.mul_right
  calc
    ∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2 ≤ ∫ z, f z^2*‖fderiv ℝ ψ z‖^2 :=
      setIntegral_le_integral hft (ae_of_all _ fun _ => by positivity)
    _ ≤ ∫ z, L^2*K.indicator (fun w => f w^2) z := by
      refine integral_mono hft ((hfsq.integrableOn.integrable_indicator hK).const_mul _) (fun z => ?_)
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz,mul_comm (L^2)]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hL).2 (hbound z)) (sq_nonneg _)
      · rw [hsupp z hz,norm_zero,zero_pow two_ne_zero,mul_zero,indicator_of_notMem hz,mul_zero]
    _ = _ := by rw [integral_const_mul,integral_indicator hK]

/-- The extension by zero of a genuine zero-boundary function has its
full derivative-square energy inside the original domain. -/
theorem derivative_sq_integral_eq {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    ∫ z, ‖fderiv ℝ f z‖^2 = ∫ z in U, ‖fderiv ℝ f z‖^2 := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hf.2.2 h)),norm_zero,zero_pow two_ne_zero]

end IGBlueprint.Lib.N30_2GridEnergy
