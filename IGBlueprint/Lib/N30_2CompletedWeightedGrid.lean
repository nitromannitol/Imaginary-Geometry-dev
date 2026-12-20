import IGBlueprint.Lib.N30_2WeightedLocal
import IGBlueprint.Lib.N30_2CellAverage
import IGBlueprint.Lib.N30_2GridEnergy

/-! Control the completed weighted cutoff restriction by the actual
local L² restrictions on the finite disjoint cells meeting its gradient
support. The bound is extended from smooth tests by continuity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CompletedWeightedGrid

open N30_2WeightedLocal N30_2SubsquareL2 N30_2LocalEnergySpace N30_2PlanarSquare N30_2MeshGrid N30_2GridEnergy

/-- The weighted completed restriction is bounded by the finite sum of
square-integrals on the cells covering the cutoff gradient. -/
theorem weightedLocal_sq_le_grid {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) {L : ℝ} (hL : 0 ≤ L)
    (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) {N : ℕ} (S : Finset (Fin N × Fin N))
    (hsub : ∀ i ∈ S, cell a' c' δ i ⊆ meshSquare a c l)
    (hsupp : ∀ z ∉ ⋃ i ∈ S, cell a' c' δ i, fderiv ℝ ψ z = 0)
    (v : gradClosure U (zeroSpace U)) :
    let w (z : ℂ) := ‖fderiv ℝ ψ z‖
    let hw : Continuous w := (hψ.continuous_fderiv one_ne_zero).norm
    ‖weightedLocal U a c l w hw v‖^2 ≤ L^2*∑ i ∈ S,
      ‖localSquareL2 U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ v‖^2 := by
  classical
  let w (z : ℂ) := ‖fderiv ℝ ψ z‖
  have hw : Continuous w := (hψ.continuous_fderiv one_ne_zero).norm
  change ‖weightedLocal U a c l w hw v‖^2 ≤ L^2*∑ i ∈ S,
    ‖localSquareL2 U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ v‖^2
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_le (((weightedLocal U a c l w hw).continuous.norm).pow 2)
      (continuous_const.mul (continuous_finsetSum S (fun i _ =>
        ((localSquareL2 U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ).continuous.norm).pow 2)))
  · rw [weightedLocal_gradLin hU hl φ hφK hφone hw hL (fun z => by simpa only [w,abs_of_nonneg (norm_nonneg _)] using hgrad z),
      norm_testWeightedLin_sq]
    have hnorm : (∑ i ∈ S, ‖localSquareL2 U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ (gradLin U f)‖^2) =
        ∑ i ∈ S, ∫ z in cell a' c' δ i, (f.1 z)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [localSquareL2_gradLin_of_subset hU hl φ hφK hφone (hsub i hi),norm_testSquareLin_sq]
      rfl
    rw [hnorm]
    have hpair : Set.Pairwise (↑S : Set (Fin N × Fin N)) (Disjoint on cell a' c' δ) := by
      intro i hi j hj hij
      exact grid_pairwise_disjoint hδ hij
    have hI : Integrable (fun z => (f.1 z)^2) := by
      have hK : HasCompactSupport (fun z => (f.1 z)^2) := f.2.2.1.comp_left (g := fun x : ℝ => x^2) (by norm_num)
      exact (f.2.1.continuous.pow 2).integrable_of_hasCompactSupport hK
    rw [← integral_biUnion_finset (s := cell a' c' δ) (f := fun z => (f.1 z)^2) S
      (fun i _ => measurableSet_meshSquare _ _ _) hpair (fun _ _ => hI.integrableOn)]
    have h := weighted_sq_le (f := f.1) (f.2.1.of_le (by simp)) f.2.2.1 hψ (U := meshSquare a c l)
      (Finset.measurableSet_biUnion S (fun i _ => measurableSet_meshSquare _ _ _)) hL hgrad hsupp
    refine le_trans ?_ h
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with z
    dsimp [w]
    ring

end IGBlueprint.Lib.N30_2CompletedWeightedGrid
