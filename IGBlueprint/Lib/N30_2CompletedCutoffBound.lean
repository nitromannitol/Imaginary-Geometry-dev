import IGBlueprint.Lib.N30_2CutoffPolarization
import IGBlueprint.Lib.N30_2CompletedWeightedGrid
import IGBlueprint.Lib.N30_2CompletedPoincare
import IGBlueprint.Lib.N30_2CompletedGridEnergy

/-! Completed weak harmonicity, actual grid averages, and actual
local gradient transport give the mesh-small cutoff norm estimate.
This is the completed-space form of the central estimate in 30.2. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CompletedCutoffBound

open N30_2CompletedMultiplier N30_2CutoffPolarization N30_2WeightedLocal N30_2CompletedWeightedGrid
open N30_2CompletedPoincare N30_2CompletedGridEnergy N30_2LocalGradient N30_2CellAverage
open N30_2LocalEnergySpace N30_2PlanarSquare N30_2MeshGrid

/-- On the closed orthogonal harmonic complement, the completed cutoff
energy equals the normalized square of the weighted local restriction. -/
theorem harmonic_cutoff_identity {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (hφone : ∫ z, φ z = 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    {B : Set ℂ} (hψB : tsupport ψ ⊆ B)
    {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hval : ∀ z, |ψ z| ≤ P)
    (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) (hsupp : ∀ z ∉ meshSquare a c l, fderiv ℝ ψ z = 0)
    {v : gradClosure U (zeroSpace U)} (hv : v ∈ (supportedEnergy U B)ᗮ) :
    ‖mulGrad U ψ hψ v‖^2 = (2*Real.pi)⁻¹*
      ‖weightedLocal U a c l (fun z => ‖fderiv ℝ ψ z‖) (hψ.continuous_fderiv (by simp)).norm v‖^2 := by
  let ψ₂ (z : ℂ) := ψ z ^ 2
  have hψ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₂ := hψ.pow 2
  have hψ₂B : tsupport ψ₂ ⊆ B := by
    change tsupport (fun z => ψ z^2) ⊆ B
    simp only [pow_two]
    exact tsupport_mul_subset_left.trans hψB
  obtain ⟨hv₂,hg₂,hs₂⟩ := squared_cutoff_bounds (hψ.differentiable (by simp)) hP hL hval hgrad hsupp
  have hS := mulGrad_mem_supported hU hl φ hφK hφone hψ₂ hψ₂B
    (sq_nonneg P) (by positivity : 0 ≤ 2*P*L) hv₂ hg₂ hs₂ v
  have hzero : ⟪v,mulGrad U ψ₂ hψ₂ v⟫ = 0 := (Submodule.mem_orthogonal' _ v).1 hv _ hS
  have h := completed_cutoff_energy_identity hU hl φ hφK hφone hψ hP hL hval hgrad hsupp v
  dsimp only at h
  rwa [hzero,add_zero] at h

/-- A completed harmonic cutoff with zero average on its gradient
cells is mesh-small in energy relative to any vector having the same
actual local gradient on those cells. -/
theorem cutoff_norm_sq_le_grid {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) {B : Set ℂ} (hψB : tsupport ψ ⊆ B)
    {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hval : ∀ z, |ψ z| ≤ P)
    (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) {N : ℕ} (S : Finset (Fin N × Fin N))
    (hsub : ∀ i ∈ S, cell a' c' δ i ⊆ meshSquare a c l)
    (hsupp : ∀ z ∉ ⋃ i ∈ S, cell a' c' δ i, fderiv ℝ ψ z = 0)
    {v u : gradClosure U (zeroSpace U)} (hv : v ∈ (supportedEnergy U B)ᗮ)
    (hzero : ∀ i ∈ S, cellIntegral U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ v = 0)
    (hlocal : ∀ i ∈ S, localGrad U (cell a' c' δ i) v = localGrad U (cell a' c' δ i) u) :
    ‖mulGrad U ψ hψ v‖^2 ≤ 2*L^2*δ^2*‖u‖^2 := by
  have hsuppK (z : ℂ) (hz : z ∉ meshSquare a c l) : fderiv ℝ ψ z = 0 := by
    apply hsupp z
    intro h
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.1 h
    exact hz (hsub i hi hz')
  let w (z : ℂ) := ‖fderiv ℝ ψ z‖
  have hw : Continuous w := (hψ.continuous_fderiv (by simp)).norm
  rw [harmonic_cutoff_identity hU hl φ hφK hφone hψ hψB hP hL hval hgrad hsuppK hv]
  have hWeighted := weightedLocal_sq_le_grid hU hl hδ φ hφK hφone
    (hψ.of_le (by simp)) hL hgrad S hsub hsupp v
  have hSum : ∑ i ∈ S, ‖localSquareL2 U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ v‖^2 ≤
      4*Real.pi*δ^2*‖u‖^2 := by
    calc
      ∑ i ∈ S, ‖localSquareL2 U (a'+(i.1 : ℕ)*δ) (c'+(i.2 : ℕ)*δ) δ v‖^2 ≤
        ∑ i ∈ S, 4*Real.pi*δ^2*‖localGrad U (cell a' c' δ i) u‖^2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have h := completed_zero_average_poincare hU hl hδ φ hφK hφone (hsub i hi) (hzero i hi)
          change _ ≤ 4*Real.pi*δ^2*‖localGrad U (cell a' c' δ i) v‖^2 at h
          rwa [hlocal i hi] at h
      _ = 4*Real.pi*δ^2*(∑ i ∈ S, ‖localGrad U (cell a' c' δ i) u‖^2) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_localGrad_sq_le hδ S u) (by positivity)
  exact (mul_le_mul_of_nonneg_left (hWeighted.trans (mul_le_mul_of_nonneg_left hSum (sq_nonneg _)))
    (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq (by field_simp [Real.pi_ne_zero]; ring)

end IGBlueprint.Lib.N30_2CompletedCutoffBound
