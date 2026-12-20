import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import IGBlueprint.Lib.N30_2SupportedSeries

/-! Actual completed energy-valued Gaussian series after the boundary
cutoff, taking values in the closed energy subspace of its neighborhood.
This is the mean-square localization step of 30.2. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric

namespace IGBlueprint.Lib.N30_2BoundaryGaussian

open N30_2BoundaryHilbertSchmidt N30_2GridSelection N30_2CompletedMultiplier N30_2PlanarSquare

/-- The actual multiplier maps every completed gradient vector into
the energy subspace of the indicated cutoff neighborhood. -/
theorem cutoff_range_supported {U B : TopologicalSpace.Opens ℂ}
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψB : tsupport ψ ⊆ B)
    (hψgradK : HasCompactSupport (fderiv ℝ ψ)) {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P)
    (v : gradClosure U (zeroSpace U)) : mulGrad U ψ hψ v ∈ supportedEnergy U B := by
  obtain ⟨φ,hφone⟩ := exists_unit_anchor hUne
  obtain ⟨a,c,l,hl,hbig⟩ := exists_containing_square (hψgradK.isCompact.union φ.hasCompactSupport.isCompact)
  have hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l := fun z hz => hbig (Or.inr hz)
  have hgradK : ∀ z ∉ meshSquare a c l, fderiv ℝ ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hbig (Or.inl h)))
  obtain ⟨L,hL,hgrad⟩ := exists_gradient_bound (hψ.of_le (by simp)) hψgradK
  exact mulGrad_mem_supported hU hl φ hφK hφone hψ hψB hP hL hvalψ hgrad hgradK v

/-- An orthonormal Gaussian coefficient sequence and orthonormal
harmonic energy sequence produce a mean-square convergent series in
the actual supported completed energy space after cutoff. -/
theorem cutoff_supported_series {U B : TopologicalSpace.Opens ℂ}
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψB : tsupport ψ ⊆ B)
    (hψgradK : HasCompactSupport (fderiv ℝ ψ)) {P : ℝ} (hP : 0 ≤ P) (hvalψ : ∀ z, |ψ z| ≤ P)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (ξ : ℕ → Lp ℝ 2 μ) (hξ : Orthonormal ℝ ξ)
    (v : ℕ → (supportedEnergy U (B : Set ℂ))ᗮ) (hv : Orthonormal ℝ v) :
    let H := (supportedEnergy U (B : Set ℂ))ᗮ
    let S := supportedEnergy U (B : Set ℂ)
    let A := (mulGrad U ψ hψ).comp H.subtypeL
    let A' : H →L[ℝ] S := A.codRestrict S (fun x => cutoff_range_supported hUne hU hψ hψB hψgradK hP hvalψ x.1)
    ∃ Y : Lp S 2 μ, HasSum (fun n => N30_2GaussianSeries.coefficientTerm (ξ n) (A' (v n))) Y := by
  let H := (supportedEnergy U (B : Set ℂ))ᗮ
  let S := supportedEnergy U (B : Set ℂ)
  let A := (mulGrad U ψ hψ).comp H.subtypeL
  let A' : H →L[ℝ] S := A.codRestrict S (fun x => cutoff_range_supported hUne hU hψ hψB hψgradK hP hvalψ x.1)
  have hHS0 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (w : Fin m → H), Orthonormal ℝ w → ∑ i, ‖A (w i)‖^2 ≤ C :=
    cutoff_hilbertSchmidt (U := U) (B := B) hUne hU hψ hψB hψgradK hP hvalψ
  obtain ⟨C,hC,hHS⟩ := hHS0
  have hclosed : IsClosed (S : Set (gradClosure U (zeroSpace U))) := by
    dsimp only [S, supportedEnergy]
    exact Submodule.isClosed_topologicalClosure _
  exact N30_2SupportedSeries.hasSum_codRestrict S hclosed A
    (fun x => cutoff_range_supported hUne hU hψ hψB hψgradK hP hvalψ x.1) hv ξ hξ hC hHS

end IGBlueprint.Lib.N30_2BoundaryGaussian
