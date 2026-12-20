import IGBlueprint.Lib.N30_2ConditionalProjection

/-! A supported Hilbert--Schmidt cutoff of an isonormal process has
conditional mean in the same supported energy space. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N30_2SupportedMean

open N30_2BasisLocalization

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Conditional expectation of the Hilbert--Schmidt localized Gaussian
series takes values in the actual closed support subspace and has the
expected ambient scalar pairings. -/
theorem exists_supported_condMean (X : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (A : E →L[ℝ] F)
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) (hA : ∀ v, A v ∈ S)
    {C : ℝ} (hC : 0 ≤ C)
    (hHS : ∀ (m : ℕ) (w : Fin m → E), Orthonormal ℝ w → ∑ i, ‖A (w i)‖^2 ≤ C)
    (G : MeasurableSpace Ω) :
    ∃ M : Ω → S, ∀ q : F, (fun ω => ⟪q,(M ω : F)⟫) =ᵐ[μ]
      condExp G μ (fun x => X (A.adjoint q) x) := by
  letI := mΩ
  have : CompleteSpace S := hS.completeSpace_coe
  let A' := A.codRestrict S hA
  have hHS' (m : ℕ) (w : Fin m → E) (hw : Orthonormal ℝ w) : ∑ i, ‖A' (w i)‖^2 ≤ C := hHS m w hw
  obtain ⟨Y,hY⟩ := exists_localized_isometry X A' hC hHS'
  let M := condExp G μ (fun x => Y x)
  refine ⟨M,fun q => ?_⟩
  have heq : S.subtypeL.comp A' = A := rfl
  have hadj : A'.adjoint (S.subtypeL.adjoint q) = A.adjoint q := by
    rw [← heq,ContinuousLinearMap.adjoint_comp]
    rfl
  have hpair := condExp_localized_pairing (G := G) Y X A' hY (S.subtypeL.adjoint q)
  rw [hadj] at hpair
  filter_upwards [hpair] with ω hω
  rw [← hω]
  exact (ContinuousLinearMap.adjoint_inner_left S.subtypeL (M ω) q).symm

end IGBlueprint.Lib.N30_2SupportedMean
