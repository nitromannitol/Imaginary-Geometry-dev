import IGBlueprint.Lib.N30_2GaussianSeries

/-! A square-summable random energy expansion remains in a closed
subspace when every localized deterministic term belongs to it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2SupportedSeries

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Mean-square convergence with values in the closed support subspace. -/
theorem hasSum_codRestrict {ι : Type*} (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    (A : E →L[ℝ] F) (hA : ∀ x, A x ∈ S) {v : ι → E} (hv : Orthonormal ℝ v)
    (ξ : ι → Lp ℝ 2 μ) (hξ : Orthonormal ℝ ξ) {C : ℝ} (hC : 0 ≤ C)
    (hHS : ∀ (m : ℕ) (w : Fin m → E), Orthonormal ℝ w → ∑ i, ‖A (w i)‖^2 ≤ C) :
    ∃ Y : Lp S 2 μ, HasSum (fun n => N30_2GaussianSeries.coefficientTerm (ξ n) (A.codRestrict S hA (v n))) Y := by
  have : CompleteSpace S := hS.completeSpace_coe
  let A' := A.codRestrict S hA
  have hs : Summable (fun n => N30_2GaussianSeries.coefficientTerm (ξ n) (A' (v n))) :=
    N30_2GaussianSeries.summable_coefficient_series (A := A') hv ξ hξ hC hHS
  exact ⟨_,hs.hasSum⟩

end IGBlueprint.Lib.N30_2SupportedSeries
