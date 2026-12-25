import IGBlueprint.SurveyKernels

/-!
# Finite Dirichlet energy passes to limits

`dirichletMember` is a bound of the pairings with test functions by the Green covariance. A bound with
one constant for all members of a sequence therefore holds for the limit of the pairings. This is the
last step of the finite energy clause for the whole path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology

namespace IGBlueprint.PrintedIV.Tail

theorem dirichletMember_of_tendsto {A : Window} {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ∀ φ : Test A, (∫ z, f j z * φ z) ^ 2 ≤ C * greenCov (points A) φ φ)
    (hl : ∀ φ : Test A, Tendsto (fun j => ∫ z, f j z * φ z) atTop (𝓝 (∫ z, g z * φ z))) :
    dirichletMember A g :=
  ⟨C, hC, fun φ => le_of_tendsto' ((hl φ).pow 2) fun j => h j φ⟩

end IGBlueprint.PrintedIV.Tail
