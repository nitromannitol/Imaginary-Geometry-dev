import IGBlueprint.Lib.N29_1TestTransport

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The area-Jacobian test readout is a genuine smooth test when the compact
support lies in the inverse-chart image. -/
def transferredTest (V : Window) (G : ℂ → ℂ) {U : Window} (ψ : Test U) : Test V :=
  asTest V ((points V).indicator fun z => ‖deriv G z‖^2*ψ (G z))

theorem transferredTest_spec {U V : Window} {G : ℂ → ℂ}
    (hU : Bornology.IsBounded (points U)) (hd : DifferentiableOn ℂ G (points V))
    (hi : InjOn G (points V)) (hm : MapsTo G (points V) (points U))
    (ψ : Test U) (hs : tsupport (ψ : ℂ → ℝ) ⊆ G '' points V) :
    let φ := transferredTest V G ψ
    (∀ w, φ w = (points V).indicator (fun z => ‖deriv G z‖^2*ψ (G z)) w) ∧
      mass φ = mass ψ ∧
      (∀ (b : ℂ → ℝ), ContinuousOn b (points V) → ∀ H : Fld U,
        pullAdd V G b H φ = H ψ + ∫ w, b w*φ w) ∧
      (∀ a : ℂ → ℝ, ∫ w, a (G w)*φ w = ∫ z, a z*ψ z) ∧
      greenCov (points V) φ φ ≤ greenCov (points U) ψ ψ := by
  intro φ
  obtain ⟨χ,hχ,hM,hP,hI,hV⟩ := transport_old_test hU hd hi hm ψ hs
  have hEq : φ = χ := by
    have he : ∃ ξ : Test V, ∀ w, ξ w = (points V).indicator (fun z => ‖deriv G z‖^2*ψ (G z)) w := ⟨χ,hχ⟩
    ext w
    exact (Classical.epsilon_spec he w).trans (hχ w).symm
  rw [hEq]
  exact ⟨hχ,hM,hP,hI,hV⟩

end IGBlueprint.Lib.N29_1
