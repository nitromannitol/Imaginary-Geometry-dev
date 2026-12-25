import MoT.S03A9AE

/-!
# A9a.

Proof (shorter than the text, no recursion for the tail): two disjoint disks in the central half carry two independent copies of the field, up
to an independent harmonic function (part B, `harm_sup`); so the mass `X` is at least `A max(X₁, X₂)`, and part A gives all negative moments
at once from `X > 0`. Area: part D. Length: part E.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A9A

/-- **A9a** (05-field 394-416): all negative moments of the central mass of a cell. -/
theorem central_mass : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : 0 < p) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    (∀ (z : ℂ) (r : ℝ) (Z : Ω → Fld (MoT.Anc.ballW z r)), 0 < r → GFF P Z (fun _ => 0) →
      ∫⁻ ω, qArea γ (Z ω) (Metric.ball z (r / 2)) ^ (-p) ∂P < ⊤) ∧
    ∀ (x r : ℝ) (Z : Ω → Fld (MoT.Anc.ballW x r)), 0 < r → GFF P Z (fun _ => 0) →
      ∫⁻ ω, MoT.Anc.edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (MoT.Anc.halfBallW x r) (Z ω)) (Ioo (x - r / 2) (x + r / 2)) ^ (-p) ∂P < ⊤ := by
  intro γ hγ p hp Ω _ P
  exact ⟨fun _ _ _ hr hZ => area_neg hγ hp hr hZ, fun _ _ _ hr hZ => edge_neg hγ hp hr hZ⟩

end MoT.S03A9A
