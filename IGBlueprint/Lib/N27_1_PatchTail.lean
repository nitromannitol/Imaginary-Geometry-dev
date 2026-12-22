import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N25_1Locality

/-! 27.1: countably many patch identities hold on one common event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric


theorem PatchTail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Type} {z : Ω → Z} {p : Ω → ℕ → ℝ≥0∞}
    {D : ℕ → ℕ → Set Z} {g : ℕ → ℕ → Z → ℝ≥0∞}
    (hp : ∀ n l, ∀ᵐ ω ∂P, z ω ∈ D n l → p ω n = g n l (z ω))
    {E : Set Ω} {v : Ω → ℕ → ℝ≥0∞}
    (he : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop,
      ∃ l, z ω ∈ D n l ∧ g n l (z ω) = v ω n) :
    ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ n in atTop, p ω n = v ω n := by
  have hp' : ∀ᵐ ω ∂P, ∀ n l, z ω ∈ D n l → p ω n = g n l (z ω) :=
    ae_all_iff.2 fun n => ae_all_iff.2 (hp n)
  filter_upwards [hp', he] with ω h1 h2 hE
  filter_upwards [h2 hE] with n hn
  obtain ⟨l, hl, e⟩ := hn
  exact (h1 n l hl).trans e

end IGBlueprint.Lib.N27_1
