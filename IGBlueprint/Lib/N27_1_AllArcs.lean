import IGBlueprint.Lib.N27_1_FamilyLog
import IGBlueprint.Lib.N27_1_ArcSample

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem AllArcs {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) :
    ∀ᵐ x ∂P, ∀ i, liveSample (Passage.ray b.U (z i) (γ x i) k θ) (z i) := by
  filter_upwards [FamilyLog hf] with x hx i
  exact (ArcSample (hx i) k θ).1

end IGBlueprint.Lib.N27_1
