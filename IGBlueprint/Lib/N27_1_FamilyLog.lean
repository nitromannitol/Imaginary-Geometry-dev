import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_FamilyStages
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ClockLog

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem FamilyLog {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) :
    ∀ᵐ x ∂P, ∀ i, regularLog (around b.U (z i)) (γ x i) := by
  rw [ae_all_iff]
  intro i
  obtain ⟨h1, h2, h3⟩ := LabelRegular hf i
  filter_upwards [h1, h2, FamilyStages hf i] with x hr hc hs
  exact ClockLog (StageOrder h3 hc hr) h3 hs

end IGBlueprint.Lib.N27_1
