import IGBlueprint.Lib.N27_1_ExitWitness
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_FamilyLog

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem FamilyExit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) :
    ∀ᵐ x ∂P, ∀ i, hitsOutside (Passage.ray b.U (z i) (γ x i) k θ) b.U := by
  rw [ae_all_iff]
  intro i
  obtain ⟨h1, h2, h3⟩ := LabelRegular hf i
  filter_upwards [h1, h2, FamilyLog hf] with x hr hc hv
  exact ExitWitness h3 hc hr (hv i)

end IGBlueprint.Lib.N27_1
