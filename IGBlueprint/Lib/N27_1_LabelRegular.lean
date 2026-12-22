import IGBlueprint.Lib.N27_1_OneLabel
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.RMkGiven

/-! 27.1: regularity of the rays of one label. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem LabelRegular {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) (i : ℕ) :
    (∀ᵐ x ∂P, ∀ m, γ x i m ∈ N20_0.planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0)) ∧
    (∀ᵐ x ∂P, Ray.consistent (exhauster (around b.U (z i))) (γ x i)) ∧
    Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) := by

  obtain ⟨h1, h2, h3⟩ := ordinaryFamily_ray_regularity (OneLabel hf i) n22_1_hyp
  exact ⟨h1.mono fun x hx m => hx 0 m, h2.mono fun x hx => hx 0, h3 0⟩

end IGBlueprint.Lib.N27_1
