import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_ExtendRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem one_family {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : Measure Ω} {L : X → Y} (hl : Measurable L)
    {R S : Ω → Y} (hr : AEMeasurable R P) (ha : P.map R ≪ μ.map L)
    (Q : X → Measure Z) (G : X → Z → Prop) (A B : Ω → X → Z → Prop)
    (hg : ∀ᵐ x ∂μ, IsProbabilityMeasure (Q x) ∧ ∀ᵐ z ∂Q x, G x z)
    (hA : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map fun x => (L x,x)).condKernel (R ω),
      ∀ᵐ z ∂Q x, A ω x z)
    (hB : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map fun x => (L x,x)).condKernel (S ω),
      ∀ᵐ z ∂Q x, B ω x z) :
    ∀ᵐ ω ∂P, R ω = S ω → ∃ x z, L x = R ω ∧ G x z ∧ A ω x z ∧ B ω x z := by
  have hm : Measurable fun x => (L x,x) := hl.prodMk measurable_id
  have : IsProbabilityMeasure (μ.map fun x => (L x,x)) :=
    inferInstance
  filter_upwards [extend_read hl hr ha hg, hA, hB] with ω h1 h2 h3 he
  rw [← he] at h3
  obtain ⟨x, ⟨⟨hx, hq, hG⟩, hxA⟩, hxB⟩ := ((h1.and h2).and h3).exists
  obtain ⟨z, ⟨hzG, hzA⟩, hzB⟩ := ((hG.and hxA).and hxB).exists
  exact ⟨x, z, hx, hzG, hzA, hzB⟩
