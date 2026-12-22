import IGBlueprint.CommonGate
import IGBlueprint.Lib.N17_2Root

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem extend_read {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {P : Measure Ω}
    {L : X → Y} (hl : Measurable L) {R : Ω → Y} (hr : AEMeasurable R P)
    (ha : P.map R ≪ μ.map L) {G : X → Prop} (hg : ∀ᵐ x ∂μ, G x) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map fun x => (L x,x)).condKernel (R ω), L x = R ω ∧ G x := by
  have hN : μ (toMeasurable μ {x | ¬ G x}) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hg
  have h := N17_2Root.ae_condKernel μ L hl (measurableSet_toMeasurable μ {x | ¬ G x}).compl
    (by rwa [compl_compl])
  refine (ae_of_ae_map hr (ha.ae_le h)).mono fun ω hω => hω.mono fun x hx => ⟨hx.1, ?_⟩
  by_contra hG
  exact hx.2 (subset_toMeasurable μ _ hG)
