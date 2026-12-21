import IGBlueprint.Lib.N24_3AugmentedStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib.RMk

/-- The retained radial history reads the strict events at all
rational cuts. The usual-augmented experiment handles equality
at a random source clock. -/
def StrictRadialRecordStop (P : Measure Radial) (τ : Radial→ℝ≥0) : Prop :=
  Measurable τ ∧ ∀ q : ℚ≥0,Known P (observed (fun r=>r.past (q:ℝ≥0))) {r|τ r<(q:ℝ≥0)}

theorem strictRadialRecordStop_augmented {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω→Radial}
    (hXm : Measurable X) (hXa : Adapted F (fun t ω=>(X ω).past t))
    {τ : Radial→ℝ≥0} (hτ : StrictRadialRecordStop (P.map X) τ) :
    IsStoppingTime (usualAugmentation (hullFilt F P) P) (fun ω=>(τ (X ω):WithTop ℝ≥0)) := by
  apply strict_rational_stop_augmented (hτ.1.comp hXm)
  intro q
  obtain ⟨A,hA,hAe⟩ := hτ.2 q
  obtain ⟨S,hS,rfl⟩ := hA
  exact ⟨(fun ω=>(X ω).past (q:ℝ≥0)) ⁻¹' S,hXa _ hS,ae_of_ae_map hXm.aemeasurable hAe⟩

end IGBlueprint.Lib.N24_3
