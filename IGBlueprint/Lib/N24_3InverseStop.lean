import IGBlueprint.Lib.N24_3ClockStop
import IGBlueprint.Lib.N24_3StrictRecordCore

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The inverse of an actual strictly increasing capacity clock sends every
target record stop to a strict source record stop. The comparison hypothesis
is the order equivalence for the inverse, including the linear continuation
of the clock after the terminal cut. -/
theorem strict_inverse_clock_stop {P : Measure PlaneRay} {T : PlaneRay→PlaneRay}
    (hT : Measurable T) {τ σ : PlaneRay→ℝ}
    (hτ : RecordStop (P.map T) PlaneRay.absolute τ)
    {θ : ℝ→PlaneRay→ℝ} (hθm : ∀ s,AEMeasurable (θ s) P)
    (hCompare : ∀ s,∀ᵐ e∂P,σ e<s↔τ (T e)<θ s e)
    (hRead : ∀ s,∃ C : PlaneRay→ℝ,Measurable C ∧
      (∀ᵐ e∂P,θ s e=C (e.absolute s)) ∧
      ∀ q : ℚ,∃ D : PlaneRay→PlaneRay,Measurable D ∧
        ∀ᵐ e∂P,(q:ℝ)≤θ s e→(T e).absolute q=D (e.absolute s)) :
    StrictPlaneRecordStop P PlaneRay.absolute σ := by
  have hτm := hτ.1.comp_measurable hT
  have hNull : NullMeasurable σ P := by
    change Measurable (fun e : NullMeasurableSpace PlaneRay P=>σ e)
    apply measurable_of_Iio
    intro s
    change NullMeasurableSet {e : PlaneRay|σ e<s} P
    exact (nullMeasurableSet_lt hτm (hθm s)).congr ((hCompare s).mono fun _ h=>propext h.symm)
  refine ⟨hNull.aemeasurable,?_⟩
  intro s
  obtain ⟨C,hC,hθ,hD⟩ := hRead s
  exact known_congr (strict_clock_stop_known hT hτ hC hθ hD) (hCompare s)

end IGBlueprint.Lib.N24_3
