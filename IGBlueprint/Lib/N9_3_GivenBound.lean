import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N7_3OnePass

/-! 9.3/21. Disintegration bound for a joint event. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem GivenBound {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hg : Given P F G K) {A : Set (X × Y)} (ha : MeasurableSet A) {b : ℝ≥0∞}
    (hb : ∀ᵐ ω ∂P, K (F ω) {y | (F ω,y) ∈ A} ≤ b) :
    P {ω | (F ω,G ω) ∈ A} ≤ b * P univ := by
  have hpair : AEMeasurable (fun ω => (F ω, G ω)) P := hg.1.prodMk hg.2.1
  have hS : NullMeasurableSet {ω | (F ω, G ω) ∈ A} P := hpair.nullMeasurable ha
  rw [← N7_3OnePass.lintegral_indicator_one_of_nullMeasurableSet hS]
  have e : ({ω | (F ω, G ω) ∈ A}).indicator (1 : Ω → ℝ≥0∞)
      = fun ω => A.indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω) := rfl
  rw [e, N7_3OnePass.lintegral_comp_of_given hg (f := A.indicator 1)
    (measurable_one.indicator ha)]
  refine (lintegral_mono_ae (g := fun _ => b) ?_).trans_eq (lintegral_const b)
  filter_upwards [hb] with ω hω
  have hsec : MeasurableSet {y | (F ω, y) ∈ A} :=
    ha.preimage (measurable_const.prodMk measurable_id)
  have e2 : (fun y => A.indicator (1 : X × Y → ℝ≥0∞) (F ω, y))
      = {y | (F ω, y) ∈ A}.indicator 1 := rfl
  rw [e2, lintegral_indicator_one hsec]
  exact hω

end IGBlueprint.Lib.N9_3
