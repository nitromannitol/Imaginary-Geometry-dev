import IGBlueprint.Lib.N27_4_ReadByCut
import IGBlueprint.Lib.N27_4_SlotDefs

/-! The event of a late contact is measurable (Node 27.4, card 105). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem measurable_lateContact {G : Set HField} (hG : MeasurableSet G)
    {a b : HField → Curve} (ha : Measurable a) (hb : Measurable b)
    {B : HField → Stage} (hB : Measurable B) (hc : ∀ x ∈ G, Continuous (B x).η)
    (s : ℝ≥0) {T : HField → ℝ} (ht : Measurable T) :
    MeasurableSet (lateContact G a b B s T) := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI := PathMeasurable.sph_borel
  have h1 : Measurable fun x => (a x).run (T x) := by
    have hu : Measurable (Function.uncurry fun (t : ℝ) (c : Curve) => c.run t) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun c => N17_2Window.continuous_run c) (fun t => N1_1.measurable_run t)
    exact hu.comp (ht.prodMk ha)
  have h2 : MeasurableSet {x | (a x).run (T x) ∈ (b x).trace} :=
    (measurable_id.prodMk hb) (N15_3.measurableSet_mem_trace h1)
  have h3 := measurable_mem_track_on hG hB hc (N1_1.measurable_value.comp h1) s
  have h4 : lateContact G a b B s T =
      (G ∩ (T ⁻¹' Ioo (0 : ℝ) 1 ∩ {x | (a x).run (T x) ∈ (b x).trace})) \
        {x | x ∈ G ∧ value ((a x).run (T x)) ∈ (B x).track s} := by
    ext x
    constructor
    · rintro ⟨g1, g2, g3, g4⟩
      exact ⟨⟨g1, g2, g3⟩, fun h => g4 h.2⟩
    · rintro ⟨⟨g1, g2, g3⟩, g4⟩
      exact ⟨g1, g2, g3, fun h => g4 ⟨g1, h⟩⟩
  rw [h4]
  exact (hG.inter ((ht measurableSet_Ioo).inter h2)).diff h3

end IGBlueprint.Lib.N27_4
