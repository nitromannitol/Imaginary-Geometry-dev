import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N37_3MC

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint CurveBorel
attribute [local instance] sphMetric sph_secondCountable CurveMeas.sph_borel

/-- A first visit to a variable physical point is jointly measurable in the
curve and point, by projecting a closed condition over the compact clock. -/
theorem measurable_firstTime_point :
    Measurable (fun z : Curve × Sph => z.1.firstTime {z.2}) := by
  refine measurable_of_Iic fun a => ?_
  let K := {z : RawCurve × Sph | ∃ t : unitInterval, (t : ℝ) ≤ a ∧ z.1 t = z.2}
  let C := {q : (RawCurve × Sph) × unitInterval | (q.2 : ℝ) ≤ a ∧ q.1.1 q.2 = q.1.2}
  have hC : IsClosed C := by
    refine (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).inter ?_
    exact isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst)
  have hK : IsClosed K := by
    have h := isClosedMap_fst_of_compactSpace C hC
    convert h using 1
    ext z
    simp only [K,C,mem_setOf_eq,mem_image,Prod.exists,exists_and_right,exists_eq_right]
  have hrep : Measurable (fun z : Curve × Sph => (z.1.rep,z.2)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd
  have he : (fun z : Curve × Sph => z.1.firstTime {z.2}) ⁻¹' Iic a =
      {z : Curve × Sph | 1 ≤ a} ∪ (fun z : Curve × Sph => (z.1.rep,z.2)) ⁻¹' K := by
    ext z
    exact (N37_3.firstTime_le_iff isClosed_singleton z.1 a).trans (by simp only [K,mem_singleton_iff]; rfl)
  rw [he]
  exact (MeasurableSet.const _).union (hrep hK.measurableSet)

/-- The exact middle record between two observed physical points is measurable. -/
theorem measurable_between_points :
    Measurable (fun z : Curve × Sph × Sph => z.1.between z.2.1 z.2.2) := by
  let R := fun z : Curve × Sph => z.1.firstTime {z.2}
  let A := fun z : Curve × Sph × Sph => (z.1,z.2.1)
  let B := fun z : Curve × Sph × Sph => (z.1,z.2.2)
  have hR : Measurable R := measurable_firstTime_point
  have hA : Measurable A := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hB : Measurable B := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let Q := fun z : Curve × Sph × Sph => (z.1,R (A z),R (B z))
  have hQ : Measurable Q := measurable_fst.prodMk ((hR.comp hA).prodMk (hR.comp hB))
  change Measurable ((fun x : Curve × ℝ × ℝ => x.1.part x.2.1 x.2.2) ∘ Q)
  exact CurveMeas.measurable_part.comp hQ

end IGBlueprint.Lib.N5_3
