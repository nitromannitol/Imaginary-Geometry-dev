import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_3RecordRead
import IGBlueprint.Lib.N15_3Up

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N5_2
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The first time of one observed curve on the trace of another is
Borel, with the usual sentinel at time one. -/
theorem measurable_pair_firstTime : Measurable fun p : Curve×Curve=>p.1.firstTime p.2.trace := by
  apply measurable_of_Iic
  intro a
  change MeasurableSet {p : Curve×Curve | p.1.firstTime p.2.trace∈Iic a}
  by_cases h1 : 1≤a
  · have he : {p : Curve×Curve | p.1.firstTime p.2.trace∈Iic a}=univ := by
      ext p; simp only [mem_setOf_eq,mem_Iic,mem_univ,iff_true]
      exact (N4_1.firstTime_mem p.1 p.2.trace).2.trans h1
    rw [he]
    exact MeasurableSet.univ
  by_cases h0 : a<0
  · have he : {p : Curve×Curve | p.1.firstTime p.2.trace∈Iic a}=∅ := by
      ext p; simp only [mem_setOf_eq,mem_Iic,mem_empty_iff_false,iff_false]
      exact fun h=>h0.not_ge ((N4_1.firstTime_mem p.1 p.2.trace).1.trans h)
    rw [he]
    exact MeasurableSet.empty
  let K := {p : RawCurve × RawCurve | ∃ t : unitInterval, ∃ s : unitInterval,
    (t:ℝ)≤a ∧ p.1 t=p.2 s}
  let E := {p : (RawCurve × RawCurve) × (unitInterval × unitInterval) |
    (p.2.1:ℝ)≤a ∧ p.1.1 p.2.1=p.1.2 p.2.2}
  have hE : IsClosed E := by
    refine (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const).inter ?_
    exact isClosed_eq
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hK : IsClosed K := by
    have h := isClosedMap_fst_of_compactSpace E hE
    convert h using 1
    ext z
    simp only [K,E,mem_setOf_eq,mem_image,Prod.exists,exists_and_right,exists_eq_right]
  have hrep : Measurable (fun p : Curve×Curve=>(p.1.rep,p.2.rep)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)
  have he : {p : Curve×Curve | p.1.firstTime p.2.trace∈Iic a} =
      (fun p : Curve×Curve=>(p.1.rep,p.2.rep)) ⁻¹' K := by
    ext p
    rw [mem_setOf_eq,mem_Iic,N37_3.firstTime_le_iff (N37_3.isCompact_trace p.2).isClosed,
      or_iff_right h1,mem_preimage,mem_setOf_eq]
    rw [N7_1C.trace_eq_range]
    constructor
    · rintro ⟨t,ht,s,he⟩
      exact ⟨t,s,ht,he.symm⟩
    · rintro ⟨t,s,ht,he⟩
      exact ⟨t,ht,s,he.symm⟩
  rw [he]
  exact hrep hK.measurableSet

/-- Joint evaluation follows from the measurable directed cut and its
terminal point. -/
theorem measurable_run_pair : Measurable fun p : Curve×ℝ=>p.1.run p.2 := by
  have hm : Measurable fun p : Curve×ℝ=>p.1.part 0 p.2 := CurveMeas.measurable_part.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have he : (fun p : Curve×ℝ=>p.1.run p.2)=fun p=>(p.1.part 0 p.2).run 1 := by
    funext p
    exact (N1_1J.part_finish p.1 0 p.2).symm
  rw [he]
  exact (N1_1.measurable_run 1).comp hm

def pairFirstPoint (p : Curve×Curve) : Sph := p.1.run (p.1.firstTime p.2.trace)

theorem measurable_pairFirstPoint : Measurable pairFirstPoint :=
  measurable_run_pair.comp (measurable_fst.prodMk measurable_pair_firstTime)

end IGBlueprint.Lib.N5_2
