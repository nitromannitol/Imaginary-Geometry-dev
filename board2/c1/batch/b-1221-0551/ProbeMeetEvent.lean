import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N6_3StripMiss
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.PathMeasurable

/-! C1 diagnostic probe for the N6_3MeetEvent whnf timeout: each step separately. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace C1Probe
open IGBlueprint IGBlueprint.Lib
attribute [local instance] PathMeasurable.sph_borel

set_option maxHeartbeats 200000 in
theorem p1_map_chart (y : ℝ) : Measurable fun C : Curve => C.map (translate (y : ℂ)) :=
  (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate _)).measurable

set_option maxHeartbeats 200000 in
theorem p2_map_cmap (y : ℝ) : Measurable fun C : Curve => C.map (translate (y : ℂ)) :=
  N61_1.measurable_cmap (N5_2.continuous_translate _)

set_option maxHeartbeats 200000 in
theorem p3_snd : Measurable (Prod.snd : Curve × Curve → Curve) := measurable_snd

set_option maxHeartbeats 200000 in
theorem p4_pair (y : ℝ) (hmap : Measurable fun C : Curve => C.map (translate (y : ℂ))) :
    Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1) :=
  (hmap.comp measurable_snd).prodMk measurable_fst

set_option maxHeartbeats 200000 in
theorem p5_pair_time : Measurable fun p : Curve × Curve => p.1.firstTime p.2.trace :=
  N5_2.measurable_pair_firstTime

set_option maxHeartbeats 200000 in
theorem p6_lt : MeasurableSet {q : Curve × Curve | q.1.firstTime q.2.trace < 1} :=
  measurableSet_lt N5_2.measurable_pair_firstTime measurable_const

set_option maxHeartbeats 200000 in
theorem p7_comp (y : ℝ)
    (hpair : Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1)) :
    Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ))).firstTime p.1.trace :=
  N5_2.measurable_pair_firstTime.comp hpair

set_option maxHeartbeats 200000 in
theorem p8_preimage (y : ℝ)
    (hpair : Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1))
    (hS : MeasurableSet {q : Curve × Curve | q.1.firstTime q.2.trace < 1}) :
    MeasurableSet ((fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1)) ⁻¹'
      {q : Curve × Curve | q.1.firstTime q.2.trace < 1}) :=
  hS.preimage hpair

set_option maxHeartbeats 200000 in
theorem p9_seteq (y : ℝ) :
    {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1} =
      (fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1)) ⁻¹'
        {q : Curve × Curve | q.1.firstTime q.2.trace < 1} := by
  ext p
  exact Iff.rfl

set_option maxHeartbeats 200000 in
theorem p10_statement (y : ℝ) :
    MeasurableSet {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1} := by
  rw [p9_seteq]
  exact p8_preimage y (p4_pair y (p1_map_chart y)) p6_lt

end C1Probe
