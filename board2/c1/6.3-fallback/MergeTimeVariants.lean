import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N6_3StripMiss
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.PathMeasurable

/-! C1 board-only fallback variants of `N6_3MeetEvent.measurableSet_merge_time` (same statement). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace C1MergeTimeAlt
open IGBlueprint IGBlueprint.Lib
attribute [local instance] PathMeasurable.sph_borel

theorem variantA (y : ℝ) :
    MeasurableSet {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1} := by
  have hmap : Measurable fun C : Curve => C.map (translate (y : ℂ)) :=
    N61_1.measurable_cmap (N5_2.continuous_translate _)
  have hpair : Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1) :=
    (hmap.comp measurable_snd).prodMk measurable_fst
  exact (measurableSet_lt N5_2.measurable_pair_firstTime measurable_const).preimage hpair

theorem variantB (y : ℝ) :
    MeasurableSet {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1} := by
  have hmap : Measurable fun C : Curve => C.map (translate (y : ℂ)) :=
    N61_1.measurable_cmap (N5_2.continuous_translate _)
  have hpair : Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1) :=
    (hmap.comp measurable_snd).prodMk measurable_fst
  have hg : Measurable fun p : Curve × Curve =>
      (p.2.map (translate (y : ℂ))).firstTime p.1.trace :=
    N5_2.measurable_pair_firstTime.comp hpair
  exact measurableSet_lt hg measurable_const

end C1MergeTimeAlt
