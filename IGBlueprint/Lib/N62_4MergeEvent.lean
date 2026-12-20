import IGBlueprint.Lib.N5_3RecordRead
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N62_4TailEquality

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory Topology
namespace IGBlueprint.Lib.N62_4

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- The probe terminal record between the observed holder point and the
pole is jointly Borel. For a simple probe reaching the pole, this is its
actual terminal suffix at the uniquely determined first visit. -/
theorem measurable_probeTail (q : ℝ) :
    Measurable (fun p : Curve × Curve => p.2.between (p.1.run q) pole) := by
  have hQ : Measurable (fun p : Curve × Curve => p.1.run q) :=
    (N1_1.measurable_run q).comp measurable_fst
  let P : Curve × Curve → Curve × Sph × Sph := fun p => (p.2,p.1.run q,pole)
  have hP : Measurable P :=
    measurable_snd.prodMk (hQ.prodMk (measurable_const (a := pole)))
  change Measurable ((fun z : Curve × Sph × Sph => z.1.between z.2.1 z.2.2) ∘ P)
  exact N5_3.measurable_between_points.comp hP

/-- A shared suffix is tested at a rational holder clock by the exact
probe record from that physical point to the common target. -/
def mergeAt (q : ℚ) (c d : Curve) : Prop :=
  (q : ℝ) ∈ Ioo 0 1 ∧ d.finish=pole ∧ c.run q≠d.start ∧
    c.part q 1 = d.between (c.run q) pole

theorem measurableSet_mergeAt (q : ℚ) :
    MeasurableSet {p : Curve × Curve | mergeAt q p.1 p.2} := by
  have hQ : Measurable (fun p : Curve × Curve => p.1.run (q:ℝ)) :=
    (N1_1.measurable_run (q:ℝ)).comp measurable_fst
  have hS : Measurable (fun p : Curve × Curve => p.2.start) :=
    N4_3Start.continuous_start.measurable.comp measurable_snd
  have hA : Measurable (fun p : Curve × Curve => p.1.part q 1) :=
    CurveMeas.measurable_part.comp (measurable_fst.prodMk (measurable_const (a := ((q:ℝ),(1:ℝ)))))
  have hB := measurable_probeTail (q:ℝ)
  exact (MeasurableSet.const _).inter ((N15_3.measurableSet_finish_pole.preimage measurable_snd).inter
    ((measurableSet_eq_fun hQ hS).compl.inter (measurableSet_eq_fun hA hB)))

/-- This event permits any sufficiently late rational clock and so is
Borel without a measurable choice of a geometric witness. -/
def mergesAfter (T : ℝ) (c d : Curve) := ∃ q : ℚ, T < (q:ℝ) ∧ mergeAt q c d

theorem measurableSet_mergesAfter (T : ℝ) :
    MeasurableSet {p : Curve × Curve | mergesAfter T p.1 p.2} := by
  have he : {p : Curve × Curve | mergesAfter T p.1 p.2} =
      ⋃ q : ℚ, {p : Curve × Curve | T < (q:ℝ) ∧ mergeAt q p.1 p.2} := by
    ext p
    simp [mergesAfter]
  rw [he]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (measurableSet_mergeAt q)

end IGBlueprint.Lib.N62_4
