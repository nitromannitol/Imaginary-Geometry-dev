import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N6_3StripMiss
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 6.3: the measurable merger event

IG.tex 2398-2407. On the merger event the second line `B` (recentred curve `C`, root `y`)
misses the strip around `I`, the first line ends at the target, and `B` reaches the trace of the
first line before its own end:

`mergeEvent M y e = {(c, C) | (∃ n, C ∈ MissS (Strip (-M-y) (-e) (rad n))) ∧ c.finish = pole ∧
  (C.map (translate y)).firstTime c.trace < 1}`.

* `measurableSet_mergeEvent`: it is measurable (first hitting times are measurable,
  `N5_2.measurable_pair_firstTime`).
* `firstTime_le`: a hitting time bounds the first hitting time.
* `not_noMeeting_of_firstTime`: a simple curve ending at the target that reaches the trace of
  another curve before its end meets it at a finite point.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3MeetEvent
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3 IGBlueprint.Lib.N6_3Interval

attribute [local instance] PathMeasurable.sph_borel

/-- **The merger event** of the recentred second line. -/
def mergeEvent (M y e : ℝ) : Set (Curve × Curve) :=
  {p | (∃ n : ℕ, p.2 ∈ MissS (Strip (-M - y) (-e) (rad n))) ∧ p.1.finish = pole ∧
    (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1}

theorem measurableSet_merge_miss (M y e : ℝ) :
    MeasurableSet {p : Curve × Curve | ∃ n : ℕ, p.2 ∈ MissS (Strip (-M - y) (-e) (rad n))} := by
  have e1 : {p : Curve × Curve | ∃ n : ℕ, p.2 ∈ MissS (Strip (-M - y) (-e) (rad n))} =
      ⋃ n : ℕ, Prod.snd ⁻¹' MissS (Strip (-M - y) (-e) (rad n)) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
  rw [e1]
  exact MeasurableSet.iUnion fun n =>
    measurable_snd (N6_3StripMiss.measurableSet_missS_strip _ _ _)

theorem measurableSet_merge_finish : MeasurableSet {p : Curve × Curve | p.1.finish = pole} :=
  measurable_fst (N1_1.measurable_run 1 (measurableSet_singleton pole))

theorem measurableSet_merge_time (y : ℝ) :
    MeasurableSet {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1} := by
  have hS : MeasurableSet {q : Curve × Curve | q.1.firstTime q.2.trace < 1} :=
    measurableSet_lt N5_2.measurable_pair_firstTime measurable_const
  have hmap : Measurable fun C : Curve => C.map (translate (y : ℂ)) :=
    (N17_2Chart.continuous_mapCurve (N5_2.continuous_translate _)).measurable
  have hpair : Measurable fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1) :=
    (hmap.comp measurable_snd).prodMk measurable_fst
  have e : {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1} =
      (fun p : Curve × Curve => (p.2.map (translate (y : ℂ)), p.1)) ⁻¹'
        {q : Curve × Curve | q.1.firstTime q.2.trace < 1} := by
    ext p
    first
      | exact Iff.rfl
      | simp only [Set.mem_setOf_eq, Set.mem_preimage]
  rw [e]
  exact hS.preimage hpair

theorem mergeEvent_eq (M y e : ℝ) : mergeEvent M y e =
    {p : Curve × Curve | ∃ n : ℕ, p.2 ∈ MissS (Strip (-M - y) (-e) (rad n))} ∩
      ({p : Curve × Curve | p.1.finish = pole} ∩
        {p : Curve × Curve | (p.2.map (translate (y : ℂ))).firstTime p.1.trace < 1}) := by
  ext p
  simp only [mergeEvent, Set.mem_setOf_eq, Set.mem_inter_iff]

theorem measurableSet_mergeEvent (M y e : ℝ) : MeasurableSet (mergeEvent M y e) := by
  rw [mergeEvent_eq]
  exact (measurableSet_merge_miss M y e).inter
    (measurableSet_merge_finish.inter (measurableSet_merge_time y))

/-- A hitting time bounds the first hitting time. -/
theorem firstTime_le {c : Curve} {K : Set Sph} {t : ℝ} (ht : t ∈ unitInterval) (hK : c.run t ∈ K) :
    c.firstTime K ≤ t := by
  refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, hK⟩)
  rintro s (rfl | hs)
  · exact zero_le_one
  · exact hs.1.1

/-- The first hitting time of a closed set, when below `1`, is a hitting time. -/
theorem run_firstTime_mem {c : Curve} {K : Set Sph} (hK : IsClosed K) (h : c.firstTime K < 1) :
    c.firstTime K ∈ unitInterval ∧ c.run (c.firstTime K) ∈ K := by
  set S : Set ℝ := {t ∈ unitInterval | c.run t ∈ K} with hS
  have hne : S.Nonempty := by
    by_contra hS0
    rw [Set.not_nonempty_iff_eq_empty] at hS0
    have : c.firstTime K = 1 := by
      show sInf (insert 1 S) = 1
      rw [hS0, insert_empty_eq, csInf_singleton]
    exact absurd this h.ne
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hSc : IsClosed S :=
    (N17_2Window.continuous_run c).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hK
  have hmem := hSc.csInf_mem hne hbdd
  have he : c.firstTime K = sInf S := by
    show sInf (insert 1 S) = sInf S
    rw [csInf_insert hbdd hne]
    exact inf_eq_right.2 hmem.1.2
  rw [he]
  exact hmem

/-- **Reaching another trace before the end gives a finite meeting.** -/
theorem not_noMeeting_of_firstTime {c C : Curve} (hC : C.Simple) (hfin : C.finish = pole)
    (h : C.firstTime c.trace < 1) : ¬ NoMeeting c C := by
  obtain ⟨hτ, hmem⟩ := run_firstTime_mem (N4_1.isCompact_trace c).isClosed h
  set τ := C.firstTime c.trace
  have hne : C.run τ ≠ pole := by
    intro hp
    have h1 : τ = 1 := hC hτ ⟨zero_le_one, le_rfl⟩ (hp.trans hfin.symm)
    exact absurd h1 h.ne
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
  intro hdis
  have hzc : z ∈ c.finiteTrace := by
    show pt z ∈ c.trace
    rw [show pt z = C.run τ from hz]
    exact hmem
  have hzC : z ∈ C.finiteTrace := by
    show pt z ∈ C.trace
    rw [show pt z = C.run τ from hz]
    exact ⟨τ, hτ, rfl⟩
  exact Set.disjoint_left.1 hdis hzc hzC

end IGBlueprint.Lib.N6_3MeetEvent
