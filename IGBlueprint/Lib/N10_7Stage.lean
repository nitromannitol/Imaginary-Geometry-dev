import IGBlueprint.Lib.N10_7WalkTrace

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal Classical

/-! A stochastic piece of the first walk is the image of the path of its stage under the chart of
its step followed by the disk chart. This turns a visit of the piece into a visit of the stage,
which is what the bound for a fresh step consumes. -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry

/-- A running step of a pass which samples a stage adds the image of the path of that stage. -/
theorem stochastic_segment (p : Pass) {n : ℕ}
    (hg : CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hg1 : CursorGeom p.k p.side p.data p.field (p.cursor (n + 1)))
    (hnd : (p.cursor n).done = false) (hr : (p.cursor n).w.ready)
    (hgen : (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated) :
    segment p n =
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.map (p.cursor n).chart := by
  have hstep : p.cursor (n + 1) = (p.cursor n).activeStep p.k := by
    have e : p.cursor (n + 1) = (p.cursor n).step p.k p.side := by
      unfold Pass.cursor
      rw [Function.iterate_succ_apply']
    rw [e]
    unfold Cursor.step
    rw [if_neg (by rw [hnd]; decide), if_pos hr]
  have hfin : (p.cursor n).past.finish = (p.cursor n).chart (pt 0) := by
    have h := hg.finish_eq
    rwa [if_neg (by rw [hnd]; decide)] at h
  obtain ⟨_, _, _, hcont, _⟩ := hg.chart_spec hnd
  set d := (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.map (p.cursor n).chart with hdd
  have hd : (p.cursor (n + 1)).past = (p.cursor n).past.join d := by
    rw [hstep, hdd]
    unfold Cursor.activeStep Cursor.complete
    dsimp only
    split <;> rfl
  have hm : (p.cursor n).past.finish = d.start := by
    rw [hfin, hdd, curve_start_map isClosed_closure.isCompact hcont (path_in_closure_half hgen),
      N4_3Start.path_start hgen]
    simp [realPt, pt]
  unfold segment
  rw [hd]
  exact after_join_simple hm hg.piece.simple (hd ▸ hg1.piece.simple)

/-- Before the length of a pass the walk is running. -/
theorem running_of_lt_length (p : Pass) {n : ℕ} (hn : n < p.length) :
    (p.cursor n).done = false := by
  have h : n ∉ {m | (p.cursor m).done = true} := Nat.notMem_of_lt_sInf hn
  exact Bool.eq_false_iff.2 h

/-- A stochastic piece of the first walk is the image of the path of its stage. -/
theorem stochastic_piece_trace {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) {n : ℕ} (hst : r.stochastic h (false, n)) :
    (r.piece h (false, n)).trace =
      r.disk.chart '' (((r.up h).cursor n).chart '' (r.stage h (false, n)).path.trace) := by
  have hn : n < (r.up h).length := hst.1
  have hr : ((r.up h).cursor n).w.ready := hst.2
  have hnd := running_of_lt_length (r.up h) hn
  have hgen := hf.up_gen n hnd hr
  have hc : ContinuousOn r.disk.chart (closure half) :=
    N8_2Pocket.continuousOn_incident hM r.s
  have harc : (r.up h).arc.trace ⊆ closure half := hf.up_good.2.1.2.2
  have hsub : (segment (r.up h) n).trace ⊆ closure half :=
    (segment_trace_subset (r.up h) hf.up_geom hf.up_gen hn).trans harc
  have hpiece : (r.piece h (false, n)).trace = r.disk.chart '' (segment (r.up h) n).trace := by
    show ((segment (r.up h) n).map r.disk.chart).trace = _
    exact curve_trace_map isClosed_closure.isCompact hc hsub
  obtain ⟨_, _, _, hcont, _⟩ := (hf.up_geom n).chart_spec hnd
  rw [hpiece, stochastic_segment (r.up h) (hf.up_geom n) (hf.up_geom (n + 1)) hnd hr hgen,
    curve_trace_map isClosed_closure.isCompact hcont (path_in_closure_half hgen)]
  rfl

/-- A stochastic piece of the first walk meets a set exactly when the path of its stage meets the
preimage of that set. -/
theorem stochastic_meets_iff {r : SideRun} {h : HField} (hM : Middle r.M)
    (hf : WalkFacts r h) {n : ℕ} (hst : r.stochastic h (false, n)) (U : Set Sph) :
    ¬ Disjoint (r.piece h (false, n)).trace U ↔
      ∃ z ∈ (r.stage h (false, n)).path.trace,
        r.disk.chart (((r.up h).cursor n).chart z) ∈ U := by
  rw [stochastic_piece_trace hM hf hst, not_disjoint_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hU⟩
    exact ⟨z, hz, hU⟩
  · rintro ⟨z, hz, hU⟩
    exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hU⟩

end IGBlueprint.Lib.N10_7
