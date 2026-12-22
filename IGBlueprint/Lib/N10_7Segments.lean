import IGBlueprint.Lib.N10_7Count
import IGBlueprint.Lib.N10_7Suffix
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N7_3GeomAux

/-!
# The segments of one pass

Each step of a pass joins one segment to the past.  The trace of the finished arc is the
union of these segments.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N10_7
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3Geometry
  IGBlueprint.Lib.N7_3OnePass

/-- The segment added to the past at step `n`. -/
def segment (p : Pass) (n : ℕ) : Curve := (p.cursor (n + 1)).past.after (p.cursor n).past

/-- Almost every walk with fresh launches keeps the geometric invariant at every step,
launches only generated stages, and terminates. -/
theorem pass_geom {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : ordinary k) (s : Side)
    {prior : Ω → X} (F : Ω → Pass) (hFk : ∀ ω, (F ω).k = k) (hFs : ∀ ω, (F ω).side = s)
    (hfresh : Pass.fresh P k prior F) (hvalid : ∀ᵐ ω ∂P, (F ω).data.valid) :
    ∀ᵐ ω ∂P, (∀ n, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor n)) ∧
      (∀ n, ((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
        (sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)).generated) ∧
      (F ω).terminates := by
  have hend : AEMeasurable (fun ω => (F ω).endHistory) P :=
    (measurable_fst.comp measurable_snd).comp_aemeasurable hfresh.2.1
  have hdone : ∀ n, AEMeasurable (fun ω => ((F ω).cursor n).done) P := fun n => by
    have hm : Measurable fun e : ℕ → Curve × Word × Bool × (Sph → Sph) => (e n).2.2.1 := by
      fun_prop
    exact hm.comp_aemeasurable hend
  have hmain : ∀ n : ℕ, ∀ᵐ ω ∂P,
      (∀ j ≤ n, CursorGeom k s (F ω).data (F ω).field ((F ω).cursor j)) ∧
      (((F ω).cursor n).done = false →
        sepSiteCount s ((F ω).cursor n).w + n ≤ (F ω).data.steps.length) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hvalid] with ω hv
      have h0 : (F ω).cursor 0 = Cursor.beginPass k s (F ω).data (F ω).field := by
        simp [Pass.cursor, hFk ω, hFs ω]
      refine ⟨fun j hj => ?_, fun _ => ?_⟩
      · rw [Nat.eq_zero_of_le_zero hj, h0]
        exact cursorGeom_beginPass hk s hv (F ω).field
      · rw [Nat.add_zero, h0]
        exact sepSiteCount_passWord_le k s (F ω).data
    | succ n ih =>
      have hstep := ae_step_geom_and_count (P := P) (X := X) (prior := prior) hk s F hFk hFs n
        (hfresh.1 n) (ih.mono fun _ hh => hh.1 n le_rfl) (ih.mono fun _ hh => hh.2) (hdone n)
      filter_upwards [ih, hstep] with ω hh hs
      refine ⟨fun j hj => ?_, hs.2.1⟩
      rcases Nat.le_succ_iff.1 hj with hle | rfl
      · exact hh.1 j hle
      · exact hs.1
  have hgen : ∀ n : ℕ, ∀ᵐ ω ∂P, ((F ω).cursor n).done = false → ((F ω).cursor n).w.ready →
      (sampleStage (k, ((F ω).cursor n).w, ((F ω).cursor n).h)).generated := fun n => by
    have hstep := ae_step_geom_and_count (P := P) (X := X) (prior := prior) hk s F hFk hFs n
      (hfresh.1 n) ((hmain n).mono fun _ hh => hh.1 n le_rfl)
      ((hmain n).mono fun _ hh => hh.2) (hdone n)
    exact hstep.mono fun _ hs h1 h2 => (hs.2.2 h1 h2).1
  filter_upwards [ae_all_iff.2 hmain, ae_all_iff.2 hgen] with ω hh hg
  refine ⟨fun n => (hh n).1 n le_rfl, hg, ?_⟩
  by_contra hd
  have := (hh ((F ω).data.steps.length + 1)).2
    (Bool.eq_false_iff.2 fun h => hd ⟨_, h⟩)
  omega

/-- A step of a running walk joins a segment that starts at the end of the past. -/
theorem step_join (p : Pass) {n : ℕ}
    (hg : CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hnd : (p.cursor n).done = false)
    (hgen : (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated) :
    ∃ d : Curve, (p.cursor (n + 1)).past = (p.cursor n).past.join d ∧
      (p.cursor n).past.finish = d.start := by
  have hstep : p.cursor (n + 1) = (p.cursor n).step p.k p.side := by
    unfold Pass.cursor
    rw [Function.iterate_succ_apply']
  have hfin : (p.cursor n).past.finish = (p.cursor n).chart (pt 0) := by
    have h := hg.finish_eq
    rwa [if_neg (by rw [hnd]; decide)] at h
  obtain ⟨_, _, _, hcont, _⟩ := hg.chart_spec hnd
  have key : ∀ X : Curve, X.trace ⊆ closure half → X.start = pt 0 →
      (p.cursor n).past.finish = (X.map (p.cursor n).chart).start := fun X hX h0 => by
    rw [hfin, curve_start_map isClosed_closure.isCompact hcont hX, h0]
  rw [hstep]
  unfold Cursor.step
  rw [if_neg (by rw [hnd]; decide)]
  split
  · next hr =>
    have h := hgen hr
    refine ⟨(sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).path.map (p.cursor n).chart, ?_,
      key _ (path_in_closure_half h) (by rw [N4_3Start.path_start h]; simp [realPt, pt])⟩
    unfold Cursor.activeStep Cursor.complete
    dsimp only
    split <;> rfl
  · unfold Cursor.connect Cursor.complete
    dsimp only
    split
    · refine ⟨_, rfl, ?_⟩
      rw [hfin, alongRay_map_start hcont]
    · refine ⟨_, rfl, key _ (N7_4.linePiece_trace_sub_closure_half _ _) ?_⟩
      rw [N7_4.linePiece_start]; simp [realPt, pt]

/-- The added segment is the one joined, and the trace of the past grows by it. -/
theorem past_step (p : Pass) {n : ℕ}
    (hg : CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hg1 : CursorGeom p.k p.side p.data p.field (p.cursor (n + 1)))
    (hnd : (p.cursor n).done = false)
    (hgen : (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated) :
    (p.cursor (n + 1)).past = (p.cursor n).past.join (segment p n) ∧
      (p.cursor (n + 1)).past.trace = (p.cursor n).past.trace ∪ (segment p n).trace := by
  obtain ⟨d, hd, hm⟩ := step_join p hg hnd hgen
  have hseg : segment p n = d := by
    unfold segment
    rw [hd]
    exact after_join_simple hm hg.piece.simple (hd ▸ hg1.piece.simple)
  rw [hseg, hd]
  exact ⟨rfl, N42_1JoinGeometry.trace_join hm⟩

/-- The past after `N` running steps is the origin and the first `N` segments. -/
theorem past_trace (p : Pass)
    (hg : ∀ n, CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hgen : ∀ n, (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated)
    (N : ℕ) (hN : ∀ n < N, (p.cursor n).done = false) :
    (p.cursor N).past.trace = insert (pt 0) (⋃ n ∈ Iio N, (segment p n).trace) := by
  induction N with
  | zero =>
    have h0 : (p.cursor 0).past = Curve.const (pt 0) := rfl
    have he : (Iio 0 : Set ℕ) = ∅ := by ext; simp
    rw [h0, curve_trace_const, he, biUnion_empty]
    exact (insert_empty_eq _).symm
  | succ N ih =>
    have hnd := hN N (Nat.lt_succ_self N)
    rw [(past_step p (hg N) (hg (N + 1)) hnd (hgen N hnd)).2,
      ih fun n hn => hN n (Nat.lt_succ_of_lt hn)]
    have hI : (Iio (N + 1) : Set ℕ) = insert N (Iio N) := by
      ext m; simp only [mem_Iio, mem_insert_iff]; omega
    rw [hI, biUnion_insert, insert_union, union_comm]

/-- The trace of the finished arc is the origin and the segments before the length. -/
theorem arc_trace (p : Pass)
    (hg : ∀ n, CursorGeom p.k p.side p.data p.field (p.cursor n))
    (hgen : ∀ n, (p.cursor n).done = false → (p.cursor n).w.ready →
      (sampleStage (p.k, (p.cursor n).w, (p.cursor n).h)).generated) :
    p.arc.trace = insert (pt 0) (⋃ n ∈ Iio p.length, (segment p n).trace) :=
  past_trace p hg hgen p.length fun _ hn =>
    Bool.eq_false_iff.2 (Nat.notMem_of_lt_sInf hn)

end IGBlueprint.Lib.N10_7
