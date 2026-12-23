import IGBlueprint.Lib.N40_1FinStage
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N42_1FinVisit

/-!
# Node 40.1: the trace of a run

The past of a state is a join of charted strands. The trace of one more strand lies in the closure of the
tips after cuts at a dense sequence of constant times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin
open TopologicalSpace (denseSeq denseRange_denseSeq)

variable {w : Word} {a : Stage}

/-! ### One strand -/

/-- The points of the strand before its lifetime. -/
def bf (a : Stage) : Set Sph := {z | ∃ s : ℝ≥0, (s : ℝ≥0∞) < a.life ∧ z = pt (a.η s)}

/-- The interior points at the times of the dense sequence. -/
def bq (a : Stage) : Set Sph :=
  {z | ∃ m : ℕ, 0 < denseSeq ℝ≥0 m ∧ ((denseSeq ℝ≥0 m : ℝ≥0) : ℝ≥0∞) < a.life ∧
    a.η (denseSeq ℝ≥0 m) ∈ IGBlueprint.H ∧ z = pt (a.η (denseSeq ℝ≥0 m))}

/-- A piece of the strand from its start. -/
structure Pc (a : Stage) (e : Curve) : Prop where
  start : e.start = pt 0
  hf : e.trace ⊆ closure half
  cl : e.trace ⊆ closure (bf a)

theorem pt_half (h : Reg w a) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ a.life) : pt (a.η s) ∈ closure half :=
  N14_1.mem_closure_half_of_im (h.gen.2.1 s hs)

theorem bf_half (h : Reg w a) : bf a ⊆ closure half := by
  rintro _ ⟨s, hs, rfl⟩
  exact pt_half h hs.le

theorem mem_cl_bf (h : Reg w a) (hp : 0 < a.life) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ a.life) :
    pt (a.η s) ∈ closure (bf a) := by
  rcases hs.lt_or_eq with h1 | h1
  · exact subset_closure ⟨s, h1, rfl⟩
  · have h2 : 0 < s := by rw [← h1] at hp; exact_mod_cast hp
    have h3 : s ∈ closure (Iio s) := by rw [closure_Iio' (a := s) ⟨0, h2⟩]; exact self_mem_Iic
    have h4 := image_closure_subset_closure_image
      (f := fun t => pt (a.η t)) (OnePoint.continuous_coe.comp h.cont) (mem_image_of_mem _ h3)
    refine closure_mono ?_ h4
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, by rw [← h1]; exact ENNReal.coe_lt_coe.2 ht, rfl⟩

theorem Pc.seg (h : Reg w a) (hp : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    Pc a (a.segment t) := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  have h1 : ∀ z ∈ (a.segment t).trace, ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ a.life ∧ z = pt (a.η s) := by
    rw [hR, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    refine ⟨_, le_trans (ENNReal.coe_le_coe.2 ?_) ht, hRu u⟩
    exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2)
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hR, N4_3Rep.start_ofRaw, hRu]
    simp [N4_1.eta_zero h.gen]
  · obtain ⟨s, hs, rfl⟩ := h1 z hz
    exact pt_half h hs
  · obtain ⟨s, hs, rfl⟩ := h1 z hz
    exact mem_cl_bf h hp hs

theorem seg_finish (h : Reg w a) (t : ℝ≥0) : (a.segment t).finish = pt (a.η t) := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  rw [hR, N4_3Rep.finish_ofRaw, hRu]
  simp

theorem Pc.whole (h : Reg w a) (hl : a.life = ⊤) : Pc a a.path := by
  have h2 : pole ∈ closure (bf a) := mem_closure_of_tendsto (h.gen.2.2.2 hl)
    (Eventually.of_forall fun s => ⟨s, by rw [hl]; exact ENNReal.coe_lt_top, rfl⟩)
  have h1 : a.path.trace ⊆ closure (bf a) := by
    rw [N9_2Path.trace_path h.gen]
    rintro _ ⟨u, -, rfl⟩
    unfold Stage.fromTime
    by_cases hu : u < 1
    · rw [ite_eq_left hu]
      exact subset_closure ⟨_, by rw [hl]; exact ENNReal.coe_lt_top, rfl⟩
    · rw [ite_eq_right hu]
      unfold Stage.endPoint
      rw [ite_eq_left hl]
      exact h2
  exact ⟨N4_3Start.path_start h.gen, h1.trans (closure_minimal (bf_half h) isClosed_closure), h1⟩

/-- **Interior points at the times of the dense sequence are dense in the strand.** -/
theorem bf_cl (h : Reg w a) : bf a ⊆ closure (bq a) := by
  rintro _ ⟨s, hs, rfl⟩
  have h1 := N4_6LiftDense.mem_closure_interior_times h.gen h.fr.1 h.zero hs
  have hO : IsOpen {u : ℝ≥0 | a.η u ∈ IGBlueprint.H ∧ (u : ℝ≥0∞) < a.life} :=
    (isOpen_H.preimage h.cont).inter (isOpen_Iio.preimage ENNReal.continuous_coe)
  have h2 := (denseRange_denseSeq ℝ≥0).open_subset_closure_inter hO
  have h3 := closure_minimal h2 isClosed_closure h1
  have h4 := image_closure_subset_closure_image
    (f := fun t => pt (a.η t)) (OnePoint.continuous_coe.comp h.cont) (mem_image_of_mem _ h3)
  refine closure_mono ?_ h4
  rintro _ ⟨_, ⟨⟨h5, h6⟩, ⟨m, rfl⟩⟩, rfl⟩
  refine ⟨m, pos_iff_ne_zero.2 fun h0 => ?_, h6, h5, rfl⟩
  rw [h0, N4_1.eta_zero h.gen] at h5
  exact lt_irrefl (0 : ℝ) h5

theorem Pc.image {e : Curve} (hp : Pc a e) (h : Reg w a) {f : SphereMap} (hf : ContinuousOn f (closure half)) :
    f '' e.trace ⊆ closure (f '' bq a) := by
  have h1 : bq a ⊆ bf a := by
    rintro _ ⟨m, -, h2, -, rfl⟩
    exact ⟨_, h2, rfl⟩
  have h2 : closure (bq a) ⊆ closure half := closure_minimal (h1.trans (bf_half h)) isClosed_closure
  have h3 : e.trace ⊆ closure (bq a) := hp.cl.trans (closure_minimal (bf_cl h) isClosed_closure)
  exact (image_mono h3).trans (hf.mono h2).image_closure

/-! ### One step -/

/-- The chart is continuous and the past ends at the image of zero. -/
structure Inc (c : SwitchState) : Prop where
  cont : ContinuousOn c.chart (closure half)
  fin : c.past.finish = c.chart (pt 0)

theorem inc_start (k : ℝ) (b : Steps) (x : ℝ) (h : HField) : Inc (SwitchState.start k b x h) := by
  refine ⟨(N30_2Trace.continuous_translate _).continuousOn, ?_⟩
  show (Curve.const (realPt x)).run 1 = translate x (pt 0)
  have h1 : (Curve.const (realPt x)).run 1 = realPt x :=
    N5_2Fin.run_const (q := realPt x) (F := fun _ => realPt x) (fun _ => rfl) 1 (by simp)
  rw [h1]
  show pt x = pt (0 + x)
  rw [zero_add]

variable {k : ℝ} {c : SwitchState} {i : Switch}

theorem inc_join (hc : Inc c) {e : Curve} (he : Pc a e) :
    (c.past.join (e.map c.chart)).trace = c.past.trace ∪ c.chart '' e.trace ∧
      (c.past.join (e.map c.chart)).finish = c.chart e.finish := by
  have h1 : c.past.finish = (e.map c.chart).start := by
    rw [N6_4Fin.start_map_on he.hf hc.cont, he.start]; exact hc.fin
  constructor
  · rw [N7_3Fin.trace_join h1, N19_2.trace_map_eq he.hf hc.cont]
  · rw [N31_6.finish_join h1, N6_4Fin.finish_map_on he.hf hc.cont]

theorem Inc.cut (hc : Inc c) (ha : c.available k i) (hg : Reg (c.turn k i.1) (c.strand k i.1)) :
    Inc (cut c k i) := by
  obtain ⟨h1, h2, -, h4⟩ := N4_6PostPhys.zipChart_geom hg.gen hg.fr.1 hg.zero (tm_pos ha) (tm_lt ha)
  have hp : 0 < (c.strand k i.1).life := ha.2.1.trans ha.2.2.1
  refine ⟨hc.cont.comp h1 h2, ?_⟩
  show (c.past.join (((c.strand k i.1).segment (tm c k i)).map c.chart)).finish =
    c.chart ((c.strand k i.1).zipChart (tm c k i) (pt 0))
  rw [(inc_join hc (Pc.seg hg hp (tm_lt ha).le)).2, seg_finish hg, h4]

/-- The past after a step that runs. -/
theorem step_past (hr : c.runs k i.1) (hg : Reg (c.turn k i.1) (c.strand k i.1))
    (hp : 0 < (c.strand k i.1).life) :
    ∃ e, Pc (c.strand k i.1) e ∧ (c.step k i).past = c.past.join (e.map c.chart) ∧
      ((c.strand k i.1).life ≤ i.2 c.record (c.strand k i.1) → (c.step k i).done = true ∧
        ∀ s : ℝ≥0, (s : ℝ≥0∞) < (c.strand k i.1).life → pt ((c.strand k i.1).η s) ∈ e.trace) := by
  unfold SwitchState.step
  rw [ite_eq_left hr]
  unfold SwitchState.advance
  by_cases hd : min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life = ⊤
  · have hl : (c.strand k i.1).life = ⊤ := top_le_iff.1 (hd ▸ min_le_right _ _)
    refine ⟨(c.strand k i.1).path, Pc.whole hg hl, ?_, fun _ => ⟨?_, fun s _ => mem_path hg.gen s⟩⟩
    · dsimp only; rw [ite_eq_left hd]; rfl
    · dsimp only; rw [ite_eq_left hd]; rfl
  · have h1 : ((min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life).toNNReal : ℝ≥0∞) =
        min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life := ENNReal.coe_toNNReal hd
    refine ⟨(c.strand k i.1).segment (min (i.2 c.record (c.strand k i.1)) (c.strand k i.1).life).toNNReal,
      Pc.seg hg hp (by rw [h1]; exact min_le_right _ _), ?_, fun h2 => ⟨?_, fun s hs => ?_⟩⟩
    · dsimp only; rw [ite_eq_right hd]
    · dsimp only; rw [ite_eq_right hd]; exact decide_eq_true h2
    · refine mem_segment hg _ ?_
      rw [← ENNReal.coe_le_coe, h1, min_eq_right h2]
      exact hs.le

/-- The past only grows. -/
theorem past_subset (hc : Inc c)
    (h : c.runs k i.1 → Reg (c.turn k i.1) (c.strand k i.1) ∧ 0 < (c.strand k i.1).life) :
    c.past.trace ⊆ (c.step k i).past.trace := by
  by_cases hr : c.runs k i.1
  · obtain ⟨e, he, h1, -⟩ := step_past hr (h hr).1 (h hr).2
    rw [h1, (inc_join hc he).1]
    exact subset_union_left
  · unfold SwitchState.step
    rw [ite_eq_right hr]

theorem run_done (v : List Switch) : ∀ {c : SwitchState}, c.done = true → (c.run k v).past = c.past := by
  induction v with
  | nil => exact fun _ => rfl
  | cons j v ih =>
    intro c hc
    have h1 : ¬ c.runs k j.1 := fun h => Bool.noConfusion (hc.symm.trans h.1)
    rw [run_cons]
    have h2 : c.step k j = {c with done := true} := by
      unfold SwitchState.step; rw [ite_eq_right h1]
    rw [h2]
    exact ih rfl

/-- The point of the strand at an interior cut is on the whole strand. -/
theorem tip_hold (hc : Inc c) (ha : c.available k i)
    (h : Reg (c.turn k i.1) (c.strand k i.1) ∧ 0 < (c.strand k i.1).life) :
    tip (cut c k i) ∈ (c.step k (hold i.1)).past.trace := by
  obtain ⟨e, he, h1, h2⟩ := step_past (i := hold i.1) ha.1 h.1 h.2
  rw [h1, (inc_join hc he).1]
  refine Or.inr ⟨pt ((c.strand k i.1).η (tm c k i)), (h2 le_top).2 _ (tm_lt ha), ?_⟩
  show _ = c.chart ((c.strand k i.1).zipChart (tm c k i) (pt 0))
  rw [(N4_6PostPhys.zipChart_geom h.1.gen h.1.fr.1 h.1.zero (tm_pos ha) (tm_lt ha)).2.2.2]

end IGBlueprint.Lib.N40_1Fin
