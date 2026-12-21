import IGBlueprint.Lib.N5_3FixedPocketConditioning
import IGBlueprint.Lib.N5_3RandomHolderPaste
import IGBlueprint.Lib.N4_6InverseCurveCode
import IGBlueprint.Lib.N4_1Transfer

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Topology Filter MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def markedSide (n : ℕ) : Side := if (rationalMark n : ℝ) < 0 then .left else .right

def markValid (c : Curve) (n : ℕ) : Prop := realPt (rationalMark n) ∉ c.trace

theorem measurable_markValid (n : ℕ) : MeasurableSet {c : Curve | markValid c n} := by
  simpa [markValid,Set.disjoint_singleton_right] using
    (N4_1.measurableSet_disjoint_trace (C := {realPt (rationalMark n)}) isCompact_singleton)

theorem mark_ray {c : Curve} (hc : halfChord c) {n : ℕ} (h : markValid c n) :
    (rationalMark n : ℝ) ∈ (markedSide n).ray := by
  have hn : (rationalMark n : ℝ) ≠ 0 := fun he => h (by rw [he,show realPt 0 = pt 0 from rfl,←hc.1]; exact N9_8.run_mem_trace c 0)
  unfold markedSide
  split_ifs with he
  · simpa [Side.ray,Side.sign] using he
  · simpa [Side.ray,Side.sign] using lt_of_le_of_ne (le_of_not_gt he) hn.symm

theorem marked_incident_spec {c : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ} (h : markValid c n) :
    N9_8.ispec c (rationalMark n) (incident c (rationalMark n)) :=
  N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 h)

theorem marked_incident_side {c : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ} (h : markValid c n) :
    (incident c (rationalMark n)).side = markedSide n :=
  N6_6.side_eq_of_sign (N6_6.ispec_sign (marked_incident_spec hc h)) (mark_ray hc.2 h)

def markChart (n : ℕ) (c : Curve) : BankMap := wallChartAt (markedSide n) (rationalMark n) c

theorem measurable_markChart (n : ℕ) : Measurable (markChart n) := measurable_wallChartAt _ _

theorem markChart_spec {c : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ} (h : markValid c n) :
    EqOn (fillChart (markChart n c)) (incident c (rationalMark n)).chart (closure half) :=
  wallChartAt_spec (mark_ray hc.2 h) (marked_incident_spec hc h)

def markEnds (n : ℕ) (c : Curve) : Sph × Sph :=
  (markChart n c (wallPt 0),markChart n c ⟨pole,N17_2Chart.pole_mem⟩)

theorem measurable_markEnds (n : ℕ) : Measurable (markEnds n) :=
  ((ContinuousMap.measurable_eval _).comp (measurable_markChart n)).prodMk
    ((ContinuousMap.measurable_eval _).comp (measurable_markChart n))

theorem markEnds_spec {c : Curve} (hc : c.Simple ∧ halfChord c) {n : ℕ} (h : markValid c n) :
    markEnds n c = ((incident c (rationalMark n)).entry,(incident c (rationalMark n)).exit) := by
  apply Prod.ext
  · exact (fill_at _ (wallPt 0).2).symm.trans (markChart_spec hc h (wallPt 0).2)
  · exact (fill_at _ N17_2Chart.pole_mem).symm.trans (markChart_spec hc h N17_2Chart.pole_mem)

def markFirst (n : ℕ) (c : Curve) : Prop :=
  markValid c n ∧ ∀ m < n, markValid c m → markedSide m ≠ markedSide n ∨ markEnds m c ≠ markEnds n c

theorem measurable_markFirst (n : ℕ) : MeasurableSet {c : Curve | markFirst n c} := by
  have he : {c : Curve | markFirst n c} = {c | markValid c n} ∩
      ⋂ m : ℕ, {c | m < n → markValid c m → markedSide m ≠ markedSide n ∨ markEnds m c ≠ markEnds n c} := by
    ext c; simp [markFirst]
  rw [he]
  apply (measurable_markValid n).inter
  apply MeasurableSet.iInter
  intro m
  by_cases hm : m < n
  · by_cases hs : markedSide m = markedSide n
    · have he : {c : Curve | m < n → markValid c m → markedSide m ≠ markedSide n ∨ markEnds m c ≠ markEnds n c} =
          {c | markValid c m}ᶜ ∪ {c | markEnds m c = markEnds n c}ᶜ := by
          ext c; simp [hm,hs,imp_iff_not_or]
      rw [he]
      exact (measurable_markValid m).compl.union (measurableSet_eq_fun (measurable_markEnds m) (measurable_markEnds n)).compl
    · simp [hm,hs]
  · simp [hm]

theorem marked_same_disk {c : Curve} (hc : c.Simple ∧ halfChord c) {n m : ℕ}
    (hn : markValid c n) (hm : markValid c m) :
    (incident c (rationalMark m)).dom = (incident c (rationalMark n)).dom ↔
      markedSide m = markedSide n ∧ markEnds m c = markEnds n c := by
  let p := incident c (rationalMark m)
  let q := incident c (rationalMark n)
  have hp := (marked_incident_spec hc hm).1
  have hq := (marked_incident_spec hc hn).1
  rw [←marked_incident_side hc hm,←marked_incident_side hc hn,markEnds_spec hc hm,markEnds_spec hc hn]
  constructor
  · intro he
    have he' := congrArg onSphere he
    exact ⟨side_eq_of_pocket_region hp hq he',Prod.ext (same_ends hp hq hc.1 he').1 (same_ends hp hq hc.1 he').2⟩
  · rintro ⟨hs,he⟩
    have hf := congrArg Prod.fst he
    have hl := congrArg Prod.snd he
    change p.entry = q.entry at hf
    change p.exit = q.exit at hl
    rw [Pocket.entry,Pocket.entry,hp.2.2.2.2.1.1.2.1,hq.2.2.2.2.1.1.2.1] at hf
    rw [Pocket.exit,Pocket.exit,hp.2.2.2.2.1.1.2.2,hq.2.2.2.2.1.1.2.2] at hl
    have hfirst := hc.1 ⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩ ⟨hq.1,hq.2.1.le.trans hq.2.2.1⟩ hf
    have hlast := hc.1 ⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩ ⟨hq.1.trans hq.2.1.le,hq.2.2.1⟩ hl
    exact dom_of_times hc hp hs hq rfl hfirst hlast

theorem marked_rep {c : Curve} (hc : c.Simple ∧ halfChord c) (i : AllDisks c) :
    ∃ n, markFirst n c ∧ allRepresentative i = incident c (rationalMark n) := by
  obtain ⟨n,hn,hmin,he⟩ := allRepresentative_rational hc i
  have hvalid : markValid c n := disjoint_left.1 hn.1.1.2.2.2.2.2.2.1 hn.1.2.1
  refine ⟨n,⟨hvalid,?_⟩,he⟩
  intro m hm hv
  by_contra! h
  exact hmin m hm ⟨marked_incident_spec hc hv,((marked_same_disk hc hvalid hv).2 h).trans hn.2⟩

/-- The actual normalized branch is a jointly Borel read of the two paths,
at every genuine rational mark of a selected holder component. -/
set_option maxHeartbeats 4000000 in
theorem exists_marked_branch_read :
    ∃ B : ℕ → Curve × Curve → Curve, (∀ n, Measurable (B n)) ∧
      ∀ c y side n, (c.Simple ∧ halfChord c) → Pasted c y side → markValid c n →
        markedSide n = side → B n (c,y) = (incident c (rationalMark n)).branch y := by
  obtain ⟨S,hS,hSe⟩ := N4_6SegmentCode.exists_inverse_curve_code
    (K := closure half) isClosed_closure.isCompact ⟨pole,N17_2Chart.pole_mem⟩
  let B (n : ℕ) (z : Curve × Curve) := S (markChart n z.1,z.2.between (markEnds n z.1).1 (markEnds n z.1).2)
  have hB (n : ℕ) : Measurable (B n) := by
    have hM : Measurable (fun z : Curve × Curve => (z.2,markEnds n z.1)) :=
      measurable_snd.prodMk ((measurable_markEnds n).comp measurable_fst)
    have hN : Measurable (fun z : Curve × Curve => (markChart n z.1,z.2.between (markEnds n z.1).1 (markEnds n z.1).2)) :=
      ((measurable_markChart n).comp measurable_fst).prodMk (N14_1.measurable_between_points.comp hM)
    exact hS.comp hN
  refine ⟨B,hB,?_⟩
  intro c y side n hc hy hn hs
  let p := incident c (rationalMark n)
  have hp := (marked_incident_spec hc hn).1
  have hps : p.side = side := (marked_incident_side hc hn).trans hs
  have hf := hy.2.2.2.1 p hp hps
  have hchart := markChart_spec hc hn
  have htrace : (y.between p.entry p.exit).trace ⊆ p.chart '' closure half := by
    rw [N6_6Branch.closed_image hp]
    exact hf.2
  change S (markChart n c,y.between (markEnds n c).1 (markEnds n c).2) = p.branch y
  rw [markEnds_spec hc hn]
  exact hSe _ p.chart hp.2.2.2.2.1.1.1.2 hp.2.2.2.2.1.2
    (fun z => (fill_at _ z.2).symm.trans (hchart z.2)) _ htrace

end IGBlueprint.Lib.N5_3
