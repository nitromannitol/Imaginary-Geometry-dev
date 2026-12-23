import IGBlueprint.Lib.S2_N11_4SideRoot
import IGBlueprint.Lib.N11_4CardMVisit

/-!
# Node 11.4, the walk side: the tests of one side are Borel sets

`measurableSet_firstTest`, `measurableSet_sideTest`. The clauses which speak of a prefix are read off the part up to the last visit of
the end, as for `Copy.wTest` (`N11_4CardM`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N11_4Sde

open IGBlueprint IGBlueprint.Lib.N11_4

variable {p : Profile} {A : Scheme} {L D : ℝ}

theorem ray_iff (e : End) (R : ℝ) (s : Side) {a : Curve} (ha : a.Simple) :
    (a.trace ∩ e.near R ⊆ closure s.physicalRay ∧
        ∃ d, d.Prefix a ∧ d.trace ⊆ closure s.physicalRay ∧ Disjoint (a.after d).trace (e.near R)) ↔
      a.run 1 ∉ e.near R ∧ (a.part 0 (lastIn (e.near R) a)).trace ⊆ closure s.physicalRay := by
  rw [prefix_after_iff (near_open e R) ha (fun d => d.trace ⊆ closure s.physicalRay) (fun d d' h h' => h.trans h')]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro _ ⟨⟨u, hu, rfl⟩, hZu⟩
  refine h.2 ?_
  rw [prefix_trace (lastIn_mem _ _)]
  exact ⟨u, ⟨hu.1, le_lastIn ⟨hu, hZu⟩⟩, rfl⟩

theorem real_iff (e : End) (R : ℝ) (s : Side) {b : Curve} (hb : b.Simple) :
    (∃ d, d.Prefix b ∧ noRealInterval d s ∧ Disjoint (b.after d).trace (e.near R)) ↔
      b.run 1 ∉ e.near R ∧ noRealInterval (b.part 0 (lastIn (e.near R) b)) s :=
  prefix_after_iff (near_open e R) hb (fun d => noRealInterval d s) (fun d d' h h' => noRealInterval_mono h h')

theorem side_iff (p : Profile) (e : End) (R : ℝ) (s : Side) {y : WalkPair} (hy : ∀ i, (sideArc y i).Simple) :
    uninterruptedSide p e R s y ↔ sideOK p e R s (y, y) := by
  have e1 : ∀ i, walkArc (y, y) s i = sideArc y i := fun i => by cases s <;> cases i <;> rfl
  have hZ := near_open e R
  have ha := outward_simple e (hy true)
  have hb := outward_simple e (hy false)
  unfold uninterruptedSide sideOK
  simp only [e1]
  exact and_congr (imp_congr Iff.rfl (sameEndVisits_iff hZ ha hb))
    (and_congr (imp_congr Iff.rfl (ray_iff e R s ha))
      (and_congr (imp_congr Iff.rfl (sameEndVisits_iff hZ ha hb))
        (imp_congr Iff.rfl (real_iff e R s hb))))

theorem measurable_sideArc (i : Bool) : Measurable fun y : WalkPair => sideArc y i := by
  cases i
  · exact measurable_rev_c.comp measurable_snd
  · exact measurable_fst

theorem measurableSet_sideTest (hA : ∀ e, (A e).valid p e L) (C : Copy A) (s : Side) :
    MeasurableSet (SideTest C p L D s) := by
  have := countable_end
  have e : SideTest C p L D s = (⋂ i : Bool, {y : WalkPair | (sideArc y i).Simple} ∩ {y | halfChord (sideArc y i)}) ∩
      ((⋂ e : End, {y | sideOK p e (C.shieldHeight L D e - 40 * L) s (y, y)}) ∩
        ⋂ e : End, {y | e.wallValue (p.wall s) ≠ 0 →
          ((A e).edge (C.h e) s).fits e (C.shieldHeight L D e) false (sideArc y false)}) := by
    ext y
    simp only [SideTest, mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun hy => and_congr (forall_congr' fun e => side_iff p e _ s fun i => (hy i).1) Iff.rfl
  rw [e]
  have dup : Measurable fun y : WalkPair => ((y, y) : Walks) := measurable_id.prodMk measurable_id
  refine (MeasurableSet.iInter fun i => (measurable_sideArc i N4_5I.measurableSet_simple).inter
    (measurable_sideArc i measurableSet_halfChord_c)).inter ((MeasurableSet.iInter fun e =>
      dup (measurableSet_sideOK _ _ _ _)).inter (MeasurableSet.iInter fun e => ?_))
  by_cases h : e.wallValue (p.wall s) = 0
  · simp [h]
  · have hv := (hA e).2.1 (C.h e) s h
    simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact measurable_sideArc false (measurableSet_fits (d := C.shieldHeight L D e) (extra := false) hv
      (fun k => absurd k (by decide)))

theorem measurableSet_firstTest (hA : ∀ e, (A e).valid p e L) (C : Copy A) (s : Side) :
    MeasurableSet (FirstTest C p L D s) := by
  have := countable_end
  have e : FirstTest C p L D s = ({c : Curve | c.Simple} ∩ {c | halfChord c}) ∩
      ((⋂ e : End, {c | e.wallValue (p.wall s) ≤ 0 → (e.outward c).run 1 ∉ e.near (C.shieldHeight L D e - 40 * L) ∧
          ((e.outward c).part 0 (lastIn (e.near (C.shieldHeight L D e - 40 * L)) (e.outward c))).trace ⊆
            closure s.physicalRay}) ∩
        ⋂ e : End, {c | 0 < e.wallValue (p.wall s) →
          ((A e).edge (C.h e) s).fits e (C.shieldHeight L D e) false c ∧
            ((e.outward c).run 1 ∉ e.near (C.shieldHeight L D e - 40 * L) ∧ noRealInterval
              ((e.outward c).part 0 (lastIn (e.near (C.shieldHeight L D e - 40 * L)) (e.outward c))) s)}) := by
    ext c
    simp only [FirstTest, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [← and_assoc]
    refine and_congr_right fun hc => and_congr (forall_congr' fun e => imp_congr Iff.rfl ?_)
      (forall_congr' fun e => imp_congr Iff.rfl (and_congr Iff.rfl ?_))
    · exact ray_iff e _ s (outward_simple e hc.1)
    · exact real_iff e _ s (outward_simple e hc.1)
  rw [e]
  have end1 : ∀ e : End, ∀ R, MeasurableSet {c : Curve | (e.outward c).run 1 ∉ e.near R} := fun e R =>
    (measurable_outward e (measurableSet_run_mem 1 (near_open e R).measurableSet)).compl
  have cut : ∀ e : End, ∀ R, Measurable fun c : Curve => (e.outward c).part 0 (lastIn (e.near R) (e.outward c)) :=
    fun e R => measurable_cut (measurable_outward e) (near_open e R)
  refine (N4_5I.measurableSet_simple.inter measurableSet_halfChord_c).inter ((MeasurableSet.iInter fun e =>
    measurableSet_imp _ ((end1 e _).inter (cut e _ (measurableSet_trace_sub isClosed_closure)))).inter
      (MeasurableSet.iInter fun e => ?_))
  by_cases h : 0 < e.wallValue (p.wall s)
  · have hv := (hA e).2.1 (C.h e) s h.ne'
    simp only [h, forall_const]
    exact (measurableSet_fits (d := C.shieldHeight L D e) (extra := false) hv (fun k => absurd k (by decide))).inter
      ((end1 e _).inter (cut e _ (measurableSet_noRealInterval s)))
  · simp [h]

end IGBlueprint.Lib.N11_4Sde
