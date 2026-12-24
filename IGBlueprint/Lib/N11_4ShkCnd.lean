import IGBlueprint.Lib.N11_4ShkBas
import IGBlueprint.Lib.N11_4ShkDed

/-! # Node 11.4, `KerStep`: the conditions on a stroke are Borel

`Cnd`: what `Stroke` asks of a path beside the stage. `meas_cnd`: it is a Borel condition on the state and on the path. `cnd_unique`: a chord has at most one
time at which its beginning satisfies it (the first hit of the gate or of the flank at a point of `ded`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Sofar wnd core wal ded)
open IGBlueprint.Lib.N11_4Sdj (Geo meas_path meas_cross meas_out meas_arc meas_after)
open IGBlueprint.Lib.N11_3Fin (meas_finish I0 I1)
open IGBlueprint.Lib.N11_4Sgs (meas_box₀ meas_box₁)
open IGBlueprint.Lib.N11_4Sch (meas_dep)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

variable (Φ) in
/-- The flank on the side of the walk, as a curve. -/
def wc (y : Curve) : Curve := if Φ.i then alongRay Φ.s else y

theorem wc_trace (y : Curve) : (wc Φ y).trace = wal Φ y := by simp [wc, wal, flk]

theorem meas_wc : Measurable (wc Φ) := by
  unfold wc
  by_cases h : Φ.i = true
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h]; exact measurable_id

/-- **`Sofar` is a Borel condition.** -/
theorem meas_sofar (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Curve × ((Curve × Curve) × Curve) | Sofar Φ q.1 q.2.1 q.2.2} := by
  have mz := N11_4ProtectedStroke.meas_zoom Φ.a (Φ.h Φ.a)
  have m2 : Measurable fun q : Curve × ((Curve × Curve) × Curve) => q.2.2 := measurable_snd.snd
  have mm : Measurable fun q : Curve × ((Curve × Curve) × Curve) => zoomEnd Φ.a (Φ.h Φ.a) q.2.2 := mz.comp m2
  have b1 : MeasurableSet {q : Curve × ((Curve × Curve) × Curve) | N11_4Sde.Boxed Φ.i Φ.a Φ.u →
      startIn {c | ∃ c' ∈ Φ.F₀.K, c.Prefix c'} Φ.a (20 * Φ.L) (15 * Φ.L) ((zoomEnd Φ.a (Φ.h Φ.a) q.2.1.1).join (zoomEnd Φ.a (Φ.h Φ.a) q.2.2)) ∧
        Disjoint (zoomEnd Φ.a (Φ.h Φ.a) q.2.2).trace (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))} := by
    by_cases h : N11_4Sde.Boxed Φ.i Φ.a Φ.u
    · have kc : IsClosed (Curve.ofRaw ⁻¹' {c | ∃ c' ∈ Φ.F₀.K, c.Prefix c'}) :=
        closed_begin (T.base₀.ok.central.edgeCompact _ Φ.s (N11_4Sgs.wall₀ T.base₀ h)).1
      refine measurableSet_imp _ (MeasurableSet.inter ?_ (mm (N11_4Sch.meas_off isOpen_interior)))
      exact (CurveMeas.measurable_join.comp ((mz.comp measurable_snd.fst.fst).prodMk mm)) (measurableSet_startIn kc _ _ _)
    · simp [h]
  have m3 : Measurable fun q : Curve × ((Curve × Curve) × Curve) => ((Φ.a.outward q.1).after (Φ.path (Φ.a.outward q.1)), q.2.2) :=
    ((meas_after T.geo).comp ((measurable_outward _).comp measurable_fst)).prodMk m2
  have b2 : MeasurableSet {q : Curve × ((Curve × Curve) × Curve) | ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix q.2.2 ∧
      Disjoint (q.2.2.after d).trace (wnd Φ Φ.a) ∧ (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward q.1).after (Φ.path (Φ.a.outward q.1))))} :=
    measurableSet_imp _ (m3 (meas_begin (Z := wnd Φ Φ.a) (N12_2Fin.near_open _ _) (R := closure Φ.s.physicalRay) isClosed_closure
      (Flat Φ.i Φ.a Φ.u) (Twin Φ.i Φ.a Φ.u)))
  refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mp (b1.inter b2)
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.boxed, h.free⟩⟩

variable (Φ) in
/-- `Strand.Mid` without the clauses at an end without a box. -/
structure MidB (y c : Curve) : Prop where
  dep : Φ.Dep y c
  simple : (Φ.arc c).Simple
  hit : (Φ.arc c).finish ∈ Φ.V Φ.b
  boxed₀ : N11_4Sde.Boxed Φ.i Φ.a Φ.u →
      startIn Φ.F₀.K Φ.a (20 * Φ.L) (15 * Φ.L)
        ((zoomEnd Φ.a (Φ.h Φ.a) (Φ.cross c)).join (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c))) ∧
      Disjoint (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)).trace
        (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
  boxed₁ : N11_4Sde.Boxed Φ.i Φ.b Φ.u →
    startIn Φ.F₁.K Φ.b (20 * Φ.L) (15 * Φ.L) (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev) ∧
      (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev).through Φ.F₁.F.box.w ∈ Φ.F₁.F.K ∧
      Disjoint (Φ.F₁.F.box.fromW (zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev)).trace
        (Φ.F₁.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})

/-- At a boxed last end, for an arc which is right near the first end, these are all clauses. -/
theorem mid_iff {y c : Curve} {u : Curve × Curve} {m : Curve} (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u) (ha : Φ.arc c = m) (h : Sofar Φ y u m) :
    Φ.Mid y c ↔ MidB Φ y c := by
  constructor
  · intro H; exact ⟨H.dep, H.simple, H.hit, H.boxed₀, H.boxed₁⟩
  · intro H; exact ⟨H.dep, H.simple, H.hit, H.boxed₀, by rw [ha]; exact h.free, H.boxed₁, fun h' => absurd hb h'⟩

theorem meas_midB (T : N11_4Sch.Site Φ Dm) : MeasurableSet {z : Curve × Curve | MidB Φ z.1 z.2} := by
  have ma := meas_arc T.geo
  have m1 : MeasurableSet {c | (Φ.arc c).Simple} := ma N4_5I.measurableSet_simple
  have m2 : MeasurableSet {c | (Φ.arc c).finish ∈ Φ.V Φ.b} := ma (meas_finish (T.geo.V_closed _))
  refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp ((meas_dep T).inter
    (measurable_snd (m1.inter (m2.inter ((meas_box₀ T.geo T.base₀).inter (meas_box₁ T.geo T.base₁))))))
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.dep, h.simple, h.hit, h.boxed₀, h.boxed₁⟩⟩

variable (Φ) in
/-- The conditions of `Stroke` on the path `σ` alone, for the middle `x`, the first walk `y`, the crossing `u` and the path `m`. -/
structure Cnd (x y : Curve) (u : Curve × Curve) (m σ : Curve) : Prop where
  simple : σ.Simple
  mid : Disjoint x.openTrace σ.trace
  meet : σ.trace ∩ (way u m).trace ⊆ {σ.start}
  gate : σ.trace ∩ Φ.V Φ.b ⊆ {σ.finish}
  low : Disjoint σ.openTrace (wal Φ y ∩ ded Φ y)
  sofar : Sofar Φ y u (m.join σ)
  stop : (N11_4Sde.Boxed Φ.i Φ.b Φ.u ∧ σ.finish ∈ Φ.V Φ.b ∧ MidB Φ y (way u (m.join σ)) ∧ Φ.arc (way u (m.join σ)) = m.join σ) ∨
    (σ.finish ∈ wal Φ y ∧ σ.finish ∈ ded Φ y ∧ σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Disjoint σ.trace (core Φ Φ.b))
  goal : σ.finish ≠ Φ.b.turn (pt 0)

/-- The curves of a state. -/
abbrev Cvs := (Curve × Curve) × ((Curve × Curve) × Curve)

/-- **The conditions are Borel.** -/
theorem meas_cnd (T : N11_4Sch.Site Φ Dm) : MeasurableSet {q : Cvs × Curve | Cnd Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2} := by
  obtain ⟨E, G, P, hE, hG, hP, eD⟩ := ded_form Φ
  have mx : Measurable fun q : Cvs × Curve => q.1.1.1 := measurable_fst.fst.fst
  have my : Measurable fun q : Cvs × Curve => q.1.1.2 := measurable_fst.fst.snd
  have mu : Measurable fun q : Cvs × Curve => q.1.2.1 := measurable_fst.snd.fst
  have mm : Measurable fun q : Cvs × Curve => q.1.2.2 := measurable_fst.snd.snd
  have ms : Measurable fun q : Cvs × Curve => q.2 := measurable_snd
  have mj : Measurable fun q : Cvs × Curve => q.1.2.2.join q.2 := CurveMeas.measurable_join.comp (mm.prodMk ms)
  have mw : ∀ {f : Cvs × Curve → Curve}, Measurable f → Measurable fun q : Cvs × Curve => way q.1.2.1 (f q) := fun hf =>
    CurveMeas.measurable_join.comp ((CurveMeas.measurable_join.comp (mu.snd.prodMk mu.fst)).prodMk hf)
  have mf : Measurable fun q : Cvs × Curve => q.2.finish := N1_1.measurable_finish.comp ms
  have mwal : Measurable fun q : Cvs × Curve => wc Φ q.1.1.2 := meas_wc.comp my
  have c1 : MeasurableSet {q : Cvs × Curve | q.2.Simple ∧ q.2.trace ∩ (way q.1.2.1 q.1.2.2).trace ⊆ {q.2.start}} := (ms.prodMk (mw mm)) meas_meet
  have c2 : MeasurableSet {q : Cvs × Curve | Disjoint q.1.1.1.openTrace q.2.trace} := (mx.prodMk ms) N14_1.measurableSet_disjoint_openTrace
  have c3 : MeasurableSet {q : Cvs × Curve | q.2.trace ∩ Φ.V Φ.b ⊆ {q.2.finish}} := ms (N11_4Sgc.meas_only (T.geo.V_closed _))
  have mP : ∀ n, Measurable fun q : Cvs × Curve => P n q.1.1.2 := fun n => (hP n).comp my
  have c4 : MeasurableSet {q : Cvs × Curve | Disjoint q.2.openTrace (wal Φ q.1.1.2 ∩ ded Φ q.1.1.2)} := by
    have e : {q : Cvs × Curve | Disjoint q.2.openTrace (wal Φ q.1.1.2 ∩ ded Φ q.1.1.2)} =
        (⋂ n, {q : Cvs × Curve | Disjoint q.2.openTrace ((wc Φ q.1.1.2).trace ∩ E n)}) ∩
          ⋂ n, {q : Cvs × Curve | q.1.1.2 ∈ G n → P n q.1.1.2 ∈ (wc Φ q.1.1.2).trace →
            Disjoint q.2.openTrace ((Curve.const (P n q.1.1.2)).trace ∩ univ)} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq, mem_inter_iff, wc_trace, eD, inter_univ, N7_3Base.curve_trace_const, disjoint_singleton_right]
      constructor
      · intro h
        exact ⟨fun n => h.mono_right (inter_subset_inter_right _ fun p hp => Or.inl (mem_iUnion.2 ⟨n, hp⟩)), fun n h1 h2 h3 =>
          disjoint_left.1 h h3 ⟨h2, Or.inr ⟨n, h1, rfl⟩⟩⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 ?_
        rintro p hp ⟨hw, h3 | ⟨n, h3, rfl⟩⟩
        · obtain ⟨n, h3⟩ := mem_iUnion.1 h3
          exact disjoint_left.1 (h1 n) hp ⟨hw, h3⟩
        · exact h2 n h3 hw hp
    rw [e]
    refine (MeasurableSet.iInter fun n => (ms.prodMk mwal) (meas_openDisj (hE n))).inter (MeasurableSet.iInter fun n => ?_)
    exact (my (hG n)).imp (((mwal.prodMk (mP n)) N11_4Sgc.meas_mem).imp
      ((ms.prodMk (CurveMeas.measurable_const_curve.comp (mP n))) (meas_openDisj isClosed_univ)))
  have c5 : MeasurableSet {q : Cvs × Curve | Sofar Φ q.1.1.2 q.1.2.1 (q.1.2.2.join q.2)} := (my.prodMk (mu.prodMk mj)) (meas_sofar T)
  have d1 : MeasurableSet {q : Cvs × Curve | q.2.finish ∈ Φ.V Φ.b} := ms (meas_finish (T.geo.V_closed _))
  have d2 : MeasurableSet {q : Cvs × Curve | MidB Φ q.1.1.2 (way q.1.2.1 (q.1.2.2.join q.2))} := (my.prodMk (mw mj)) (meas_midB T)
  have d3 : MeasurableSet {q : Cvs × Curve | Φ.arc (way q.1.2.1 (q.1.2.2.join q.2)) = q.1.2.2.join q.2} :=
    measurableSet_curve_eq ((meas_arc T.geo).comp (mw mj)) mj
  have d4 : MeasurableSet {q : Cvs × Curve | q.2.finish ∈ wal Φ q.1.1.2} := by
    simp only [← wc_trace]
    exact (mwal.prodMk mf) N11_4Sgc.meas_mem
  have d5 : MeasurableSet {q : Cvs × Curve | q.2.finish ∈ wal Φ q.1.1.2 ∧ q.2.finish ∈ ded Φ q.1.1.2} := by
    have e : {q : Cvs × Curve | q.2.finish ∈ wal Φ q.1.1.2 ∧ q.2.finish ∈ ded Φ q.1.1.2} = {q : Cvs × Curve | q.2.finish ∈ wal Φ q.1.1.2} ∩
        ((⋃ n, {q : Cvs × Curve | q.2.finish ∈ E n}) ∪ ⋃ n, {q : Cvs × Curve | q.1.1.2 ∈ G n} ∩ {q | q.2.finish = P n q.1.1.2}) := by
      ext q
      have h := Set.ext_iff.1 (eD q.1.1.2) q.2.finish
      simpa only [mem_inter_iff, mem_union, mem_iUnion, mem_ofPred_eq] using h
    rw [e]
    exact d4.inter ((MeasurableSet.iUnion fun n => mf (hE n).measurableSet).union
      (MeasurableSet.iUnion fun n => (my (hG n)).inter (measurableSet_eq_fun mf (mP n))))
  have d6 : MeasurableSet {q : Cvs × Curve | q.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b} :=
    (mf (((N12_2Fin.near_open _ _).union (N12_2Fin.near_open _ _)).measurableSet)).compl
  have d7 : MeasurableSet {q : Cvs × Curve | Disjoint q.2.trace (core Φ Φ.b)} := ms (N11_4Sch.meas_off (N12_2Fin.near_open _ _))
  have d8 : MeasurableSet {q : Cvs × Curve | q.2.finish ≠ Φ.b.turn (pt 0)} := (measurableSet_eq_fun mf measurable_const).compl
  have d0 : MeasurableSet {q : Cvs × Curve | N11_4Sde.Boxed Φ.i Φ.b Φ.u} := MeasurableSet.const _
  have e : {q : Cvs × Curve | Cnd Φ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2} =
      ({q : Cvs × Curve | q.2.Simple ∧ q.2.trace ∩ (way q.1.2.1 q.1.2.2).trace ⊆ {q.2.start}} ∩
        ({q | Disjoint q.1.1.1.openTrace q.2.trace} ∩ ({q | q.2.trace ∩ Φ.V Φ.b ⊆ {q.2.finish}} ∩
          ({q | Disjoint q.2.openTrace (wal Φ q.1.1.2 ∩ ded Φ q.1.1.2)} ∩ ({q | Sofar Φ q.1.1.2 q.1.2.1 (q.1.2.2.join q.2)} ∩
            {q | q.2.finish ≠ Φ.b.turn (pt 0)}))))) ∩
      (({q | N11_4Sde.Boxed Φ.i Φ.b Φ.u} ∩ ({q | q.2.finish ∈ Φ.V Φ.b} ∩ ({q | MidB Φ q.1.1.2 (way q.1.2.1 (q.1.2.2.join q.2))} ∩
          {q | Φ.arc (way q.1.2.1 (q.1.2.2.join q.2)) = q.1.2.2.join q.2}))) ∪
        ({q | q.2.finish ∈ wal Φ q.1.1.2 ∧ q.2.finish ∈ ded Φ q.1.1.2} ∩ ({q | q.2.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b} ∩
          {q | Disjoint q.2.trace (core Φ Φ.b)}))) := by
    ext q
    constructor
    · intro h; exact ⟨⟨⟨h.simple, h.meet⟩, h.mid, h.gate, h.low, h.sofar, h.goal⟩, h.stop.imp id fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩, h8⟩
      exact ⟨h1, h3, h2, h4, h5, h6, h8.imp id fun h => ⟨h.1.1, h.1.2, h.2⟩, h7⟩
  rw [e]
  exact (c1.inter (c2.inter (c3.inter (c4.inter (c5.inter d8))))).inter
    ((d0.inter (d1.inter (d2.inter d3))).union (d5.inter (d6.inter d7)))

/-! ### The time of the stroke is unique -/

theorem part_pos {c : Curve} {t : ℝ} (ht : t ∈ I) (h : (c.part 0 t).Simple) : 0 < t := by
  refine lt_of_le_of_ne ht.1 fun h0 => ?_
  have h1 : (c.part 0 t).run 0 = (c.part 0 t).run 1 := by
    rw [N1_1.part_run c ht I0, N1_1.part_run c ht I1, ← h0, zero_mul, zero_mul]
  exact zero_ne_one (h I0 I1 h1)

theorem cnd_unique {x y : Curve} {u : Curve × Curve} {m c : Curve} {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) (h : Cnd Φ x y u m (c.part 0 t))
    (h' : Cnd Φ x y u m (c.part 0 t')) : t = t' := by
  have key : ∀ {t t' : ℝ}, t ∈ I → t' ∈ I → Cnd Φ x y u m (c.part 0 t) → Cnd Φ x y u m (c.part 0 t') → ¬t < t' := by
    intro t t' ht ht' h h' hlt
    have p := part_pos ht h.simple
    have p' := part_pos ht' h'.simple
    have hv : t / t' ∈ Ioo (0:ℝ) 1 := ⟨div_pos p p', (div_lt_one p').2 hlt⟩
    have hvI : t / t' ∈ I := ⟨hv.1.le, hv.2.le⟩
    have e : (c.part 0 t).finish = (c.part 0 t').run (t / t') := by
      show (c.part 0 t).run 1 = _
      rw [N1_1.part_run c ht I1, N1_1.part_run c ht' hvI, mul_one, mul_div_cancel₀ _ p'.ne']
    have op : (c.part 0 t).finish ∈ (c.part 0 t').openTrace := e ▸ ⟨_, hv, rfl⟩
    have gate : (c.part 0 t).finish ∈ Φ.V Φ.b → False := fun hV => by
      have h1 : (c.part 0 t).finish = (c.part 0 t').run 1 := h'.gate ⟨e ▸ ⟨_, hvI, rfl⟩, hV⟩
      exact hv.2.ne (h'.simple hvI I1 (e.symm.trans h1))
    rcases h.stop with ⟨-, h1, -⟩ | ⟨h1, h2, -⟩
    · exact gate h1
    · exact disjoint_left.1 h'.low op ⟨h1, h2⟩
  exact le_antisymm (not_lt.1 (key ht' ht h' h)) (not_lt.1 (key ht ht' h h'))

end IGBlueprint.Lib.N11_4Shk
