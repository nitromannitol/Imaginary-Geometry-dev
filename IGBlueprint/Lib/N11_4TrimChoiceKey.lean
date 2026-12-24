import IGBlueprint.Lib.N11_4TrimChoiceArc
import IGBlueprint.Lib.N62_6FinGlu

/-! # Node 11.4: `KeyStep`, the choice of the curve depends on the chord through its key

Two chords with the same key have the same cut points on their gates, and their trimmed flanks agree in the window
of the first end, `5 L` below the height of the box.  The completion of one chord lies there. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-! ### The near arc of a flank -/

/-- The recorded near arc is an initial arc `A` of the flank, and two flanks with the same near arc have the same
`A`.  Whatever of the flank is less than `6 L` below the offset of its label lies on `A`. -/
theorem near_arc {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {D H : ℝ} {c : Curve} (hc : c.Simple) (hh : halfChord c) (hok : J.flankOK (J.flank κ t) t D H c) :
    ∃ v ∈ unitInterval,
      (J.nearArc (J.deep D) c).trace =
        dilation (Real.exp (-(J.e.sign * J.deep D))) '' ((J.e.outward c).run '' Icc 0 v) ∧
      ∀ s ∈ unitInterval, (J.e.outward c).run s ∈ J.e.near (D + P.off - 6 * J.L) → s ≤ v := by
  set m := J.deep D with hm
  set g := dilation (Real.exp (-(J.e.sign * m))) with hg
  set a := J.e.outward c with ha
  set Z := extendedLevel J.e (-(20 * J.L)) with hZ
  have gc : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gi : Function.Injective g := (N14_2.dilationHomeo (Real.exp_pos _)).injective
  have nA : J.nearArc m c = (a.map g).through Z := by
    unfold Junction.nearArc
    rw [outward_zoom]
  have ends := outward_ends J.e hh
  have ne : g (a.run 0) ≠ g (a.run 1) := by
    intro h
    have h' : a.start = a.finish := gi h
    rw [ends.1, ends.2] at h'
    have t0 : J.e.turn (pt 0) ∈ J.e.near 0 ↔ J.e.turn pole ∈ J.e.near 0 := by rw [h']
    have no := finish_not_near J.e 0
    apply no
    refine t0.1 ?_
    cases he : J.e
    · have : End.turn .bottom (pt 0) = pt 0 := by
        unfold End.turn
        rw [if_pos rfl]
        rfl
      rw [this, near_zero]
    · have : End.turn .top (pt 0) = pole := by
        unfold End.turn
        rw [if_neg (by decide), exchange_zero']
      rw [this, near_pole]
  obtain ⟨φ, -, -, φs, -, φi⟩ := N1_1.map_run_image a gc ne
  set τ := (a.map g).firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  obtain ⟨v, hv⟩ := φs ⟨τ, τ01⟩
  have img : (a.map g).run '' Icc 0 τ = g '' (a.run '' Icc 0 (v : ℝ)) := by
    have h := φi v
    rw [hv] at h
    rw [image_image]
    exact h
  refine ⟨v, v.2, ?_, fun s hs hq => ?_⟩
  · rw [nA, N15_3Acc.trace_through_eq]
    exact img
  by_contra hsv
  rw [not_le] at hsv
  -- the level is reached
  have hit : ((a.map g).trace ∩ Z).Nonempty := by
    have h0 : (c.map g).start = pt 0 := by
      rw [N62_6Fin.start_map' gc.continuousOn, hh.1]
      change (((Real.exp (-(J.e.sign * m)) : ℂ) * 0 : ℂ) : Sph) = pt 0
      rw [mul_zero]
      rfl
    have h1 : (c.map g).finish = pole := by
      rw [N62_6Fin.finish_map' gc.continuousOn, hh.2.1]
      rfl
    have h := N14_1.trace_meets_level h0 h1 (J.e.sign * (-(20 * J.L)))
    have tr : (a.map g).trace = (c.map g).trace := by
      rw [N30_2Trace.trace_map a gc, N30_2Trace.trace_map c gc, ha, outward_trace]
    rw [tr]
    exact h
  have mem := run_firstTime_closed (c := a.map g) (N14_1.isClosed_atLevel _ : IsClosed Z) hit
  obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ : (a.map g).run τ ∈ g '' (a.run '' Icc 0 (v : ℝ)) :=
    img ▸ ⟨τ, ⟨τ01.1, le_rfl⟩, rfl⟩
  have hu01 : u ∈ unitInterval := ⟨hu.1, hu.2.trans v.2.2⟩
  have lv : g (a.run u) ∈ Z := e ▸ mem
  have far : a.run u ∉ J.e.near (D + P.off - 8 * J.L) := by
    have h1 : g (a.run u) ∉ J.e.near (-(20 * J.L)) := by
      refine level_not_near J.e lv ?_ le_rfl
      cases J.e <;> simp [End.sign]
    rw [hg, near_dil] at h1
    refine fun k => h1 (near_mono J.e ?_ k)
    have o := off_bounds hJ κ
    have o1 := ((o.2.2 t P hP).1).1
    have o2 := (o.2.1 D).1
    have := hJ.pos
    linarith
  exact flank_late hJ hP hc hh hok hu01 hs (hu.2.trans hsv.le) far hq

/-! ### Cuts -/

theorem rev_finish' (c : Curve) : c.rev.finish = c.start := Lib.N1_1J.part_finish c 1 0

/-- The cut of a simple curve at `Z` is the last visit of `Z`, seen from the end. -/
theorem cut_last {c : Curve} (hc : c.Simple) (e : End) {Z : Set Sph} {s : ℝ} (hs : s ∈ unitInterval)
    (hp : (e.outward c).run s = (c.cutTo e Z).finish) : c.trace ∩ Z ⊆ (e.outward c).run '' Icc 0 s := by
  intro z hz
  set a := e.outward c with ha
  set b := a.rev with hb
  have as' : a.Simple := outward_simple hc e
  have bs : b.Simple := N14_1.simple_rev as'
  have tr : b.trace = c.trace := by rw [hb, N14_1.trace_rev_eq, ha, outward_trace]
  set τ := b.firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have fin : (c.cutTo e Z).finish = b.run τ := by
    show (b.after (b.through Z)).rev.finish = _
    rw [N14_1.after_through_simple bs Z, rev_finish']
    exact Lib.N1_1J.part_start _ _ _
  obtain ⟨w, hw, rfl⟩ : z ∈ b.trace := tr ▸ hz.1
  have τw : τ ≤ w :=
    csInf_le ⟨0, fun y hy => by
      rcases hy with rfl | hy
      · exact zero_le_one
      · exact hy.1.1⟩ (Or.inr ⟨hw, hz.2⟩)
  set C := a.run '' Icc 0 s with hC
  have e0 : C = a.run '' uIcc 0 s := by rw [uIcc_of_le hs.1]
  have pC : IsPreconnected C := e0 ▸ isPreconnected_arc a unitInterval.zero_mem hs
  have sC : C ⊆ b.trace := by
    rw [tr, ← outward_trace e c]
    exact image_mono (Icc_subset_Icc le_rfl hs.2)
  have m1 : b.run τ ∈ C := by
    rw [← fin, ← hp]
    exact ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
  have m2 : b.run 1 ∈ C := by
    have h : b.finish = a.start := rev_finish' a
    change b.finish ∈ C
    rw [h]
    exact ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩
  refine sub_min bs pC sC τ01 unitInterval.one_mem m1 m2 ⟨w, ?_, rfl⟩
  rw [uIcc_of_le τ01.2]
  exact ⟨τw, hw.2⟩

/-- The initial arc of a flank up to a point of a common initial arc is the same for both. -/
theorem same_arc {a a' : Curve} (ha : a.Simple) (ha' : a'.Simple) (h0 : a.start = a'.start) {v v' : ℝ}
    (hv : v ∈ unitInterval) (hv' : v' ∈ unitInterval) (hA : a.run '' Icc 0 v = a'.run '' Icc 0 v') {s s' : ℝ}
    (hs : s ∈ unitInterval) (hs' : s' ∈ unitInterval) (hsv : s ≤ v) (hq : a.run s = a'.run s') :
    a.run '' Icc 0 s = a'.run '' Icc 0 s' := by
  have half' : ∀ {b b' : Curve}, b'.Simple → b.start = b'.start → ∀ {w w' r r' : ℝ}, w ∈ unitInterval →
      w' ∈ unitInterval → b.run '' Icc 0 w = b'.run '' Icc 0 w' → r ∈ unitInterval → r' ∈ unitInterval → r ≤ w →
      b.run r = b'.run r' → b'.run '' Icc 0 r' ⊆ b.run '' Icc 0 r := by
    intro b b' hb' h0 w w' r r' hw hw' hA hr hr' hrw hq
    have e0 : b.run '' Icc 0 r = b.run '' uIcc 0 r := by rw [uIcc_of_le hr.1]
    have pC : IsPreconnected (b.run '' Icc 0 r) := e0 ▸ isPreconnected_arc b unitInterval.zero_mem hr
    have sC : b.run '' Icc 0 r ⊆ b'.trace :=
      ((image_mono (Icc_subset_Icc le_rfl hrw)).trans_eq hA).trans (image_mono (Icc_subset_Icc le_rfl hw'.2))
    have m0 : b'.run 0 ∈ b.run '' Icc 0 r := ⟨0, ⟨le_rfl, hr.1⟩, h0⟩
    have m1 : b'.run r' ∈ b.run '' Icc 0 r := ⟨r, ⟨hr.1, le_rfl⟩, hq⟩
    have h := sub_min hb' pC sC unitInterval.zero_mem hr' m0 m1
    rwa [uIcc_of_le hr'.1] at h
  have s'v' : s' ≤ v' := by
    obtain ⟨w, hw, e⟩ : a.run s ∈ a'.run '' Icc 0 v' := hA ▸ ⟨s, ⟨hs.1, hsv⟩, rfl⟩
    have : w = s' := ha' ⟨hw.1, hw.2.trans hv'.2⟩ hs' (e.trans hq)
    exact this ▸ hw.2
  exact (half' ha h0.symm hv' hv hA.symm hs' hs s'v' hq.symm).antisymm (half' ha' h0 hv hv' hA hs hs' hsv hq)

/-- A point of the box of a junction is less than `d` below, for `d < -(L/2)`. -/
theorem box_near (e : End) {B : EndBox} (hB : B.valid) {L : ℝ} (hA : B.area ⊆ band 0 (L / 2)) {d : ℝ}
    (hd : d < -(L / 2)) {z : Sph} (hz : z ∈ B.area) : z ∈ e.near d :=
  (N11_4F.mem_near_iff e d (hB.2.2 hz)).2 (hd.trans_le (N11_4F.depth_box e hB hA hz).1)

theorem near_up (e : End) (h d : ℝ) (w : Sph) :
    dilation (Real.exp (e.sign * h)) w ∈ e.near d ↔ w ∈ e.near (d - h) := by
  have := near_dil e (-h) d w
  rwa [mul_neg, neg_neg, ← sub_eq_add_neg] at this

/-- A point of a gate is deep on its flank. -/
theorem gate_near {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    (h : ℝ) {z : Sph} (hz : z ∈ P.X.gate J.e h) : z ∈ J.e.near (h - 6 * J.L) := by
  obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
  obtain ⟨w, hw, rfl⟩ := hz
  have hwa : w ∈ P.X.B.area := by
    obtain ⟨q, hq, rfl⟩ := hw
    exact ⟨q, hq.1, rfl⟩
  rw [near_up, show h - 6 * J.L - h = -(6 * J.L) by ring]
  exact box_near J.e hB hA (by have := hJ.pos; linarith) hwa

/-- What is used of a flank with a gate. -/
structure FlankAt (J : Junction) (D H : ℝ) (κ : Shape) (t : Side) (c : Curve) : Prop where
  simple : c.Simple
  chord : halfChord c
  ok : J.flankOK (J.flank κ t) t D H c

theorem cut_mem {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {t : Side} {D H : ℝ} {c : Curve}
    (hc : FlankAt J D H κ t c) :
    (c.cutTo J.e (cutOf J κ t D)).finish ∈ cutOf J κ t D ∧ (c.cutTo J.e (cutOf J κ t D)).finish ∈ c.trace :=
  finish_cutTo J.e (isClosed_cutOf (flankBoxes hJ κ) t D) (meets_cutOf hc.chord hc.ok)

/-- **Two flanks with the same near arc are cut at the same point of the gate.** -/
theorem cut_eq {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {t : Side} {P : Piece}
    (hP : J.flank κ t = some P) {D H H' : ℝ} {c d : Curve} (hc : FlankAt J D H κ t c)
    (hd : FlankAt J D H' κ t d) (hn : J.nearArc (J.deep D) c = J.nearArc (J.deep D) d) :
    (c.cutTo J.e (cutOf J κ t D)).finish = (d.cutTo J.e (cutOf J κ t D)).finish := by
  obtain ⟨v, hv, tr, deep⟩ := near_arc hJ hP hc.simple hc.chord hc.ok
  obtain ⟨v', hv', tr', deep'⟩ := near_arc hJ hP hd.simple hd.chord hd.ok
  have gi : Function.Injective (dilation (Real.exp (-(J.e.sign * J.deep D)))) :=
    (N14_2.dilationHomeo (Real.exp_pos _)).injective
  have hA : (J.e.outward c).run '' Icc 0 v = (J.e.outward d).run '' Icc 0 v' :=
    image_injective.2 gi (tr.symm.trans ((congrArg Curve.trace hn).trans tr'))
  set Z := cutOf J κ t D with hZ
  have eZ : Z = P.X.gate J.e (D + P.off) := by
    rw [hZ]
    unfold cutOf
    rw [hP]
  set p := (c.cutTo J.e Z).finish with hp
  set p' := (d.cutTo J.e Z).finish with hp'
  have mp := cut_mem hJ hκ hc
  have mp' := cut_mem hJ hκ hd
  set a := J.e.outward c with ha
  set a' := J.e.outward d with ha'
  have as' : a.Simple := outward_simple hc.simple J.e
  have as'' : a'.Simple := outward_simple hd.simple J.e
  have h0 : a.start = a'.start := (outward_ends J.e hc.chord).1.trans (outward_ends J.e hd.chord).1.symm
  obtain ⟨s, hs, es⟩ : p ∈ a.trace := by rw [ha, outward_trace]; exact mp.2
  obtain ⟨s', hs', es'⟩ : p' ∈ a'.trace := by rw [ha', outward_trace]; exact mp'.2
  have sv : s ≤ v := deep s hs (es ▸ gate_near hJ hP _ (eZ ▸ mp.1))
  have s'v' : s' ≤ v' := deep' s' hs' (es' ▸ gate_near hJ hP _ (eZ ▸ mp'.1))
  -- each is a point of the other flank
  obtain ⟨r', hr', er'⟩ : p ∈ a'.run '' Icc 0 v' := hA ▸ ⟨s, ⟨hs.1, sv⟩, es⟩
  obtain ⟨r, hr, er⟩ : p' ∈ a.run '' Icc 0 v := hA.symm ▸ ⟨s', ⟨hs'.1, s'v'⟩, es'⟩
  have r'01 : r' ∈ unitInterval := ⟨hr'.1, hr'.2.trans hv'.2⟩
  have r01 : r ∈ unitInterval := ⟨hr.1, hr.2.trans hv.2⟩
  -- `p'` comes before `p` on `a`, and `p` before `p'` on `a'`
  have l1 : p' ∈ a.run '' Icc 0 s := by
    refine cut_last hc.simple J.e hs es ⟨?_, mp'.1⟩
    rw [← outward_trace J.e c]
    exact ⟨r, r01, er⟩
  have l2 : p ∈ a'.run '' Icc 0 s' := by
    refine cut_last hd.simple J.e hs' es' ⟨?_, mp.1⟩
    rw [← outward_trace J.e d]
    exact ⟨r', r'01, er'⟩
  have arcs : a.run '' Icc 0 s = a'.run '' Icc 0 r' :=
    same_arc as' as'' h0 hv hv' hA hs r'01 sv (es.trans er'.symm)
  obtain ⟨w, hw, ew⟩ : p' ∈ a'.run '' Icc 0 r' := arcs ▸ l1
  have e1 : w = s' := as'' ⟨hw.1, hw.2.trans r'01.2⟩ hs' (ew.trans es'.symm)
  have s'r' : s' ≤ r' := e1 ▸ hw.2
  obtain ⟨w2, hw2, ew2⟩ := l2
  have e2 : w2 = r' := as'' ⟨hw2.1, hw2.2.trans hs'.2⟩ r'01 (ew2.trans er'.symm)
  have r's' : r' ≤ s' := e2 ▸ hw2.2
  rw [← er', le_antisymm r's' s'r', es']

/-! ### The trimmed flank -/

theorem between_trace (c : Curve) {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) :
    ∃ i ∈ unitInterval, ∃ j ∈ unitInterval, c.run i = x ∧ c.run j = y ∧ (c.between x y).trace = c.run '' uIcc i j := by
  have key : ∀ z ∈ c.trace, c.run (c.firstTime {z}) = z := fun z hz =>
    run_firstTime_closed isClosed_singleton ⟨z, hz, rfl⟩
  have m : ∀ z : Sph, c.firstTime {z} ∈ unitInterval := fun z =>
    ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  refine ⟨_, m x, _, m y, key x hx, key y hy, ?_⟩
  exact N11_3Fin.seg_trace (N11_3Fin.run_cont c) (m x) (m y)

/-- The arc between two points does not depend on the parametrization. -/
theorem arc_change {c a : Curve} (hc : c.Simple) (ha : a.Simple) (tr : a.trace = c.trace) {i j u v : ℝ}
    (hi : i ∈ unitInterval) (hj : j ∈ unitInterval) (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (e0 : a.run u = c.run i) (e1 : a.run v = c.run j) : c.run '' uIcc i j = a.run '' uIcc u v := by
  refine Subset.antisymm ?_ ?_
  · refine sub_min hc (isPreconnected_arc a hu hv) ?_ hi hj ⟨u, left_mem_uIcc, e0⟩ ⟨v, right_mem_uIcc, e1⟩
    rw [← tr]
    exact image_mono (uIcc_subset_Icc hu hv)
  · refine sub_min ha (isPreconnected_arc c hi hj) ?_ hu hv ⟨i, left_mem_uIcc, e0.symm⟩ ⟨j, right_mem_uIcc, e1.symm⟩
    rw [tr]
    exact image_mono (uIcc_subset_Icc hi hj)

/-- **The trimmed flanks agree deep in the window.**  `p0` is the common cut point at this end, `p1` and `p1'` are
the points at which the two flanks are cut at the other end: they are not deep on these flanks. -/
theorem arc_mem {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {D H H' : ℝ} {c d : Curve} (hc : FlankAt J D H κ t c) (hd : FlankAt J D H' κ t d)
    (hn : J.nearArc (J.deep D) c = J.nearArc (J.deep D) d) {p0 p1 p1' q : Sph}
    (hp0 : p0 ∈ J.e.near (D + P.off - 6 * J.L)) (m0 : p0 ∈ c.trace) (m0' : p0 ∈ d.trace)
    (hp1 : p1 ∉ J.e.near (D + P.off - 8 * J.L)) (m1 : p1 ∈ c.trace)
    (hp1' : p1' ∉ J.e.near (D + P.off - 8 * J.L)) (m1' : p1' ∈ d.trace)
    (hq : q ∈ J.e.near (D + P.off - 6 * J.L)) (hqc : q ∈ (c.between p0 p1).trace) :
    q ∈ (d.between p0 p1').trace := by
  obtain ⟨v, hv, tr, deep⟩ := near_arc hJ hP hc.simple hc.chord hc.ok
  obtain ⟨v', hv', tr', deep'⟩ := near_arc hJ hP hd.simple hd.chord hd.ok
  have gi : Function.Injective (dilation (Real.exp (-(J.e.sign * J.deep D)))) :=
    (N14_2.dilationHomeo (Real.exp_pos _)).injective
  have hA : (J.e.outward c).run '' Icc 0 v = (J.e.outward d).run '' Icc 0 v' :=
    image_injective.2 gi (tr.symm.trans ((congrArg Curve.trace hn).trans tr'))
  set a := J.e.outward c with ha
  set a' := J.e.outward d with ha'
  have as' : a.Simple := outward_simple hc.simple J.e
  have as'' : a'.Simple := outward_simple hd.simple J.e
  have at' : a.trace = c.trace := outward_trace J.e c
  have at'' : a'.trace = d.trace := outward_trace J.e d
  have h0 : a.start = a'.start := (outward_ends J.e hc.chord).1.trans (outward_ends J.e hd.chord).1.symm
  obtain ⟨i, hi, j, hj, ei, ej, tb⟩ := between_trace c m0 m1
  obtain ⟨i', hi', j', hj', ei', ej', tb'⟩ := between_trace d m0' m1'
  obtain ⟨u0, hu0, e0⟩ : p0 ∈ a.trace := at' ▸ m0
  obtain ⟨u1, hu1, e1⟩ : p1 ∈ a.trace := at' ▸ m1
  obtain ⟨w0, hw0, f0⟩ : p0 ∈ a'.trace := at'' ▸ m0'
  obtain ⟨w1, hw1, f1⟩ : p1' ∈ a'.trace := at'' ▸ m1'
  rw [tb, arc_change hc.simple as' at' hi hj hu0 hu1 (e0.trans ei.symm) (e1.trans ej.symm)] at hqc
  obtain ⟨s, hs, es⟩ := hqc
  have s01 : s ∈ unitInterval := uIcc_subset_Icc hu0 hu1 hs
  -- `p1` is late on `a`, so what is deep comes before it
  have before : ∀ {r : ℝ}, r ∈ unitInterval → a.run r ∈ J.e.near (D + P.off - 6 * J.L) → r ≤ u1 := by
    intro r hr k
    refine le_of_not_gt fun h => ?_
    exact flank_late hJ hP hc.simple hc.chord hc.ok hu1 hr h.le (e1.symm ▸ hp1) k
  have before' : ∀ {r : ℝ}, r ∈ unitInterval → a'.run r ∈ J.e.near (D + P.off - 6 * J.L) → r ≤ w1 := by
    intro r hr k
    refine le_of_not_gt fun h => ?_
    exact flank_late hJ hP hd.simple hd.chord hd.ok hw1 hr h.le (f1.symm ▸ hp1') k
  have u01 : u0 ≤ u1 := before hu0 (e0.symm ▸ hp0)
  have su1 : s ≤ u1 := before s01 (es.symm ▸ hq)
  rw [uIcc_of_le u01] at hs
  have sv : s ≤ v := deep s s01 (es.symm ▸ hq)
  obtain ⟨s', hs', es'⟩ : q ∈ a'.run '' Icc 0 v' := hA ▸ ⟨s, ⟨s01.1, sv⟩, es⟩
  have s'01 : s' ∈ unitInterval := ⟨hs'.1, hs'.2.trans hv'.2⟩
  have arcs : a.run '' Icc 0 s = a'.run '' Icc 0 s' :=
    same_arc as' as'' h0 hv hv' hA s01 s'01 sv (es.trans es'.symm)
  obtain ⟨w, hw, ew⟩ : p0 ∈ a'.run '' Icc 0 s' := arcs ▸ ⟨u0, ⟨hu0.1, hs.1⟩, e0⟩
  have e2 : w = w0 := as'' ⟨hw.1, hw.2.trans s'01.2⟩ hw0 (ew.trans f0.symm)
  have w0s' : w0 ≤ s' := e2 ▸ hw.2
  have s'w1 : s' ≤ w1 := before' s'01 (es'.symm ▸ hq)
  rw [tb', arc_change hd.simple as'' at'' hi' hj' hw0 hw1 (f0.trans ei'.symm) (f1.trans ej'.symm)]
  exact ⟨s', by rw [uIcc_of_le (w0s'.trans s'w1)]; exact ⟨w0s', s'w1⟩, es'⟩

/-! ### The two chords -/

/-- What two chords with the same key share at one record. -/
structure Twin (J₀ J₁ : Junction) (κ : Shape) (x y : MidChord) : Prop where
  D₀ : x.D₀ = y.D₀
  D₁ : x.D₁ = y.D₁
  cross : x.cross J₀ κ = y.cross J₀ κ
  near₀ : ∀ t, J₀.nearArc (J₀.deep x.D₀) (x.c t) = J₀.nearArc (J₀.deep x.D₀) (y.c t)
  near₁ : ∀ t, J₁.nearArc (J₁.deep x.D₁) (x.c t) = J₁.nearArc (J₁.deep x.D₁) (y.c t)

theorem twin_of_key {J₀ J₁ : Junction} {κ : Shape} {x y : MidChord} (h : x.key J₀ J₁ κ = y.key J₀ J₁ κ) :
    Twin J₀ J₁ κ x y := by
  unfold MidChord.key at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h0, h1⟩, ⟨n0, cr⟩, n1, -⟩ := h
  refine ⟨h0, h1, cr, fun t => ?_, fun t => ?_⟩
  · have := congrFun n0 t
    rwa [← h0] at this
  · have := congrFun n1 t
    rwa [← h1] at this

theorem Twin.symm {J₀ J₁ : Junction} {κ : Shape} {x y : MidChord} (h : Twin J₀ J₁ κ x y) : Twin J₀ J₁ κ y x :=
  ⟨h.D₀.symm, h.D₁.symm, h.cross.symm, fun t => h.D₀ ▸ (h.near₀ t).symm, fun t => h.D₁ ▸ (h.near₁ t).symm⟩

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem flankAt₀ {x : MidChord} (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    FlankAt J₀ x.D₀ (x.height₀ J₀ κ) κ t (x.c t) := ⟨(hs t).2, (hs t).1, ok.flanks₀ t⟩

theorem flankAt₁ {x : MidChord} (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    FlankAt J₁ x.D₁ (x.height₁ J₁ κ) κ t (x.c t) := ⟨(hs t).2, (hs t).1, ok.flanks₁ t⟩

/-- The end points of the trimmed flank are the two cuts. -/
theorem cutPoint_trim (E : MidChord.Ends J₀ J₁) (a₀ : J₀.allows κ) (a₁ : J₁.allows κ) {x : MidChord}
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    cutPoint J₀.e ((trim J₀ J₁ κ x).2.1 t) = ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∧
      cutPoint J₁.e ((trim J₀ J₁ κ x).2.1 t) = ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish := by
  have ne : J₁.e ≠ J₀.e := E.other.symm
  set g : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hg
  have g0 : g J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
  have g1 : g J₁.e = cutOf J₁ κ t x.D₁ := if_neg ne
  have h0 := cutPoint_betweenCuts J₀.e (x.c t) g (by rw [g0]; exact (cut_mem E.ok₀ a₀ (flankAt₀ ok hs t)).2)
  have h1 := cutPoint_betweenCuts J₁.e (x.c t) g (by rw [g1]; exact (cut_mem E.ok₁ a₁ (flankAt₁ ok hs t)).2)
  rw [g0] at h0
  rw [g1] at h1
  exact ⟨h0, h1⟩

/-- The trace of the trimmed flank, as the arc between the two cuts. -/
theorem trim_trace (E : MidChord.Ends J₀ J₁) (x : MidChord) (t : Side) :
    ∃ p0 p1 : Sph, p0 = ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∧
      p1 = ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∧
      (((trim J₀ J₁ κ x).2.1 t).trace = ((x.c t).between p0 p1).trace ∨
        ((trim J₀ J₁ κ x).2.1 t).trace = ((x.c t).between p1 p0).trace) := by
  have ne : J₁.e ≠ J₀.e := E.other.symm
  refine ⟨_, _, rfl, rfl, ?_⟩
  set g : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hg
  have g0 : g J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
  have g1 : g J₁.e = cutOf J₁ κ t x.D₁ := if_neg ne
  have e : (trim J₀ J₁ κ x).2.1 t =
      (x.c t).between ((x.c t).cutTo .bottom (g .bottom)).finish ((x.c t).cutTo .top (g .top)).finish := rfl
  rw [e, ← g0, ← g1]
  cases h0 : J₀.e <;> cases h1 : J₁.e
  · exact absurd (h1.trans h0.symm) ne
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (h1.trans h0.symm) ne

theorem between_symm (c : Curve) {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) :
    (c.between x y).trace = (c.between y x).trace := by
  have e : ∀ a b : Sph, a ∈ c.trace → b ∈ c.trace →
      (c.between a b).trace = c.run '' uIcc (c.firstTime {a}) (c.firstTime {b}) := fun a b _ _ =>
    N11_3Fin.seg_trace (N11_3Fin.run_cont c) ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
      ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  rw [e x y hx hy, e y x hy hx, uIcc_comm]

theorem trim_eq (E : MidChord.Ends J₀ J₁) (a₀ : J₀.allows κ) (a₁ : J₁.allows κ) {x : MidChord}
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ((trim J₀ J₁ κ x).2.1 t).trace = ((x.c t).between ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish
      ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish).trace := by
  obtain ⟨p0, p1, e0, e1, h | h⟩ := trim_trace (κ := κ) E x t
  · rw [h, e0, e1]
  · rw [h, e0, e1]
    exact between_symm _ (cut_mem E.ok₁ a₁ (flankAt₁ ok hs t)).2 (cut_mem E.ok₀ a₀ (flankAt₀ ok hs t)).2

/-- A trimmed flank lies on the flank. -/
theorem trim_sub (E : MidChord.Ends J₀ J₁) (a₀ : J₀.allows κ) (a₁ : J₁.allows κ) {x : MidChord}
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ((trim J₀ J₁ κ x).2.1 t).trace ⊆ (x.c t).trace := by
  obtain ⟨i, hi, j, hj, -, -, tb⟩ := between_trace (x.c t) (cut_mem E.ok₀ a₀ (flankAt₀ ok hs t)).2
    (cut_mem E.ok₁ a₁ (flankAt₁ ok hs t)).2
  rw [trim_eq E a₀ a₁ ok hs t, tb]
  exact image_mono (uIcc_subset_Icc hi hj)

/-- The cut at the other end is not deep for this end. -/
theorem other_far (E : MidChord.Ends J₀ J₁) (a₀ : J₀.allows κ) (a₁ : J₁.allows κ) {x : MidChord}
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) {P : Piece} (hP : J₀.flank κ t = some P) :
    ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∉ J₀.e.near (x.D₀ + P.off - 8 * J₀.L) := by
  set p := ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish with hp
  have mp := (cut_mem E.ok₁ a₁ (flankAt₁ ok hs t)).1
  rw [← hp] at mp
  have opp : J₀.e.sign = -J₁.e.sign := by
    have := E.other
    cases h0 : J₀.e <;> cases h1 : J₁.e <;> simp_all [End.sign]
  have L := E.scale
  have pos := E.ok₀.pos
  have ap := ok.apart
  unfold MidChord.height₀ MidChord.height₁ at ap
  have o0 := off_bounds E.ok₀ κ
  have o1 := off_bounds E.ok₁ κ
  have p0 := ((o0.2.2 t P hP).1).1
  have b0 := o0.1.2
  cases hQ : J₁.flank κ t with
  | none =>
    have mp' : p ∈ extendedLevel J₁.e (J₁.deep x.D₁) := by
      unfold cutOf at mp
      rw [hQ] at mp
      exact mp
    refine level_not_near J₀.e mp' (d' := -J₁.deep x.D₁) ?_ ?_
    · have s2 : J₁.e.sign * J₁.e.sign = 1 := by cases J₁.e <;> simp [End.sign]
      rw [opp, neg_mul, ← mul_assoc, s2, one_mul]
    · have := (o1.2.1 x.D₁).2
      linarith
  | some Q =>
    have mp' : p ∈ Q.X.gate J₁.e (x.D₁ + Q.off) := by
      unfold cutOf at mp
      rw [hQ] at mp
      exact mp
    obtain ⟨-, hB, hA, -⟩ := flank_facts E.ok₁ hQ
    obtain ⟨w, hw, ew⟩ := mp'
    have hwa : w ∈ Q.X.B.area := by
      obtain ⟨q, hq, rfl⟩ := hw
      exact ⟨q, hq.1, rfl⟩
    have wh : w ∈ half := hB.2.2 hwa
    have ph : p ∈ half := by
      obtain ⟨-, -, -, -, h⟩ := N11_4F.dil_half_pt wh (J₁.e.sign * (x.D₁ + Q.off))
      exact ew ▸ h
    have dp : J₁.e.sign * level p = J₁.e.sign * level w + (x.D₁ + Q.off) := by
      rw [← ew]
      exact N11_4F.depth_dil _ _ wh
    have dw := (N11_4F.depth_box J₁.e hB hA hwa).1
    rw [N11_4F.mem_near_iff _ _ ph, opp, neg_mul, dp, not_lt]
    have q0 := ((o1.2.2 t Q hQ).1).1
    have b1 := o1.1.2
    linarith

/-- A point of the real line on the side away from a ray is not in its closure. -/
theorem not_closure_ray {t : Side} {x : ℝ} (hx : t.sign * x < 0) : pt (x : ℂ) ∉ closure t.physicalRay := by
  intro h
  have o : IsOpen (pt '' {w : ℂ | t.sign * w.re < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)
  have dj : Disjoint (pt '' {w : ℂ | t.sign * w.re < 0}) t.physicalRay := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, k⟩
    have e : (y : ℂ) = w := OnePoint.coe_injective k
    rw [mem_setOf_eq, ← e, Complex.ofReal_re] at hw
    exact lt_asymm hw hy
  exact (dj.closure_right o).notMem_of_mem_left ⟨x, by simpa using hx, rfl⟩ h

/-- A point of the negative side of the launch is not in the closure of the ray of the other side. -/
theorem start_off (e : End) {t t' : Side} (ne : t ≠ t') (ht' : e.turn '' t'.physicalRay = realPt '' Iio 0)
    {p : Sph} (hp : p ∈ e.turn '' (realPt '' Iio 0)) (a : ℝ) :
    dilation (Real.exp a) p ∉ closure t.physicalRay := by
  rw [← ht'] at hp
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hb
  rw [turn_turn_end]
  have sg : t.sign * y < 0 := by
    change 0 < t'.sign * y at hy
    cases t <;> cases t' <;> simp [Side.sign] at ne hy ⊢ <;> linarith
  show pt (((Real.exp a : ℝ) : ℂ) * (y : ℂ)) ∉ closure t.physicalRay
  rw [← Complex.ofReal_mul]
  refine not_closure_ray ?_
  rw [mul_left_comm]
  exact mul_neg_of_pos_of_neg (Real.exp_pos a) sg

theorem trim_move (E : MidChord.Ends J₀ J₁) (a₀ : J₀.allows κ) (a₁ : J₁.allows κ) {x y : MidChord}
    (okx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (oky : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (hy : HalfFlanks y)
    (T : Twin J₀ J₁ κ x y) (t : Side) {q : Sph} (wall : J₀.flank κ t = none → q ∉ closure t.physicalRay)
    (qn : q ∈ J₀.e.near (x.height₀ J₀ κ - 5 * J₀.L)) (hq : q ∈ ((trim J₀ J₁ κ x).2.1 t).trace) :
    q ∈ ((trim J₀ J₁ κ y).2.1 t).trace := by
  have pos := E.ok₀.pos
  have o0 := off_bounds E.ok₀ κ
  cases hP : J₀.flank κ t with
  | none =>
    exfalso
    have h := okx.flanks₀ t
    rw [hP] at h
    have mem : q ∈ closure t.physicalRay :=
      h ⟨trim_sub E a₀ a₁ okx hx t hq, near_mono J₀.e (by linarith) qn⟩
    exact wall hP mem
  | some P =>
    have o2 := ((o0.2.2 t P hP).1).2
    have b0 := o0.1.1
    have deep : q ∈ J₀.e.near (x.D₀ + P.off - 6 * J₀.L) := by
      refine near_mono J₀.e ?_ qn
      unfold MidChord.height₀
      have := ((o0.2.2 t P hP).1).1
      have := o0.1.2
      linarith
    have fx := flankAt₀ okx hx t
    have fy : FlankAt J₀ x.D₀ (y.height₀ J₀ κ) κ t (y.c t) := T.D₀ ▸ flankAt₀ oky hy t
    have c0 := cut_eq E.ok₀ a₀ hP fx fy (T.near₀ t)
    have m0 := cut_mem E.ok₀ a₀ fx
    have m0' := cut_mem E.ok₀ a₀ fy
    have m1 := (cut_mem E.ok₁ a₁ (flankAt₁ okx hx t)).2
    have m1' := (cut_mem E.ok₁ a₁ (flankAt₁ oky hy t)).2
    have far := other_far E a₀ a₁ okx hx t hP
    have far' := other_far E a₀ a₁ oky hy t hP
    rw [← T.D₀] at far'
    have g0 : ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∈ J₀.e.near (x.D₀ + P.off - 6 * J₀.L) := by
      have h := m0.1
      unfold cutOf at h ⊢
      rw [hP] at h ⊢
      exact gate_near E.ok₀ hP _ h
    rw [trim_eq E a₀ a₁ okx hx t] at hq
    rw [trim_eq E a₀ a₁ oky hy t, ← T.D₀, ← c0]
    exact arc_mem E.ok₀ hP fx fy (T.near₀ t) g0 m0.2 (c0 ▸ m0'.2) far m1 far' m1' deep hq

/-- The completion lies `5 L` below the height of the box. -/
theorem compl_near {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) {R : Curve} {z : MidRec}
    (hR : R.trace ⊆ J.e.near (-(5 * J.L))) : compl J κ R z ⊆ J.e.near (z.1.1 + (J.box κ).off - 5 * J.L) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [near_up, show z.1.1 + (J.box κ).off - 5 * J.L - (z.1.1 + (J.box κ).off) = -(5 * J.L) by ring]
  rcases hw with hw | hw
  · exact hR hw
  obtain ⟨-, -, hbox, -, hA, -⟩ := N11_4F.box_facts hJ hκ
  have hA' : (J.box κ).F.box.area ⊆ band 0 (J.L / 2) := hbox ▸ hA
  refine box_near J.e (box_valid hJ hκ).1 hA' (by have := hJ.pos; linarith) ?_
  obtain ⟨u, -, rfl⟩ := hw
  exact ⟨_, vPoint_mem_frame _ _ _, rfl⟩

theorem keyStep (κ : Shape) : KeyStep κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ St _ _ _ x y okx oky hx hy hk R G
  have E := St.ends
  have a₀ := St.allows₀
  have a₁ := St.allows₁
  have T := twin_of_key hk
  set z := trim J₀ J₁ κ x with hz
  set z' := trim J₀ J₁ κ y with hz'
  have z1 : z'.1 = z.1 := by
    show (y.D₀, y.D₁) = (x.D₀, x.D₁)
    rw [T.D₀, T.D₁]
  have z2 : z'.2.2 = z.2.2 := T.cross.symm
  have hc : compl J₀ κ R z' = compl J₀ κ R z := by
    unfold compl
    rw [z1, z2]
  have clt : ∀ t, closing J₀ κ (x₀.c t) x₀.D₀ z'.1.1 t (z'.2.1 t) ∪
        closing J₁ κ (x₀.c t) x₀.D₁ z'.1.2 t (z'.2.1 t) =
      closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪ closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) := by
    have one : ∀ (J : Junction) (D₀ D : ℝ) (t : Side),
        (∀ P, J.flank κ t = some P → cutPoint J.e (z'.2.1 t) = cutPoint J.e (z.2.1 t)) →
        closing J κ (x₀.c t) D₀ D t (z'.2.1 t) = closing J κ (x₀.c t) D₀ D t (z.2.1 t) := by
      intro J D₀ D t h
      unfold closing
      cases hP : J.flank κ t with
      | none => rfl
      | some P =>
        simp only
        rw [h P hP]
    intro t
    rw [z1]
    have px := cutPoint_trim E a₀ a₁ okx hx t
    have py := cutPoint_trim E a₀ a₁ oky hy t
    rw [one J₀ _ _ t fun P hP => ?_, one J₁ _ _ t fun P hP => ?_]
    · rw [hz, hz', py.2, px.2, ← T.D₁]
      exact (cut_eq E.ok₁ a₁ hP (flankAt₁ okx hx t) (T.D₁ ▸ flankAt₁ oky hy t) (T.near₁ t)).symm
    · rw [hz, hz', py.1, px.1, ← T.D₀]
      exact (cut_eq E.ok₀ a₀ hP (flankAt₀ okx hx t) (T.D₀ ▸ flankAt₀ oky hy t) (T.near₀ t)).symm
  have cl : closings J₀ J₁ κ x₀ z' = closings J₀ J₁ κ x₀ z := by
    unfold closings
    exact iUnion_congr clt
  have rays : closingRays J₀ κ x₀ z' = closingRays J₀ κ x₀ z := by
    unfold closingRays
    rw [z1]
  have negs : (⋃ t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0}, ⋃ P ∈ J₀.flank κ t,
      dilation (Real.exp (J₀.e.sign * (z'.1.1 - x₀.D₀))) ''
        endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish) =
      ⋃ t ∈ {t : Side | J₀.e.turn '' t.physicalRay = realPt '' Iio 0}, ⋃ P ∈ J₀.flank κ t,
      dilation (Real.exp (J₀.e.sign * (z.1.1 - x₀.D₀))) ''
        endRay J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish := by
    rw [z1]
  have cn := compl_near (z := z) E.ok₀ a₀ G.near
  have hD : z.1.1 + (J₀.box κ).off = x.height₀ J₀ κ := rfl
  refine ⟨G.near, G.first, G.joinR, ?_, ?_, ?_, ?_, ?_, ?_, G.side, G.simple, ?_, G.bdry, ?_, ?_⟩
  · intro i
    have ex : EqOn (W z i) (phys (x.key J₀ J₁ κ) i) withRails := (St.gates x okx hx).same i
    have ey : EqOn (W z' i) (phys (y.key J₀ J₁ κ) i) withRails := (St.gates y oky hy).same i
    have e : W z' i '' withRails = W z i '' withRails := by
      rw [ex.image_eq, ey.image_eq, hk]
    rw [e, z1]
    exact G.free i
  · rw [hc, disjoint_left]
    rintro q ⟨qc, qh⟩ qt
    rw [mem_iUnion] at qt
    obtain ⟨t, qt⟩ := qt
    have qn : q ∈ J₀.e.near (y.height₀ J₀ κ - 5 * J₀.L) := by
      have := cn qc
      rw [hD] at this
      unfold MidChord.height₀ at this ⊢
      rwa [← T.D₀]
    have dj : Disjoint half (t.physicalRay) := by
      rw [disjoint_left]
      rintro v hv ⟨u, -, rfl⟩
      exact N15_6P.realPt_not_half u hv
    have m := trim_move E a₀ a₁ oky okx hy hx T.symm t
      (fun _ => (dj.closure_right N17_2Far.isOpen_half).notMem_of_mem_left qh) qn qt
    exact disjoint_left.1 G.offFlanks ⟨qc, qh⟩ (mem_iUnion.2 ⟨t, m⟩)
  · rw [hc, cl]
    exact G.once
  · rw [hc, cl, rays]
    exact G.onRay
  · rw [z2]
    exact G.cross
  · rw [hc, z1]
    exact G.edge
  · rw [z2]
    exact G.joint
  · rw [hc, cl, negs]
    exact G.negRay
  · intro ne t mem
    rw [z1, cl] at ne
    set q := dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) R.start with hq
    have s0 : R.start ∈ R.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have wall : J₀.flank κ t = none → q ∉ closure t.physicalRay := by
      intro hn
      obtain ⟨w, hw⟩ : (compl J₀ κ R z ∩ closings J₀ J₁ κ x₀ z ∩ half).Nonempty :=
        ne.mono (inter_subset_inter_left _ (inter_subset_inter_left _ (image_mono subset_union_left)))
      have k := G.negRay hw
      simp only [mem_iUnion] at k
      obtain ⟨t', ht', P, hP, -⟩ := k
      have tt : t ≠ t' := by
        rintro rfl
        rw [hn] at hP
        cases hP
      exact start_off J₀.e tt ht' (G.side ⟨s0, G.first⟩) _
    have qn : q ∈ J₀.e.near (y.height₀ J₀ κ - 5 * J₀.L) := by
      have := cn (show q ∈ compl J₀ κ R z from mem_image_of_mem _ (Or.inl s0))
      rw [hD] at this
      unfold MidChord.height₀ at this ⊢
      rwa [← T.D₀]
    refine G.start ne t ?_
    rw [← hq]
    replace mem : q ∈ flankSet J₀ J₁ κ x₀ z' t := by
      rw [hq, ← show z'.1.1 = z.1.1 by rw [z1]]
      exact mem
    unfold flankSet at mem ⊢
    rcases mem with (m | m) | m
    · exact Or.inl (Or.inl (trim_move E a₀ a₁ oky okx hy hx T.symm t wall qn m))
    · have k : q ∈ closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
          closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) := by
        rw [← clt t]
        exact Or.inl m
      exact k.elim (fun k => Or.inl (Or.inr k)) Or.inr
    · have k : q ∈ closing J₀ κ (x₀.c t) x₀.D₀ z.1.1 t (z.2.1 t) ∪
          closing J₁ κ (x₀.c t) x₀.D₁ z.1.2 t (z.2.1 t) := by
        rw [← clt t]
        exact Or.inr m
      exact k.elim (fun k => Or.inl (Or.inr k)) Or.inr

end Choice

end IGBlueprint.Lib.N11_4
