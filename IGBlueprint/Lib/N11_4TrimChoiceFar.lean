import IGBlueprint.Lib.N11_4TrimChoiceConn

/-! # Node 11.4: where the flanks beyond their cuts and the closings lie

For `Finish`: the flank beyond its cut at an end stays shallow there and misses the middle of the `v` side of the
box of the shape `redraw`; the closings lie in the hull, and at their own end their shallow parts miss that box. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

/-- Off a level circle one is deeper than the level, or deeper at the other end than its negative. -/
theorem near_or_near {e e' : End} (h : e' ≠ e) {d : ℝ} {z : Sph} (hz : z ∉ extendedLevel e d) :
    z ∈ e.near d ∨ z ∈ e'.near (-d) := by
  have ee : ∀ f : End, f = e ∨ f = e' := by
    intro f
    revert h
    cases e <;> cases e' <;> cases f <;> simp
  induction z using OnePoint.rec with
  | infty =>
    rcases ee .top with k | k
    · exact Or.inl (k ▸ (near_pole _ d).2 rfl)
    · exact Or.inr (k ▸ (near_pole _ (-d)).2 rfl)
  | coe w =>
    by_cases hw : w = 0
    · subst hw
      rcases ee .bottom with k | k
      · exact Or.inl (k ▸ (near_zero _ d).2 rfl)
      · exact Or.inr (k ▸ (near_zero _ (-d)).2 rfl)
    have s' : e'.sign = -e.sign := by
      revert h
      cases e <;> cases e' <;> simp [End.sign]
    have ss : e.sign * e.sign = 1 := by cases e <;> simp [End.sign]
    have ne : Real.log ‖w‖ ≠ e.sign * d := by
      intro k
      apply hz
      have hl : level ((w : ℂ) : Sph) = e.sign * d := k
      refine ⟨fun H => ?_, fun H => ?_⟩
      · rcases H with H | ⟨-, H⟩
        · exact OnePoint.coe_ne_infty w H
        · exact lt_irrefl _ (hl ▸ H)
      · rcases H with H | ⟨-, H⟩
        · exact hw (OnePoint.coe_injective H)
        · exact lt_irrefl _ (hl ▸ H)
    have ne' : e.sign * Real.log ‖w‖ ≠ d := by
      intro k
      apply ne
      rw [← k, ← mul_assoc, ss, one_mul]
    rcases lt_or_gt_of_ne ne' with k | k
    · refine Or.inr ((near_coe e' (-d) hw).2 ?_)
      rw [s', neg_mul]
      exact neg_lt_neg k
    · exact Or.inl ((near_coe e d hw).2 k)

/-- A chord from the far end does not get deeper than a level before it meets the level. -/
theorem before_level {e : End} {b : Curve} {d s : ℝ} (hb : b.start = e.turn pole) (hs : s ∈ unitInterval)
    (h : ∀ u ∈ Icc 0 s, b.run u ∉ extendedLevel e d) : b.run s ∉ e.near d := by
  intro deep
  obtain ⟨e', he⟩ : ∃ e' : End, e' ≠ e := by
    cases e
    · exact ⟨.top, by decide⟩
    · exact ⟨.bottom, by decide⟩
  have pre : IsPreconnected (b.run '' Icc 0 s) :=
    isPreconnected_Icc.image _ ((N1_2.continuousOn_run b).mono (Icc_subset_Icc le_rfl hs.2))
  have dj : Disjoint (e'.near (-d)) (e.near d) := near_opp he (by simp)
  have sub : b.run '' Icc 0 s ⊆ e'.near (-d) ∪ e.near d := by
    rintro _ ⟨u, hu, rfl⟩
    exact (near_or_near he (h u hu)).symm
  have far : b.run 0 ∈ e'.near (-d) := by
    have e0 : b.run 0 = e.turn pole := hb
    rcases near_or_near he (h 0 ⟨le_rfl, hs.1⟩) with k | k
    · exact absurd k (e0 ▸ finish_not_near e d)
    · exact k
  have := pre.subset_left_of_subset_union (isOpen_endNear _ _) (isOpen_endNear _ _) dj sub
    ⟨_, ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩, far⟩
  exact disjoint_left.1 dj (this ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩) deep

/-! ### The chord read from the far end -/

theorem back_facts {e : End} {c : Curve} (hc : c.Simple) (hh : halfChord c) :
    (e.outward c).rev.Simple ∧ (e.outward c).rev.trace = c.trace ∧ (e.outward c).rev.start = e.turn pole := by
  refine ⟨N14_1.simple_rev (outward_simple hc e), by rw [N14_1.trace_rev_eq, outward_trace], ?_⟩
  have h : (e.outward c).rev.start = (e.outward c).finish := Lib.N1_1J.part_start _ 1 0
  rw [h]
  exact (outward_ends e hh).2

/-- **The flank beyond its cut runs from the far end to its first visit of the cut.** -/
theorem beyond_eq {e : End} {c : Curve} (hc : c.Simple) {Z : Set Sph} {τ : ℝ} (hτ : τ ∈ unitInterval)
    (h0 : τ ≠ 0) (e1 : (e.outward c).rev.firstTime Z = τ) (bs : (e.outward c).rev.Simple)
    (bt : (e.outward c).rev.trace = c.trace) :
    closure (c.trace \ (c.cutTo e Z).trace) = (e.outward c).rev.run '' Icc 0 τ := by
  set b := (e.outward c).rev with hb
  have inj : InjOn b.run unitInterval := bs
  have cut : (c.cutTo e Z).trace = b.run '' Icc τ 1 := by rw [trace_cutTo_simple hc e Z, ← hb, e1]
  have tr : c.trace = b.run '' Icc 0 1 := bt.symm
  have diff : c.trace \ (c.cutTo e Z).trace = b.run '' Ico 0 τ := by
    rw [cut, tr]
    ext q
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      refine ⟨u, ⟨hu.1, lt_of_not_ge fun k => h ⟨u, ⟨k, hu.2⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have u1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans hτ.2⟩
      refine ⟨⟨u, u1, rfl⟩, ?_⟩
      rintro ⟨v, hv, k⟩
      have : v = u := inj ⟨hτ.1.trans hv.1, hv.2⟩ u1 k
      exact absurd (this ▸ hv.1) (not_le.2 hu.2)
  have pos : 0 < τ := hτ.1.lt_of_ne' h0
  have cont : ContinuousOn b.run (Icc 0 τ) := (N1_2.continuousOn_run b).mono (Icc_subset_Icc le_rfl hτ.2)
  rw [diff]
  apply subset_antisymm
  · exact closure_minimal (image_mono Ico_subset_Icc_self) (isCompact_Icc.image_of_continuousOn cont).isClosed
  · have cl : closure (Ico (0 : ℝ) τ) = Icc 0 τ := closure_Ico pos.ne
    have := ContinuousOn.image_closure (s := Ico (0 : ℝ) τ) (cl ▸ cont)
    rwa [cl] at this

/-- The first visit of a closed set which the chord meets at the time `τ` and not before. -/
theorem firstTime_eq {b : Curve} {Z : Set Sph} {τ : ℝ} (hτ : τ ∈ unitInterval) (h : b.run τ ∈ Z)
    (before : ∀ u ∈ Ico 0 τ, b.run u ∉ Z) : b.firstTime Z = τ := by
  unfold Curve.firstTime
  apply IsLeast.csInf_eq
  refine ⟨Or.inr ⟨hτ, h⟩, ?_⟩
  rintro u (rfl | ⟨hu, hZ⟩)
  · exact hτ.2
  · exact le_of_not_gt fun k => before u ⟨hu.1, k⟩ hZ

theorem turn_pole_off (e : End) (h : ℝ) : e.turn pole ∉ atLevel h := by
  intro k
  cases e
  · have t : End.turn .bottom pole = pole := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [t] at k
    exact k.1 (Or.inl rfl)
  · have t : End.turn .top pole = pt 0 := by
      unfold End.turn
      rw [if_neg (by decide), exchange_pole']
    rw [t] at k
    exact k.2 (Or.inl rfl)

/-! ### A flank without a label -/

theorem wall_beyond {J : Junction} {κ : Shape} {t : Side} (hP : J.flank κ t = none) {D : ℝ} {c : Curve}
    (hc : c.Simple) (hh : halfChord c) :
    ∃ τ ∈ unitInterval, τ ≠ 0 ∧ (c.cutTo J.e (cutOf J κ t D)).finish = (J.e.outward c).rev.run τ ∧
      closure (c.trace \ (c.cutTo J.e (cutOf J κ t D)).trace) = (J.e.outward c).rev.run '' Icc 0 τ ∧
      Disjoint ((J.e.outward c).rev.run '' Icc 0 τ) (J.e.near (J.deep D)) := by
  have eZ : cutOf J κ t D = extendedLevel J.e (J.deep D) := by
    unfold cutOf
    rw [hP]
  obtain ⟨bs, bt, b0⟩ := back_facts (e := J.e) hc hh
  set b := (J.e.outward c).rev with hb
  set Z := extendedLevel J.e (J.deep D) with hZ
  have Zc : IsClosed Z := N14_1.isClosed_atLevel _
  have meets : (b.trace ∩ Z).Nonempty := bt ▸ N14_1.trace_meets_level hh.1 hh.2.1 _
  set τ := b.firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem b Z
  have on : b.run τ ∈ Z := run_firstTime_closed Zc meets
  have before : ∀ u ∈ Ico 0 τ, b.run u ∉ Z := fun u hu k => by
    have : τ ≤ u := by
      rw [hτ]
      exact csInf_le ⟨0, by
        rintro v (rfl | hv)
        exacts [zero_le_one, hv.1.1]⟩ (Or.inr ⟨⟨hu.1, hu.2.le.trans τ01.2⟩, k⟩)
    exact absurd hu.2 (not_lt.2 this)
  have h0 : τ ≠ 0 := by
    intro k
    have e0 : b.run τ = J.e.turn pole := by
      rw [k]
      exact b0
    have h1 := e0 ▸ on
    exact turn_pole_off J.e _ h1
  have fin : (c.cutTo J.e Z).finish = b.run τ := by
    show (b.after (b.through Z)).rev.finish = _
    rw [N14_1.after_through_simple bs Z, rev_finish']
    exact Lib.N1_1J.part_start _ _ _
  refine ⟨τ, τ01, h0, eZ ▸ fin, ?_, ?_⟩
  · rw [eZ]
    exact beyond_eq hc τ01 h0 rfl bs bt
  · have open' : Disjoint (b.run '' Ico 0 τ) (J.e.near (J.deep D)) := by
      rw [disjoint_left]
      rintro _ ⟨u, hu, rfl⟩
      exact before_level b0 ⟨hu.1, hu.2.le.trans τ01.2⟩ fun v hv => before v ⟨hv.1, hv.2.trans_lt hu.2⟩
    have pos : 0 < τ := τ01.1.lt_of_ne' h0
    have cl : closure (Ico (0 : ℝ) τ) = Icc 0 τ := closure_Ico pos.ne
    have cont : ContinuousOn b.run (Icc 0 τ) := (N1_2.continuousOn_run b).mono (Icc_subset_Icc le_rfl τ01.2)
    have sub := ContinuousOn.image_closure (s := Ico (0 : ℝ) τ) (cl ▸ cont)
    rw [cl] at sub
    exact (open'.closure_left (isOpen_endNear _ _)).mono_left sub

/-! ### A flank with a label -/

theorem undil (x : ℝ) (w : Sph) : dilation (Real.exp x) (dilation (Real.exp (-x)) w) = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe q =>
    change (((Real.exp x : ℂ) * ((Real.exp (-x) : ℂ) * q) : ℂ) : Sph) = (q : Sph)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **A labelled flank beyond its cut.**  The cut point is on the middle of the `v` side of the label box, and in
the coordinates of the label the part beyond it is on a declared central arc or stays `15 L` below. -/
theorem label_beyond {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {D H : ℝ} {c : Curve} (hc : c.Simple) (hh : halfChord c) (hok : J.flankOK (J.flank κ t) t D H c) :
    ∃ τ ∈ unitInterval, τ ≠ 0 ∧ (c.cutTo J.e (cutOf J κ t D)).finish = (J.e.outward c).rev.run τ ∧
      closure (c.trace \ (c.cutTo J.e (cutOf J κ t D)).trace) = (J.e.outward c).rev.run '' Icc 0 τ ∧
      (c.cutTo J.e (cutOf J κ t D)).finish ∈ dilation (Real.exp (J.e.sign * (D + P.off))) '' vMid P.X.B ∧
      ∃ m ∈ P.K, ∀ u ∈ Icc 0 τ,
        dilation (Real.exp (-(J.e.sign * (D + P.off)))) ((J.e.outward c).rev.run u) ∈ m.trace ∨
        dilation (Real.exp (-(J.e.sign * (D + P.off)))) ((J.e.outward c).rev.run u) ∉ J.e.near (-(15 * J.L)) := by
  have eZ : cutOf J κ t D = P.X.gate J.e (D + P.off) := by
    unfold cutOf
    rw [hP]
  have Zc : IsClosed (cutOf J κ t D) := isClosed_cutOf (flankBoxes hJ κ) t D
  have meets := meets_cutOf (J := J) (κ := κ) (t := t) hh hok
  rw [eZ] at Zc meets ⊢
  obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
  rw [hP] at hok
  obtain ⟨huses, hstart⟩ := hok
  obtain ⟨bs, bt, b0⟩ := back_facts (e := J.e) hc hh
  set d := D + P.off with hd
  set a := J.e.outward c with ha
  set b := a.rev with hb
  set z := zoomEnd J.e d c with hz
  set b' := J.e.outward z with hb'
  set g := dilation (Real.exp (-(J.e.sign * d))) with hg
  set g' := dilation (Real.exp (J.e.sign * d)) with hg'
  set Z := P.X.gate J.e d with hZ
  have inv : ∀ w, g' (g w) = w := undil _
  have inv' : ∀ w, g (g' w) = w := fun w => by
    have := undil (-(J.e.sign * d)) w
    rwa [neg_neg] at this
  have gc : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gc' : Continuous g' := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have gi' : Function.Injective g' := (N14_2.dilationHomeo (Real.exp_pos _)).injective
  have e : b' = a.map g := outward_zoom J.e d c
  have bs' : b'.Simple := outward_simple huses.2.1 J.e
  have bt' : b'.trace = g '' c.trace := by rw [e, N30_2Trace.trace_map a gc, ha, outward_trace]
  have b0' : b'.start = g a.start := e ▸ N62_6Fin.start_map' gc.continuousOn
  set τ := b.firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := N15_3G1Cut.firstTime_mem b Z
  have on : b.run τ ∈ Z := run_firstTime_closed Zc (bt ▸ meets)
  have first : ∀ w ∈ unitInterval, b.run w ∈ Z → τ ≤ w := fun w hw k => by
    rw [hτ]
    exact csInf_le ⟨0, by
      rintro v (rfl | hv)
      exacts [zero_le_one, hv.1.1]⟩ (Or.inr ⟨hw, k⟩)
  have h0 : τ ≠ 0 := by
    intro k
    have e0 : b.run τ = J.e.turn pole := by
      rw [k]
      exact b0
    obtain ⟨y, hy, ey⟩ := e0 ▸ on
    have ya : y ∈ P.X.B.area := by
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨q, hq.1, rfl⟩
    have yn : y ∈ J.e.near (-J.L) := box_near J.e hB hA (by linarith [hJ.pos]) ya
    apply finish_not_near J.e (d - J.L)
    rw [← ey, near_up, show d - J.L - d = -J.L by ring]
    exact yn
  have fin : (c.cutTo J.e Z).finish = b.run τ := by
    show (b.after (b.through Z)).rev.finish = _
    rw [N14_1.after_through_simple bs Z, rev_finish']
    exact Lib.N1_1J.part_start _ _ _
  obtain ⟨T, r0, cc, -, hσv⟩ := N11_3Fin.exists_cut hB b'
  have hz' := N11_3Fin.run_cont b'
  have r01 : r0 ∈ unitInterval := ⟨cc.σ_mem.1, cc.σ_mem.2.trans cc.T_mem.2⟩
  have hf : P.X.B.fromV b' = b'.part r0 1 := by
    change P.X.B.fromV b' = N11_3Fin.seg b'.run r0 1
    unfold EndBox.fromV
    rw [cc.toV]
    have h := N11_3Fin.seg_after (F := b'.run) hz' N11_3Fin.I0 N11_3Fin.I1 r01
    rw [← N11_3Fin.seg_run b', show (0 : ℝ) + (1 - 0) * r0 = r0 by ring] at h
    exact h
  have ft : (P.X.B.fromV b').trace = b'.run '' Icc r0 1 := by
    rw [hf]
    exact N11_4F.part_trace_eq b' r01 N11_3Fin.I1 r01.2
  have main : ∀ u ∈ Icc 0 τ, g (b.run u) ∈ (P.X.B.fromV b').trace := by
    intro u hu
    have u01 : u ∈ unitInterval := ⟨hu.1, hu.2.trans τ01.2⟩
    have bu : b.run u ∈ c.trace := bt ▸ ⟨u, u01, rfl⟩
    obtain ⟨s', hs', es⟩ : g (b.run u) ∈ b'.trace := bt' ▸ ⟨_, bu, rfl⟩
    rw [ft]
    refine ⟨s', ⟨?_, hs'.2⟩, es⟩
    by_contra k
    rw [not_le] at k
    have qv := hσv (hs'.1.trans_lt k)
    set C := g' '' (b'.run '' Icc 0 s') with hC
    have pC : IsPreconnected C := (isPreconnected_Icc.image _
      ((N1_2.continuousOn_run b').mono (Icc_subset_Icc le_rfl hs'.2))).image _ gc'.continuousOn
    have sC : C ⊆ b.trace := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨y, hy, ey⟩ : b'.run v ∈ g '' c.trace := bt' ▸ ⟨v, ⟨hv.1, hv.2.trans hs'.2⟩, rfl⟩
      rw [← ey, inv, bt]
      exact hy
    have c1 : b.run 1 ∈ C := by
      refine ⟨b'.run 0, ⟨0, ⟨le_rfl, hs'.1⟩, rfl⟩, ?_⟩
      show g' b'.start = b.finish
      rw [b0', inv]
      exact (rev_finish' a).symm
    have cu : b.run u ∈ C := ⟨b'.run s', ⟨s', ⟨hs'.1, le_rfl⟩, rfl⟩, by rw [es, inv]⟩
    have sub := sub_min bs pC sC u01 N11_3Fin.I1 cu c1
    obtain ⟨w, hw, ew⟩ : g' (b'.run r0) ∈ b.trace := by
      obtain ⟨y, hy, ey⟩ : b'.run r0 ∈ g '' c.trace := bt' ▸ ⟨r0, r01, rfl⟩
      rw [← ey, inv, bt]
      exact hy
    have τw : τ ≤ w := first w hw (ew ▸ ⟨_, qv, rfl⟩)
    have wm : w ∈ uIcc u 1 := by
      rw [uIcc_of_le u01.2]
      exact ⟨hu.2.trans τw, hw.2⟩
    obtain ⟨y, ⟨v, hv, rfl⟩, ey⟩ := sub ⟨w, wm, rfl⟩
    have vr : v = r0 := bs' ⟨hv.1, hv.2.trans hs'.2⟩ r01 (gi' (ey.trans ew))
    exact absurd (vr ▸ hv.2) (not_le.2 k)
  have mid : g (b.run τ) ∈ vMid P.X.B := by
    have qv : g (b.run τ) ∈ P.X.B.v := by
      obtain ⟨y, hy, ey⟩ := on
      rw [← ey]
      change g (g' y) ∈ P.X.B.v
      rw [inv']
      exact hy
    obtain ⟨s, hs, es⟩ := ft ▸ main τ ⟨τ01.1, le_rfl⟩
    have pas := huses.2.2.1
    have sI : s ∈ unitInterval := ⟨r01.1.trans hs.1, hs.2⟩
    rcases le_or_gt s T with k | k
    · have qc : g (b.run τ) ∈ (P.X.B.crossing b').trace := by
        rw [cc.cross]
        change _ ∈ (b'.part r0 T).trace
        rw [N11_4F.part_trace_eq b' r01 cc.T_mem cc.σ_mem.2]
        exact ⟨s, ⟨hs.1, k⟩, es⟩
      obtain ⟨y1, ⟨hy1, -⟩, e1⟩ := pas.2.1.2.2.2.1 qc
      obtain ⟨y0, ⟨hy0, r0⟩, e0⟩ := qv
      have : y1 = y0 := hB.2.1 hy1.1 hy0 (e1.trans e0.symm)
      exact ⟨y0, ⟨hy0, r0, this ▸ hy1.2.le⟩, e0⟩
    · have qw : g (b.run τ) ∈ (P.X.B.fromW b').trace := by
        rw [cc.fromW]
        change _ ∈ (b'.part T 1).trace
        rw [N11_4F.part_trace_eq b' cc.T_mem N11_3Fin.I1 cc.T_mem.2]
        exact ⟨s, ⟨k.le, hs.2⟩, es⟩
      exact absurd qv (disjoint_left.1 pas.2.2.2 qw)
  refine ⟨τ, τ01, h0, fin, beyond_eq hc τ01 h0 rfl bs bt, ⟨_, mid, by rw [fin, inv]⟩, ?_⟩
  obtain ⟨t1, ht1, hm, -, haft⟩ := hstart
  refine ⟨_, hm, fun u hu => ?_⟩
  change g (b.run u) ∈ ((P.X.B.fromV b').part 0 t1).trace ∨ g (b.run u) ∉ J.e.near (-(15 * J.L))
  obtain ⟨v, hv, ev⟩ := main u hu
  change (P.X.B.fromV b').run v = g (b.run u) at ev
  rcases le_or_gt v t1 with k | k
  · left
    rw [N11_4F.part_trace_eq _ N11_3Fin.I0 ht1 ht1.1]
    exact ⟨v, ⟨hv.1, k⟩, ev⟩
  · right
    exact ev ▸ haft v ⟨k.le, hv.2⟩

/-- A labelled flank beyond its cut does not come within `5 L` above the gate. -/
theorem label_far {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece} (hP : J.flank κ t = some P)
    {D H : ℝ} {c : Curve} (hc : c.Simple) (hh : halfChord c) (hok : J.flankOK (J.flank κ t) t D H c) :
    Disjoint (closure (c.trace \ (c.cutTo J.e (cutOf J κ t D)).trace)) (J.e.near (D + P.off + 5 * J.L)) := by
  obtain ⟨τ, -, -, -, ebey, -, m, hm, cen⟩ := label_beyond hJ hP hc hh hok
  obtain ⟨-, -, -, hK⟩ := flank_facts hJ hP
  rw [ebey, disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ deep
  have deep' : dilation (Real.exp (-(J.e.sign * (D + P.off)))) ((J.e.outward c).rev.run u) ∈
      J.e.near (5 * J.L) := by
    rw [near_dil, add_comm]
    exact deep
  rcases cen u hu with k | k
  · exact disjoint_left.1 (hK m hm).1 k (subset_closure deep')
  · exact k (near_mono J.e (by linarith [hJ.pos]) deep')

theorem start_near (e : End) (d : ℝ) : e.turn (pt 0) ∈ e.near d := by
  cases e
  · have t : End.turn .bottom (pt 0) = pt 0 := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [t, near_zero]
  · have t : End.turn .top (pt 0) = pole := by
      unfold End.turn
      rw [if_neg (by decide)]
      exact exchange_zero'
    rw [t, near_pole]

theorem level_near (e : End) {d d' : ℝ} (h : d' < d) {z : Sph} (hz : z ∈ extendedLevel e d) : z ∈ e.near d' := by
  change z ∈ atLevel (e.sign * d) at hz
  have s2 : e.sign * e.sign = 1 := by cases e <;> simp [End.sign]
  induction z using OnePoint.rec with
  | infty => exact absurd (Or.inl rfl : high (e.sign * d) OnePoint.infty) hz.1
  | coe w =>
    have w0 : w ≠ 0 := fun k => hz.2 (Or.inl (by rw [k]; rfl))
    have hl : Real.log ‖w‖ = e.sign * d := by
      have ne1 : (w : Sph) ≠ pole := OnePoint.coe_ne_infty w
      have ne0 : (w : Sph) ≠ pt 0 := fun k => w0 (OnePoint.coe_injective k)
      have l1 : ¬ e.sign * d < level (w : Sph) := fun k => hz.1 (Or.inr ⟨ne0, k⟩)
      have l2 : ¬ level (w : Sph) < e.sign * d := fun k => hz.2 (Or.inr ⟨ne1, k⟩)
      exact le_antisymm (not_lt.1 l1) (not_lt.1 l2)
    rw [near_coe e d' w0, hl, ← mul_assoc, s2, one_mul]
    exact h

/-! ### Both kinds of flank -/

theorem beyond_facts {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {D H : ℝ} {c : Curve}
    (hc : c.Simple) (hh : halfChord c) (hok : J.flankOK (J.flank κ t) t D H c) :
    ∃ τ ∈ unitInterval, τ ≠ 0 ∧ (c.cutTo J.e (cutOf J κ t D)).finish = (J.e.outward c).rev.run τ ∧
      closure (c.trace \ (c.cutTo J.e (cutOf J κ t D)).trace) = (J.e.outward c).rev.run '' Icc 0 τ := by
  cases hP : J.flank κ t with
  | none =>
    obtain ⟨τ, h1, h2, h3, h4, -⟩ := wall_beyond (D := D) hP hc hh
    exact ⟨τ, h1, h2, h3, h4⟩
  | some P =>
    obtain ⟨τ, h1, h2, h3, h4, -⟩ := label_beyond hJ hP hc hh hok
    exact ⟨τ, h1, h2, h3, h4⟩

/-! ### The ray of a wall -/

theorem ray_level (s : Side) {h : ℝ} {z : Sph} (hz : z ∈ closure s.physicalRay) (zl : z ∈ atLevel h) :
    z = (((s.sign * Real.exp h : ℝ) : ℂ) : Sph) := by
  set A : Set ℂ := {w | w.im = 0 ∧ 0 ≤ s.sign * w.re} with hA
  have Ac : IsClosed A :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have cl : IsClosed (insert (OnePoint.infty : Sph) ((fun w : ℂ => (w : Sph)) '' A)) := by
    rw [OnePoint.isClosed_iff_of_mem (mem_insert _ _)]
    have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' insert OnePoint.infty ((fun w : ℂ => (w : Sph)) '' A) = A := by
      ext w
      constructor
      · rintro (k | ⟨v, hv, k⟩)
        · exact absurd k (OnePoint.coe_ne_infty w)
        · exact OnePoint.coe_injective k ▸ hv
      · exact fun k => Or.inr ⟨w, k, rfl⟩
    rw [e]
    exact Ac
  have sub : s.physicalRay ⊆ insert (OnePoint.infty : Sph) ((fun w : ℂ => (w : Sph)) '' A) := by
    rintro _ ⟨u, hu, rfl⟩
    exact Or.inr ⟨(u : ℂ), ⟨Complex.ofReal_im u, by rw [Complex.ofReal_re]; exact le_of_lt hu⟩, rfl⟩
  rcases closure_minimal sub cl hz with k | ⟨w, ⟨wi, wr⟩, rfl⟩
  · exact absurd (Or.inl k : high h z) zl.1
  have w0 : w ≠ 0 := fun k => zl.2 (Or.inl (by rw [k]; rfl))
  have hl : Real.log ‖w‖ = h := by
    have ne1 : (w : Sph) ≠ pole := OnePoint.coe_ne_infty w
    have ne0 : (w : Sph) ≠ pt 0 := fun k => w0 (OnePoint.coe_injective k)
    have l1 : ¬ h < level (w : Sph) := fun k => zl.1 (Or.inr ⟨ne0, k⟩)
    have l2 : ¬ level (w : Sph) < h := fun k => zl.2 (Or.inr ⟨ne1, k⟩)
    exact le_antisymm (not_lt.1 l1) (not_lt.1 l2)
  have nw : ‖w‖ = Real.exp h := by rw [← hl, Real.exp_log (norm_pos_iff.2 w0)]
  have we : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [wi])
  have nr : ‖w‖ = |w.re| := by
    conv_lhs => rw [we]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have ss : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have re : w.re = s.sign * Real.exp h := by
    rw [← nw, nr]
    rcases ss with k | k <;> rw [k] at wr ⊢
    · rw [one_mul, abs_of_nonneg (by linarith)]
    · rw [abs_of_nonpos (by linarith)]
      ring
  show (w : Sph) = _
  rw [we, re]

/-- A flank without a label stays deep until it meets the level of the cut. -/
theorem wall_first {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} (hP : J.flank κ t = none) {D : ℝ}
    {c : Curve} (hc : c.Simple) (hh : halfChord c)
    (hok : J.flankOK (J.flank κ t) t D (D + (J.box κ).off) c) {s0 s1 : ℝ} (h0 : s0 ∈ unitInterval)
    (h1 : s1 ∈ unitInterval) (h : s1 < s0) (on : (J.e.outward c).run s0 ∈ extendedLevel J.e (J.deep D)) :
    (J.e.outward c).run s1 ∈ J.e.near (J.deep D) := by
  rw [hP] at hok
  replace hok : c.trace ∩ J.e.near (D + (J.box κ).off - 20 * J.L) ⊆ closure t.physicalRay := hok
  set a := J.e.outward c with ha
  have as' : a.Simple := outward_simple hc J.e
  have deeper : D + (J.box κ).off - 20 * J.L < J.deep D := by
    have := ((off_bounds hJ κ).2.1 D).2
    linarith [hJ.pos]
  have inray : ∀ s ∈ unitInterval, a.run s ∈ extendedLevel J.e (J.deep D) →
      a.run s = (((t.sign * Real.exp (J.e.sign * J.deep D) : ℝ) : ℂ) : Sph) := by
    intro s hs k
    refine ray_level t (hok ⟨?_, level_near J.e deeper k⟩) k
    rw [← outward_trace J.e c]
    exact ⟨s, hs, rfl⟩
  by_contra k
  obtain ⟨e', he⟩ : ∃ e' : End, e' ≠ J.e := by
    cases J.e
    · exact ⟨.top, by decide⟩
    · exact ⟨.bottom, by decide⟩
  obtain ⟨s2, hs2, on2⟩ : ∃ s2 ∈ Icc 0 s1, a.run s2 ∈ extendedLevel J.e (J.deep D) := by
    by_contra none
    push Not at none
    have pre : IsPreconnected (a.run '' Icc 0 s1) :=
      isPreconnected_Icc.image _ ((N1_2.continuousOn_run a).mono (Icc_subset_Icc le_rfl h1.2))
    have dj : Disjoint (J.e.near (J.deep D)) (e'.near (-J.deep D)) := (near_opp he (by simp)).symm
    have sub : a.run '' Icc 0 s1 ⊆ J.e.near (J.deep D) ∪ e'.near (-J.deep D) := by
      rintro _ ⟨u, hu, rfl⟩
      exact near_or_near he (none u hu)
    have start : a.run 0 ∈ J.e.near (J.deep D) := by
      have e0 : a.run 0 = J.e.turn (pt 0) := (outward_ends J.e hh).1
      rw [e0]
      exact start_near J.e _
    have := pre.subset_left_of_subset_union (isOpen_endNear _ _) (isOpen_endNear _ _) dj sub
      ⟨_, ⟨0, ⟨le_rfl, h1.1⟩, rfl⟩, start⟩
    exact k (this ⟨s1, ⟨h1.1, le_rfl⟩, rfl⟩)
  have s2I : s2 ∈ unitInterval := ⟨hs2.1, hs2.2.trans h1.2⟩
  have : s2 = s0 := as' s2I h0 ((inray s2 s2I on2).trans (inray s0 h0 on).symm)
  linarith [hs2.2]

/-! ### The trimmed flanks -/

/-- **A trimmed flank lies on the part of the flank beyond its cut at the first end.** -/
theorem trim_beyond {J₀ J₁ : Junction} (E : MidChord.Ends J₀ J₁) {κ : Shape} (a₀ : J₀.allows κ) (a₁ : J₁.allows κ)
    {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : MidChord} (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) : ((trim J₀ J₁ κ x).2.1 t).trace ⊆ beyond J₀ κ x t := by
  have f0 := flankAt₀ ok hs t
  have f1 := flankAt₁ ok hs t
  have c0 := cut_mem E.ok₀ a₀ f0
  have c1 := cut_mem E.ok₁ a₁ f1
  obtain ⟨τ, τ01, -, fin, ebey⟩ := beyond_facts E.ok₀ f0.simple f0.chord f0.ok
  obtain ⟨i, hi, j, hj, ei, ej, tb⟩ := between_trace (x.c t) c0.2 c1.2
  rw [trim_eq E a₀ a₁ ok hs t, tb]
  set c := x.c t with hc
  set a := J₀.e.outward c with ha
  set b := a.rev with hb
  have as' : a.Simple := outward_simple f0.simple J₀.e
  have at' : a.trace = c.trace := outward_trace J₀.e c
  have eC : beyond J₀ κ x t = b.run '' Icc 0 τ := ebey
  have pC : IsPreconnected (beyond J₀ κ x t) := by
    rw [eC]
    exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run b).mono (Icc_subset_Icc le_rfl τ01.2))
  have sC : beyond J₀ κ x t ⊆ c.trace := by
    rw [eC]
    rintro _ ⟨u, hu, rfl⟩
    have : b.run u ∈ b.trace := ⟨u, ⟨hu.1, hu.2.trans τ01.2⟩, rfl⟩
    rwa [hb, N14_1.trace_rev_eq, at'] at this
  have p0 : (c.cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∈ beyond J₀ κ x t := by
    rw [eC, fin]
    exact ⟨τ, ⟨τ01.1, le_rfl⟩, rfl⟩
  have far : a.run 1 ∈ beyond J₀ κ x t := by
    rw [eC]
    exact ⟨0, ⟨le_rfl, τ01.1⟩, Lib.N1_1J.part_start _ 1 0⟩
  have p1 : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ beyond J₀ κ x t := by
    obtain ⟨s0, h0, e0⟩ : (c.cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∈ a.trace := at'.symm ▸ c0.2
    obtain ⟨s1, h1, e1⟩ : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ a.trace := at'.symm ▸ c1.2
    have sub := sub_min as' pC (at'.symm ▸ sC) h0 N11_3Fin.I1 (e0 ▸ p0) far
    rcases le_or_gt s0 s1 with k | k
    · exact e1 ▸ sub ⟨s1, by rw [uIcc_of_le h0.2]; exact ⟨k, h1.2⟩, rfl⟩
    exfalso
    have ne : J₁.e ≠ J₀.e := E.other.symm
    have L := E.scale
    have pos := E.ok₀.pos
    have ap := ok.apart
    unfold MidChord.height₀ MidChord.height₁ at ap
    have o0 := off_bounds E.ok₀ κ
    have o1 := off_bounds E.ok₁ κ
    cases hP : J₀.flank κ t with
    | none =>
      have on : a.run s0 ∈ extendedLevel J₀.e (J₀.deep x.D₀) := by
        have h := c0.1
        have eZ : cutOf J₀ κ t x.D₀ = extendedLevel J₀.e (J₀.deep x.D₀) := by
          unfold cutOf
          rw [hP]
        rw [e0]
        exact eZ ▸ h
      have deep := wall_first E.ok₀ hP f0.simple f0.chord f0.ok h0 h1 k on
      rw [e1] at deep
      have d0 := (o0.2.1 x.D₀).2
      have d1 := (o1.2.1 x.D₁).2
      have b0 := o0.1.2
      have b1 := o1.1.2
      cases hQ : J₁.flank κ t with
      | none =>
        have mp : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ extendedLevel J₁.e (J₁.deep x.D₁) := by
          have h := c1.1
          have eZ : cutOf J₁ κ t x.D₁ = extendedLevel J₁.e (J₁.deep x.D₁) := by
            unfold cutOf
            rw [hQ]
          exact eZ ▸ h
        have opp : J₀.e.sign = -J₁.e.sign := by
          have := E.other
          cases h0 : J₀.e <;> cases h1 : J₁.e <;> simp_all [End.sign]
        refine level_not_near J₀.e mp (d' := -J₁.deep x.D₁) ?_ ?_ deep
        · have s2 : J₁.e.sign * J₁.e.sign = 1 := by cases J₁.e <;> simp [End.sign]
          rw [opp, neg_mul, ← mul_assoc, s2, one_mul]
        · linarith
      | some Q =>
        have mp : (c.cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ Q.X.gate J₁.e (x.D₁ + Q.off) := by
          have h := c1.1
          have eZ : cutOf J₁ κ t x.D₁ = Q.X.gate J₁.e (x.D₁ + Q.off) := by
            unfold cutOf
            rw [hQ]
          exact eZ ▸ h
        have q0 := ((o1.2.2 t Q hQ).1).1
        have m1 := o1.2.1 x.D₁
        have near1 := gate_near E.ok₁ hQ _ mp
        refine disjoint_left.1 (near_opp ne (a := J₀.deep x.D₀) (b := x.D₁ + Q.off - 6 * J₁.L) ?_) near1 deep
        have m0 := (o0.2.1 x.D₀).1
        have b0' := o0.1.1
        have b1' := o1.1.1
        linarith
    | some P =>
      have far1 := other_far E a₀ a₁ ok hs t hP
      rw [← hc, ← e1] at far1
      have late := flank_late E.ok₀ hP f0.simple f0.chord f0.ok h1 h0 k.le far1
      apply late
      have h := c0.1
      have eZ : cutOf J₀ κ t x.D₀ = P.X.gate J₀.e (x.D₀ + P.off) := by
        unfold cutOf
        rw [hP]
      change a.run s0 ∈ _
      rw [e0]
      exact gate_near E.ok₀ hP _ (eZ ▸ h)
  exact sub_min f0.simple pC sC hi hj (ei ▸ p0) (ej ▸ p1)

/-! ### The start of the path -/

theorem dil_add (a b : ℝ) (w : Sph) :
    dilation (Real.exp a) (dilation (Real.exp b) w) = dilation (Real.exp (a + b)) w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe q =>
    change (((Real.exp a : ℂ) * ((Real.exp b : ℂ) * q) : ℂ) : Sph) = (((Real.exp (a + b) : ℂ) * q : ℂ) : Sph)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]

/-- **The middle of the `v` side of the middle box is off both flanks beyond their cuts.**  A flank along the wall
is deep nowhere off the wall ray, and a labelled flank is on an arc which keeps off the middle box
(`Central.mixed`). -/
theorem start_beyond {J : Junction} (hJ : J.OK) (t : Side) {D : ℝ} {c : Curve} (hc : c.Simple) (hh : halfChord c)
    (hok : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) (hK : (J.box .redraw).K.Nonempty)
    {w : Sph} (hw : w ∈ vMid (J.box .redraw).F.box)
    (hq : dilation (Real.exp (J.e.sign * (D + (J.box .redraw).off))) w ∈ half) :
    dilation (Real.exp (J.e.sign * (D + (J.box .redraw).off))) w ∉
      closure (c.trace \ (c.cutTo J.e (cutOf J .redraw t D)).trace) := by
  obtain ⟨-, -, eB, -, hA, -⟩ := box_facts hJ (κ := .redraw) trivial
  have hB : (J.box .redraw).X.B.valid := eB ▸ (box_valid hJ (κ := .redraw) trivial).1
  have wa : w ∈ (J.box .redraw).X.B.area := by
    rw [eB] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨z, hz.1, rfl⟩
  have pos := hJ.pos
  have deep : w ∈ J.e.near (-J.L) := box_near J.e hB hA (by linarith) wa
  set H := D + (J.box .redraw).off with hH
  set q₀ := dilation (Real.exp (J.e.sign * H)) w with hq₀
  intro mem
  cases hP : J.flank .redraw t with
  | none =>
    obtain ⟨τ, τ01, -, -, ebey, -⟩ := wall_beyond (D := D) hP hc hh
    have qc : q₀ ∈ c.trace := by
      rw [ebey] at mem
      obtain ⟨u, hu, e⟩ := mem
      have : (J.e.outward c).rev.run u ∈ (J.e.outward c).rev.trace := ⟨u, ⟨hu.1, hu.2.trans τ01.2⟩, rfl⟩
      rw [N14_1.trace_rev_eq, outward_trace] at this
      exact e ▸ this
    have qn : q₀ ∈ J.e.near (H - 20 * J.L) := by
      rw [hq₀, near_up]
      exact near_mono J.e (by linarith) deep
    rw [hP] at hok
    exact not_half_closure_ray t hq (hok ⟨qc, qn⟩)
  | some P =>
    have wall : J.e.wallValue (J.p.wall t) ≠ 0 ∧ P = J.edgePiece t := by
      simp only [Junction.flank] at hP
      split at hP
      · exact ⟨by assumption, (Option.some.inj hP).symm⟩
      · exact absurd hP (by simp)
    obtain ⟨hwall, rfl⟩ := wall
    obtain ⟨τ, -, -, -, ebey, -, y, hy, far⟩ := label_beyond (D := D) (H := H) hJ hP hc hh hok
    rw [ebey] at mem
    obtain ⟨u, hu, e⟩ := mem
    set m : ℝ := (J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L with hm
    have eg : dilation (Real.exp (-(J.e.sign * (D + (J.edgePiece t).off)))) q₀
        = dilation (Real.exp (J.e.sign * m)) w := by
      rw [hq₀, dil_add]
      congr 2
      change -(J.e.sign * (D + ((max J.a J.b : ℕ) : ℝ) * J.L)) + J.e.sign * (D + (J.a : ℝ) * J.L)
        = J.e.sign * m
      rw [hm]
      ring
    have k := far u hu
    rw [e, eg] at k
    rcases k with k | k
    · obtain ⟨x, hx⟩ := hK
      have mixed := (hJ.central.mixed J.i J.h J.j J.a J.b hJ.fits t hwall x hx y hy).2.2.2.2.2
      refine disjoint_left.1 mixed k ⟨w, ?_, rfl⟩
      exact wa
    · apply k
      rw [near_up]
      refine near_mono J.e ?_ deep
      have h0 : (0 : ℝ) ≤ (J.a : ℝ) * J.L := mul_nonneg (Nat.cast_nonneg _) pos.le
      have h1 : ((max J.a J.b : ℕ) : ℝ) * J.L ≤ 1 * J.L := by
        refine mul_le_mul_of_nonneg_right ?_ pos.le
        exact_mod_cast max_le hJ.small.1 hJ.small.2.1
      rw [hm]
      linarith

end Choice

end IGBlueprint.Lib.N11_4
