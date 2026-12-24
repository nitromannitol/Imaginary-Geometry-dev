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

end Choice

end IGBlueprint.Lib.N11_4
