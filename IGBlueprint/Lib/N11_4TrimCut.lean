import IGBlueprint.Lib.N11_4TrimHang
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N6_3Iso

/-!
# Node 11.4: the cuts of the flanks of a real chord land on the gates

The flank of a chord which is compared, and the flank of the fixed chord, visit the gates of their
labels, so the last visit is on the gate, and the trimmed flank starts and ends at the last visits.
A flank without a label is cut on the wall.  Hence the closed-up flanks of the record of a real chord
hang from the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2

theorem run_firstTime_closed {c : Curve} {Z : Set Sph} (hZ : IsClosed Z)
    (h : (c.trace ∩ Z).Nonempty) : c.run (c.firstTime Z) ∈ Z := by
  set S := {t ∈ unitInterval | c.run t ∈ Z} with hS
  have hc : IsCompact S := by
    have : IsClosed S := (N1_2.continuousOn_run c).preimage_isClosed_of_isClosed isClosed_Icc hZ
    exact isCompact_Icc.of_isClosed_subset this fun t ht => ht.1
  have hne : S.Nonempty := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hZt⟩ := h
    exact ⟨t, ht, hZt⟩
  have hm := hc.isClosed.csInf_mem hne hc.bddBelow
  have e : c.firstTime Z = sInf S := by
    show sInf (insert 1 S) = sInf S
    rw [csInf_insert hc.bddBelow hne]
    exact min_eq_right hm.1.2
  rw [e]
  exact hm.2

private theorem trace_outward_rev (e : End) (c : Curve) : (e.outward c).rev.trace = c.trace := by
  rw [N14_1.trace_rev_eq]
  unfold End.outward
  split
  · rfl
  · exact N14_1.trace_rev_eq c

private theorem cutTo_split (c : Curve) (e : End) (Z : Region) :
    ∃ t ∈ unitInterval, (e.outward c).rev.part 0 t = (e.outward c).rev.through Z ∧
      (e.outward c).rev.part t 1 = (e.outward c).rev.after ((e.outward c).rev.through Z) := by
  set a := (e.outward c).rev
  have hτ : a.firstTime Z ∈ unitInterval := N15_3G1Cut.firstTime_mem a Z
  have hex : ∃ c', ∃ t ∈ unitInterval, a.part 0 t = a.through Z ∧ a.part t 1 = c' :=
    ⟨_, a.firstTime Z, hτ, rfl, rfl⟩
  exact Classical.epsilon_spec hex

/-- The cut of a curve ends at its last visit of `Z`, seen from the end. -/
theorem finish_cutTo {c : Curve} (e : End) {Z : Region} (hZ : IsClosed Z)
    (h : (c.trace ∩ Z).Nonempty) :
    (c.cutTo e Z).finish ∈ Z ∧ (c.cutTo e Z).finish ∈ c.trace := by
  obtain ⟨t, ht, e1, e2⟩ := cutTo_split c e Z
  set a := (e.outward c).rev with ha
  have tr : a.trace = c.trace := trace_outward_rev e c
  have hfin : (c.cutTo e Z).finish = a.run (a.firstTime Z) := by
    show (a.after (a.through Z)).rev.finish = _
    rw [← e2]
    calc (a.part t 1).rev.finish = (a.part t 1).start := Lib.N1_1J.part_finish _ 1 0
      _ = a.run t := Lib.N1_1J.part_start _ _ _
      _ = (a.part 0 t).finish := (Lib.N1_1J.part_finish _ _ _).symm
      _ = (a.part 0 (a.firstTime Z)).finish := by rw [e1]; rfl
      _ = a.run (a.firstTime Z) := Lib.N1_1J.part_finish _ _ _
  rw [hfin]
  refine ⟨run_firstTime_closed hZ (tr ▸ h), tr ▸ ⟨_, N15_3G1Cut.firstTime_mem a Z, rfl⟩⟩

/-- The cut of a curve starts at the end. -/
theorem start_cutTo (c : Curve) (e : End) (Z : Region) :
    (c.cutTo e Z).start = (e.outward c).start := by
  obtain ⟨t, ht, e1, e2⟩ := cutTo_split c e Z
  set a := (e.outward c).rev with ha
  show (a.after (a.through Z)).rev.start = _
  rw [← e2]
  calc (a.part t 1).rev.start = (a.part t 1).finish := Lib.N1_1J.part_start _ 1 0
    _ = a.run 1 := Lib.N1_1J.part_finish _ _ _
    _ = a.finish := rfl
    _ = (e.outward c).run 0 := Lib.N1_1J.part_finish _ 1 0

theorem cutPoint_betweenCuts (e : End) (c : Curve) (g : PairOfCuts)
    (h : (c.cutTo e (g e)).finish ∈ c.trace) :
    cutPoint e (c.betweenCuts g) = (c.cutTo e (g e)).finish := by
  have key : ∀ x ∈ c.trace, c.run (c.firstTime {x}) = x := fun x hx =>
    run_firstTime_closed isClosed_singleton ⟨x, hx, rfl⟩
  cases e
  · show (c.part (c.firstTime {(c.cutTo .bottom (g .bottom)).finish})
      (c.firstTime {(c.cutTo .top (g .top)).finish})).start = _
    rw [Lib.N1_1J.part_start]
    exact key _ h
  · show (c.part (c.firstTime {(c.cutTo .bottom (g .bottom)).finish})
      (c.firstTime {(c.cutTo .top (g .top)).finish})).finish = _
    rw [Lib.N1_1J.part_finish]
    exact key _ h

theorem passes_meets {B : EndBox} {a : Curve} (h : B.passes a) : (a.trace ∩ B.v).Nonempty := by
  have hv : (B.crossing a).start ∈ B.v := h.2.1.2.1
  set X := (B.toW a).rev with hX
  have e : (B.crossing a).start = X.run (X.firstTime B.v) := by
    show (X.through B.v).rev.start = _
    calc (X.through B.v).rev.start = (X.through B.v).finish := Lib.N1_1J.part_start _ 1 0
      _ = _ := Lib.N1_1J.part_finish _ _ _
  have hX' : X.trace ⊆ a.trace := by
    rw [hX, N14_1.trace_rev_eq]
    exact N30_1Subparts.trace_part_subset le_rfl (N15_3G1Cut.firstTime_mem a B.w).1
      (N15_3G1Cut.firstTime_mem a B.w).2
  exact ⟨_, hX' ⟨_, N15_3G1Cut.firstTime_mem X B.v, e.symm⟩, hv⟩

private theorem dil_back' (r : ℝ) (w : Sph) :
    dilation (Real.exp r) (dilation (Real.exp (-r)) w) = w := by
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show ((((Real.exp r : ℂ) * ((Real.exp (-r) : ℂ) * z) : ℂ)) : Sph) = (z : Sph)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]

theorem uses_meets_gate {A : ArcLabel} {e : End} {c : Curve} {d : ℝ}
    (h : Uses A e (zoomEnd e d c)) : (c.trace ∩ A.gate e d).Nonempty := by
  obtain ⟨q, hq, hv⟩ := passes_meets h.2.2.1
  have tr : (e.outward (zoomEnd e d c)).trace = (zoomEnd e d c).trace := by
    unfold End.outward
    split
    · rfl
    · exact N14_1.trace_rev_eq _
  rw [tr] at hq
  have tr2 : (zoomEnd e d c).trace = dilation (Real.exp (-(e.sign * d))) '' c.trace :=
    N30_2Trace.trace_map c (N17_2Rev.continuous_dilation (Real.exp_pos _))
  rw [tr2] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact ⟨p, hp, _, hv, dil_back' _ _⟩

theorem isClosed_gate {A : ArcLabel} (hB : A.B.valid) (e : End) (d : ℝ) :
    IsClosed (A.gate e d) := by
  have h : IsCompact {z ∈ EndBox.frame | z.re = 0} :=
    isCompact_frame.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  exact ((h.image_of_continuousOn (hB.1.mono fun z hz => hz.1)).image
    (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem flankBoxes {J : Junction} (hJ : J.OK) (κ : Shape) : FlankBoxes J κ := by
  have key : ∀ κ', J.allows κ' → (J.box κ').X.B.valid := fun κ' h => by
    have hL := (box_data hJ h).1
    exact hL.box ▸ hL.valid.1
  intro t P h
  cases κ with
  | redraw =>
    change (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = some P at h
    split at h
    next hw => exact Option.some.inj h ▸ key (.walk t) hw
    next => exact absurd h (by simp)
  | walk s =>
    change (if t = s then none else some J.midPiece) = some P at h
    split at h
    next => exact absurd h (by simp)
    next => exact Option.some.inj h ▸ key .free trivial
  | free => exact absurd h (by simp [Junction.flank])

theorem isClosed_cutOf {J : Junction} {κ : Shape} (h : FlankBoxes J κ) (t : Side) (D : ℝ) :
    IsClosed (cutOf J κ t D) := by
  unfold cutOf
  cases e : J.flank κ t with
  | none => exact N14_1.isClosed_atLevel _
  | some P => exact isClosed_gate (h t P e) _ _

/-- A flank which is compared visits the set at which it is cut. -/
theorem meets_cutOf {J : Junction} {κ : Shape} {t : Side} {D H : ℝ} {c : Curve}
    (hc : halfChord c) (h : J.flankOK (J.flank κ t) t D H c) :
    (c.trace ∩ cutOf J κ t D).Nonempty := by
  unfold cutOf
  cases e : J.flank κ t with
  | none => exact N14_1.trace_meets_level hc.1 hc.2.1 _
  | some P =>
    rw [e] at h
    exact uses_meets_gate h.1

private theorem start_outward_not_half {c : Curve} (hc : halfChord c) (e : End) :
    (e.outward c).start ∉ half := by
  unfold End.outward
  split
  · rw [hc.1]
    have : (pt 0 : Sph) = realPt 0 := rfl
    exact this ▸ N15_6P.realPt_not_half 0
  · have : c.rev.start = pole := (Lib.N1_1J.part_start c 1 0).trans hc.2.1
    rw [this]
    exact N15_3Acc.pole_mem_compl_half

/-- A wall flank is cut on the wall. -/
private theorem wall_cut {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {D : ℝ}
    {o : ℝ} (ho : o ≤ ((max J.a J.b : ℕ) : ℝ) * J.L) {c : Curve} (hc : halfChord c)
    (e : J.flank κ t = none) (h : J.flankOK (J.flank κ t) t D (D + o) c) :
    (c.cutTo J.e (cutOf J κ t D)).finish ∉ half := by
  have hm := meets_cutOf hc h
  have hcl : IsClosed (cutOf J κ t D) := by
    unfold cutOf
    rw [e]
    exact N14_1.isClosed_atLevel _
  obtain ⟨hZ, htr⟩ := finish_cutTo J.e hcl hm
  set p := (c.cutTo J.e (cutOf J κ t D)).finish
  have hZ' : p ∈ atLevel (J.e.sign * J.deep D) := by
    unfold cutOf at hZ
    rw [e] at hZ
    exact hZ
  rw [e] at h
  have hp0 : p ≠ pt 0 := fun hp => hZ'.2 (Or.inl hp)
  have hpp : p ≠ pole := fun hp => hZ'.1 (Or.inl hp)
  have hlv : level p = J.e.sign * J.deep D := by
    have a : ¬ J.e.sign * J.deep D < level p := fun h => hZ'.1 (Or.inr ⟨hp0, h⟩)
    have b : ¬ level p < J.e.sign * J.deep D := fun h => hZ'.2 (Or.inr ⟨hpp, h⟩)
    exact le_antisymm (not_lt.1 a) (not_lt.1 b)
  have hlt : -J.deep D < -(D + o - 20 * J.L) := by
    have hL := hJ.pos
    unfold Junction.deep
    linarith
  have hnear : p ∈ J.e.near (D + o - 20 * J.L) := by
    show low (-(D + o - 20 * J.L)) (J.e.turn p)
    cases he : J.e with
    | bottom =>
      refine Or.inr ⟨hpp, ?_⟩
      show level p < _
      rw [hlv, he]
      simpa [End.sign] using hlt
    | top =>
      obtain ⟨z, hz⟩ : ∃ z : ℂ, p = pt z := by
        induction hpz : p using OnePoint.rec with
        | infty => exact absurd hpz hpp
        | coe z => exact ⟨z, rfl⟩
      have hz0 : z ≠ 0 := fun h0 => hp0 (by rw [hz, h0])
      have hex : (End.turn .top) p = pt (-z⁻¹) := by
        show exchange p = _
        rw [hz]
        exact N6_3.exchange_pt hz0
      rw [hex]
      refine Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩
      have : level (pt (-z⁻¹)) = -level p := by
        rw [hz]
        show Real.log ‖-z⁻¹‖ = -Real.log ‖z‖
        rw [norm_neg, norm_inv, Real.log_inv]
      rw [this, hlv, he]
      simpa [End.sign] using hlt
  have hray := h ⟨htr, hnear⟩
  have hsub : closure t.physicalRay ⊆ halfᶜ := by
    refine closure_minimal ?_ N15_3Acc.isClosed_compl_half
    rintro _ ⟨x, -, rfl⟩
    exact N15_6P.realPt_not_half x
  exact hsub hray


theorem off_box_le {J : Junction} (hJ : J.OK) (κ : Shape) :
    (J.box κ).off ≤ ((max J.a J.b : ℕ) : ℝ) * J.L := by
  have : (J.a : ℝ) * J.L ≤ ((max J.a J.b : ℕ) : ℝ) * J.L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hJ.pos.le
  cases κ
  · exact this
  · exact le_rfl
  · exact this

/-- The record of a real chord, closed up with a real chord, has its flanks on the gates and hanging
from the wall. -/
theorem trim_fit_parts {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) {κ : Shape}
    {x x₀ : MidChord}
    (hc : ∀ t, halfChord (x.c t)) (hc₀ : ∀ t, halfChord (x₀.c t))
    (f₀ : ∀ t, J₀.flankOK (J₀.flank κ t) t x.D₀ (x.height₀ J₀ κ) (x.c t))
    (f₁ : ∀ t, J₁.flankOK (J₁.flank κ t) t x.D₁ (x.height₁ J₁ κ) (x.c t))
    (g₀ : ∀ t, J₀.flankOK (J₀.flank κ t) t x₀.D₀ (x₀.height₀ J₀ κ) (x₀.c t))
    (g₁ : ∀ t, J₁.flankOK (J₁.flank κ t) t x₀.D₁ (x₀.height₁ J₁ κ) (x₀.c t)) :
    (∀ t, OnGates J₀ κ (x₀.c t) x₀.D₀ (trim J₀ J₁ κ x).1.1 t ((trim J₀ J₁ κ x).2.1 t)) ∧
    (∀ t, OnGates J₁ κ (x₀.c t) x₀.D₁ (trim J₀ J₁ κ x).1.2 t ((trim J₀ J₁ κ x).2.1 t)) ∧
    ∀ t, (flankSet J₀ J₁ κ x₀ (trim J₀ J₁ κ x) t ∩ halfᶜ).Nonempty := by
  have b₀ := flankBoxes hE.ok₀ κ
  have b₁ := flankBoxes hE.ok₁ κ
  set g : Side → PairOfCuts := fun t e =>
    if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hg
  have htrim : ∀ t, (trim J₀ J₁ κ x).2.1 t = (x.c t).betweenCuts (g t) := fun _ => rfl
  have g_0 : ∀ t, g t J₀.e = cutOf J₀ κ t x.D₀ := fun t => if_pos rfl
  have g_1 : ∀ t, g t J₁.e = cutOf J₁ κ t x.D₁ := fun t => if_neg hE.other.symm
  have cut₀ : ∀ t, ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish ∈ cutOf J₀ κ t x.D₀ ∧
      cutPoint J₀.e ((trim J₀ J₁ κ x).2.1 t) =
        ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish := by
    intro t
    have h := finish_cutTo J₀.e (isClosed_cutOf b₀ t x.D₀) (meets_cutOf (hc t) (f₀ t))
    refine ⟨h.1, ?_⟩
    rw [htrim, cutPoint_betweenCuts J₀.e _ _ (by rw [g_0]; exact h.2), g_0]
  have cut₁ : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish ∈ cutOf J₁ κ t x.D₁ ∧
      cutPoint J₁.e ((trim J₀ J₁ κ x).2.1 t) =
        ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).finish := by
    intro t
    have h := finish_cutTo J₁.e (isClosed_cutOf b₁ t x.D₁) (meets_cutOf (hc t) (f₁ t))
    refine ⟨h.1, ?_⟩
    rw [htrim, cutPoint_betweenCuts J₁.e _ _ (by rw [g_1]; exact h.2), g_1]
  have gates : ∀ (J : Junction), FlankBoxes J κ → ∀ (D D₀ H : ℝ) (t : Side) (p : Sph),
      J.flankOK (J.flank κ t) t D₀ H (x₀.c t) →
      ((x.c t).cutTo J.e (cutOf J κ t D)).finish ∈ cutOf J κ t D →
      p = ((x.c t).cutTo J.e (cutOf J κ t D)).finish →
      ∀ P, J.flank κ t = some P →
        ((x₀.c t).cutTo J.e (cutOf J κ t D₀)).finish ∈ P.X.gate J.e (D₀ + P.off) ∧
          p ∈ P.X.gate J.e (D + P.off) := by
    intro J b D D₀ H t p h₀ h1 hp P hP
    have h2 := (finish_cutTo J.e (isClosed_cutOf b t D₀) (meets_cutOf (hc₀ t) h₀)).1
    have e : ∀ D, cutOf J κ t D = P.X.gate J.e (D + P.off) := fun D => by
      unfold cutOf
      rw [hP]
    refine ⟨e D₀ ▸ h2, ?_⟩
    rw [hp, ← e D]
    exact h1
  refine ⟨fun t => gates J₀ b₀ _ _ _ t _ (g₀ t) (cut₀ t).1 (cut₀ t).2,
    fun t => gates J₁ b₁ _ _ _ t _ (g₁ t) (cut₁ t).1 (cut₁ t).2, fun t => ?_⟩
  -- a labelled flank reaches the wall along the fixed chord
  have lab : ∀ (J : Junction) (D₀ D : ℝ) (P : Piece), J.flank κ t = some P →
      (closing J κ (x₀.c t) D₀ D t ((trim J₀ J₁ κ x).2.1 t) ∩ halfᶜ).Nonempty := by
    intro J D₀ D P hP
    set a := (x₀.c t).cutTo J.e (cutOf J κ t D₀) with ha
    have hs : a.start ∉ half := by
      rw [ha, start_cutTo]
      exact start_outward_not_half (hc₀ t) J.e
    refine ⟨dilation (Real.exp (J.e.sign * (D - D₀))) a.start, ?_,
      fun h => hs ((dilation_exp_mem_half _ _).1 h)⟩
    unfold closing
    rw [hP]
    exact Or.inl (mem_image_of_mem _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  cases e₀ : J₀.flank κ t with
  | some P =>
    obtain ⟨p, hp, hph⟩ := lab J₀ x₀.D₀ (trim J₀ J₁ κ x).1.1 P e₀
    exact ⟨p, Or.inl (Or.inr hp), hph⟩
  | none =>
    have hw := wall_cut hE.ok₀ (off_box_le hE.ok₀ κ) (hc t) e₀ (f₀ t)
    exact ⟨_, Or.inl (Or.inl ((cut₀ t).2 ▸ cutPoint_mem_trace _ _)), hw⟩

end IGBlueprint.Lib.N11_4
