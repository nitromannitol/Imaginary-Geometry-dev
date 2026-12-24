import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N11_4CupMass

/-! # Node 11.4: a flank of `.redraw` with a gate, seen from the far end

`b` is the outward flank in the coordinates of its label.  There are times `τ < σ ≤ s₁`: from `σ` on lies what is
beyond the cut at the gate, `[σ,s₁]` is a central arc of the label, after `s₁` the flank stays far from the end;
`[0,σ]` is the part from the end to the gate, which runs in the tube of the label and off the front of its box,
and `τ` is its last time at the level `10 L` behind the gate. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4.Choice IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2

/-- A side on which the labels of `J` sit on a shield, not on a wall. -/
def Gated (J : Junction) (t : Side) : Prop := J.e.wallValue (J.p.wall t) ≠ 0

theorem flank_gated {J : Junction} {t : Side} (hw : Gated J t) :
    J.flank .redraw t = some (J.edgePiece t) := by
  unfold Gated at hw
  simp only [Junction.flank]
  rw [if_pos hw]

/-- What is used of the flank `c` seen from the base height `D`.  `b` is the flank from the end on, in the
coordinates of its label, and `h` the height of its gate. -/
structure FlankCut (J : Junction) (t : Side) (D : ℝ) (c : Curve) (h τ σ s₁ : ℝ) (b k : Curve) : Prop where
  height : h = D + (J.edgePiece t).off
  simple : b.Simple
  trace : dilation (Real.exp (J.e.sign * h)) '' b.trace = c.trace
  closed : b.trace ⊆ closure half
  zero : b.run 0 = J.e.turn (pt 0)
  τpos : 0 < τ
  τσ : τ < σ
  σs : σ ≤ s₁
  σ1 : σ < 1
  s1 : s₁ ≤ 1
  mem : k ∈ (J.edgePiece t).K
  arc : k.trace = b.run '' Icc σ s₁
  near5 : ∀ s ∈ Icc σ s₁, b.run s ∉ closure (J.e.near (5 * J.L))
  far : ∀ s ∈ Icc s₁ 1, b.run s ∉ J.e.near (-(15 * J.L))
  stay : ∀ s ∈ Icc σ s₁, ∀ s' ∈ Icc s s₁, b.run s ∉ J.e.near (-(8 * J.L)) → b.run s' ∉ J.e.near (-(6 * J.L))
  cut : (c.cutTo J.e (cutOf J .redraw t D)).trace = dilation (Real.exp (J.e.sign * h)) '' (b.run '' Icc 0 σ)
  cutEnd : (c.cutTo J.e (cutOf J .redraw t D)).finish = dilation (Real.exp (J.e.sign * h)) (b.run σ)
  gate : b.run σ ∈ vMid (J.edgePiece t).X.B
  ext : ∀ s ∈ Icc 0 σ, b.run s ∉ (J.edgePiece t).X.B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}
  patch : ∀ s ∈ Icc 0 σ, ∃ i < (J.edgePiece t).X.broad.n, b.run s ∈ (J.edgePiece t).X.broad.patch i
  tail : (farTail J .redraw c D t (J.edgePiece t)).trace = dilation (Real.exp (J.e.sign * h)) '' (b.run '' Icc τ σ)
  tailEnd : (farTail J .redraw c D t (J.edgePiece t)).finish = dilation (Real.exp (J.e.sign * h)) (b.run τ)
  level : b.run τ ∈ extendedLevel J.e (10 * J.L)
  shallow : ∀ s ∈ Icc τ σ, b.run s ∉ J.e.near (10 * J.L)

theorem dil_zero (r : ℝ) : dilation r (pt 0) = pt 0 := by
  show (((r : ℂ) * 0 : ℂ) : Sph) = ((0 : ℂ) : Sph)
  rw [mul_zero]

theorem dil_inv (e : End) (h : ℝ) (p : Sph) :
    dilation (Real.exp (e.sign * h)) (dilation (Real.exp (-(e.sign * h))) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe q =>
    change (((Real.exp (e.sign * h) : ℂ) * ((Real.exp (-(e.sign * h)) : ℂ) * q) : ℂ) : Sph) = (q : Sph)
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one,
      one_mul]

theorem dil_inv' (e : End) (h : ℝ) (p : Sph) :
    dilation (Real.exp (-(e.sign * h))) (dilation (Real.exp (e.sign * h)) p) = p := by
  have := dil_inv e (-h) p
  rwa [mul_neg, neg_neg] at this

theorem isOpen_near (e : End) (d : ℝ) : IsOpen (e.near d) := isOpen_endNear e d

theorem end_near (e : End) (d : ℝ) : e.turn (pt 0) ∈ e.near d := by
  cases e
  · have : End.turn .bottom (pt 0) = pt 0 := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [this, near_zero]
  · have : End.turn .top (pt 0) = pole := by
      unfold End.turn
      rw [if_neg (by decide), exchange_zero']
    rw [this, near_pole]

theorem zero_notMem_half : pt 0 ∉ half := by
  rintro ⟨w, hw, e⟩
  obtain rfl := OnePoint.coe_injective e
  exact lt_irrefl (0 : ℝ) hw

theorem dil_half {r : ℝ} (hr : 0 < r) {z : Sph} (hz : z ∈ half) : dilation r z ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨(r : ℂ) * w, ?_, rfl⟩
  change 0 < ((r : ℂ) * w).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hr hw

theorem atLevel_iff (h : ℝ) (p : Sph) : p ∈ atLevel h ↔ p ≠ pt 0 ∧ p ≠ pole ∧ level p = h := by
  have ne : pt 0 ≠ pole := OnePoint.coe_ne_infty 0
  constructor
  · rintro ⟨h1, h2⟩
    have p1 : p ≠ pole := fun k => h1 (Or.inl k)
    have p0 : p ≠ pt 0 := fun k => h2 (Or.inl k)
    exact ⟨p0, p1, le_antisymm (not_lt.1 fun k => h1 (Or.inr ⟨p0, k⟩)) (not_lt.1 fun k => h2 (Or.inr ⟨p1, k⟩))⟩
  · rintro ⟨p0, p1, e⟩
    refine ⟨?_, ?_⟩
    · rintro (k | ⟨-, k⟩)
      · exact p1 k
      · exact k.ne' e
    · rintro (k | ⟨-, k⟩)
      · exact p0 k
      · exact k.ne e

theorem turn_zero_notMem_half (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  · have : End.turn .bottom (pt 0) = pt 0 := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [this]
    exact zero_notMem_half
  · have : End.turn .top (pt 0) = pole := by
      unfold End.turn
      rw [if_neg (by decide), exchange_zero']
    rw [this]
    exact pole_notMem_half

theorem turn_pole_notMem_half (e : End) : e.turn pole ∉ half := by
  cases e
  · have : End.turn .bottom pole = pole := by
      unfold End.turn
      rw [if_pos rfl]
      rfl
    rw [this]
    exact pole_notMem_half
  · have : End.turn .top pole = pt 0 := by
      unfold End.turn
      rw [if_neg (by decide), exchange_pole']
    rw [this]
    exact zero_notMem_half

/-- A point on the edge of `near x` is on the level. -/
theorem closure_near_level (e : End) (x : ℝ) {z : Sph} (hz : z ∈ closure (e.near x)) (hn : z ∉ e.near x) :
    z ∈ extendedLevel e x := by
  obtain ⟨e', he'⟩ : ∃ e' : End, e' ≠ e := by
    cases e
    · exact ⟨.top, by decide⟩
    · exact ⟨.bottom, by decide⟩
  have no : z ∉ e'.near (-x) := fun k =>
    disjoint_left.1 ((near_opp he' (le_of_eq (add_neg_cancel x).symm)).closure_right (isOpen_near e' _)) k hz
  have z0 : z ≠ pt 0 := by
    rintro rfl
    rcases e with _ | _
    · exact hn ((near_zero _ _).2 rfl)
    · rcases e' with _ | _
      · exact no ((near_zero _ _).2 rfl)
      · exact he' rfl
  have z1 : z ≠ pole := by
    rintro rfl
    rcases e with _ | _
    · rcases e' with _ | _
      · exact he' rfl
      · exact no ((near_pole _ _).2 rfl)
    · exact hn ((near_pole _ _).2 rfl)
  induction z using OnePoint.rec with
  | infty => exact absurd rfl z1
  | coe w =>
    have w0 : w ≠ 0 := by
      rintro rfl
      exact z0 rfl
    have s : e'.sign = -e.sign := by
      cases e <;> cases e' <;> simp_all [End.sign]
    have h1 : e.sign * Real.log ‖w‖ ≤ x := not_lt.1 fun k => hn ((near_coe e x w0).2 k)
    have h2 : x ≤ e.sign * Real.log ‖w‖ := by
      refine not_lt.1 fun k => no ((near_coe e' (-x) w0).2 ?_)
      rw [s, neg_mul]
      exact neg_lt_neg k
    have h3 : Real.log ‖w‖ = e.sign * x := by
      have h := le_antisymm h1 h2
      cases e <;> simp [End.sign] at h ⊢ <;> linarith
    exact (atLevel_iff _ _).2 ⟨z0, z1, h3⟩

/-- A connected set which meets `near x` and its complement meets the level `x`. -/
theorem meets_level (e : End) (x : ℝ) {C : Set Sph} (hC : IsPreconnected C) (h1 : (C ∩ e.near x).Nonempty)
    (h2 : ¬ C ⊆ e.near x) : (C ∩ extendedLevel e x).Nonempty := by
  by_contra no
  rw [not_nonempty_iff_eq_empty] at no
  have cover : C ⊆ e.near x ∪ (closure (e.near x))ᶜ := by
    intro z hz
    by_cases h : z ∈ e.near x
    · exact Or.inl h
    refine Or.inr fun k => ?_
    exact notMem_empty z (no ▸ ⟨hz, closure_near_level e x k h⟩)
  have dj : Disjoint (e.near x) (closure (e.near x))ᶜ :=
    disjoint_left.2 fun z hz k => k (subset_closure hz)
  rcases hC.subset_or_subset (isOpen_near e x) isClosed_closure.isOpen_compl dj cover with h | h
  · exact h2 h
  obtain ⟨z, hz, hn⟩ := h1
  exact h hz (subset_closure hn)

theorem level_notMem_near (e : End) (x : ℝ) {z : Sph} (hz : z ∈ extendedLevel e x) : z ∉ e.near x := by
  refine level_not_near e hz ?_ le_rfl
  cases e <;> simp [End.sign]

theorem level_dil (e : End) (h x : ℝ) {z : Sph} (hz : dilation (Real.exp (e.sign * h)) z ∈ extendedLevel e (h + x)) :
    z ∈ extendedLevel e x := by
  obtain ⟨z0, z1, lv⟩ := (atLevel_iff _ _).1 hz
  induction z using OnePoint.rec with
  | infty => exact absurd rfl z1
  | coe w =>
    have w0 : w ≠ 0 := by
      rintro rfl
      exact z0 (dil_zero _)
    refine (atLevel_iff _ _).2 ⟨fun k => w0 (OnePoint.coe_injective k), OnePoint.coe_ne_infty w, ?_⟩
    change Real.log ‖w‖ = e.sign * x
    change Real.log ‖(Real.exp (e.sign * h) : ℂ) * w‖ = e.sign * (h + x) at lv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 w0), Real.log_exp, mul_add] at lv
    exact add_left_cancel lv

/-- The end of a cut is the end of its first piece, seen from the far end. -/
theorem finish_cutTo_through {c : Curve} (hc : c.Simple) (e : End) (Z : Set Sph) :
    (c.cutTo e Z).finish = ((e.outward c).rev.through Z).finish := by
  have hb : (e.outward c).rev.Simple := N14_1.simple_rev (outward_simple hc e)
  show ((e.outward c).rev.after ((e.outward c).rev.through Z)).rev.finish = _
  rw [N14_1.after_through_simple hb Z, rev_finish']
  exact (Lib.N1_1J.part_start _ _ _).trans (Lib.N1_1J.part_finish _ _ _).symm

/-- The cut in other coordinates. -/
theorem finish_cutTo_dilation {c : Curve} (hc : c.Simple) (e : End) {Z : Set Sph} (hZ : IsClosed Z)
    {a : ℝ} (ha : 0 < a) :
    ((c.map (dilation a)).cutTo e (dilation a '' Z)).finish = dilation a ((c.cutTo e Z).finish) := by
  have gc : Continuous (dilation a) := N17_2Rev.continuous_dilation ha
  have gi : Function.Injective (dilation a) := (N14_2.dilationHomeo ha).injective
  have hrev : ∀ d : Curve, (d.map (dilation a)).rev = d.rev.map (dilation a) := fun d =>
    N3_2.rev_map isCompact_univ (subset_univ _) gc.continuousOn
  have hout : (e.outward (c.map (dilation a))).rev = (e.outward c).rev.map (dilation a) := by
    unfold End.outward
    split
    · exact hrev c
    · rw [hrev c, hrev c.rev]
  rw [finish_cutTo_through (N6_5.simple_map_dilation hc ha), finish_cutTo_through hc, hout,
    N4_1.through_map_injective gc gi hZ]
  exact N62_6Fin.finish_map' gc.continuousOn

/-- A cut at a set in the half plane is simple and runs from its cut point back to the end point. -/
theorem cutTo_shape {c : Curve} (hc : c.Simple) (hh : halfChord c) (e : End) {Z : Set Sph}
    (hZ : (c.cutTo e Z).finish ∈ half) (hZc : IsClosed Z) (hm : (c.trace ∩ Z).Nonempty) :
    (c.cutTo e Z).Simple ∧ (c.cutTo e Z).start = e.turn (pt 0) := by
  set a := (e.outward c).rev with ha
  have as' : a.Simple := N14_1.simple_rev (outward_simple hc e)
  set τ := a.firstTime Z with hτ
  have τ01 : τ ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have eq : c.cutTo e Z = (a.part τ 1).rev := by
    show (a.after (a.through Z)).rev = _
    rw [N14_1.after_through_simple as' Z]
  have a1 : a.finish = e.turn (pt 0) := (rev_finish' _).trans (outward_ends e hh).1
  have τ1 : τ < 1 := by
    refine lt_of_le_of_ne τ01.2 fun k => ?_
    have f : (c.cutTo e Z).finish = a.run τ := by
      rw [eq, rev_finish']
      exact Lib.N1_1J.part_start _ _ _
    rw [f, k] at hZ
    change a.finish ∈ half at hZ
    exact turn_zero_notMem_half e (a1 ▸ hZ)
  refine ⟨eq ▸ N14_1.simple_rev (N4_5B.simple_part as' τ01.1 τ1 le_rfl), ?_⟩
  rw [eq]
  have : (a.part τ 1).rev.start = (a.part τ 1).finish := Lib.N1_1J.part_start _ 1 0
  rw [this]
  exact (Lib.N1_1J.part_finish _ _ _).trans a1

/-- **A flank with a gate, seen from the end.** -/
theorem exists_flankCut {J : Junction} (hJ : J.OK) {t : Side} (hw : Gated J t) {D H : ℝ} {c : Curve}
    (hh : halfChord c) (hs : c.Simple) (hok : J.flankOK (J.flank .redraw t) t D H c) :
    ∃ h τ σ s₁ b k, FlankCut J t D c h τ σ s₁ b k := by
  have hP := flank_gated hw
  obtain ⟨-, hB, hA, hK⟩ := flank_facts hJ hP
  obtain ⟨nt, hn⟩ := broad_through hJ hP
  have off := ((off_bounds hJ .redraw).2.2 t _ hP).1
  set P := J.edgePiece t with hPdef
  have hZdef : cutOf J .redraw t D = P.X.gate J.e (D + P.off) := by
    unfold cutOf
    rw [hP]
  have edgeC : compactCurves P.K ∧ ∀ k ∈ P.K, k.Simple ∧ WallShape J.p J.e t k ∧ OffTube J.e 0 P.X.broad 1 k ∧
      Staged J.e J.L k ∧ Straight P.X.B k := hJ.central.edgeCompact J.h t hw
  rw [hP] at hok
  obtain ⟨huses, hstart⟩ := hok
  set h := D + P.off with hh'
  set z := zoomEnd J.e h c with hz
  set b := J.e.outward z with hb
  set m := dilation (Real.exp (J.e.sign * h)) with hm
  set g := dilation (Real.exp (-(J.e.sign * h))) with hg
  have gc : Continuous g := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have mc : Continuous m := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have mi : Function.Injective m := (N14_2.dilationHomeo (Real.exp_pos _)).injective
  have mg : ∀ w, m (g w) = w := dil_inv J.e h
  have gm : ∀ w, g (m w) = w := dil_inv' J.e h
  have zs : z.Simple := huses.2.1
  have zh : halfChord z := huses.1
  have bs : b.Simple := outward_simple zs J.e
  have bt : b.trace = z.trace := outward_trace J.e z
  have zt : z.trace = g '' c.trace := N30_2Trace.trace_map c gc
  have trace : m '' b.trace = c.trace := by
    rw [bt, zt, image_image]
    simp only [mg, image_id']
  have b0 : b.run 0 = J.e.turn (pt 0) := (outward_ends J.e zh).1
  have b1 : b.run 1 = J.e.turn pole := (outward_ends J.e zh).2
  obtain ⟨passes, -, follows⟩ := huses.2.2
  change P.X.B.passes b at passes
  change P.X.broad.follows (P.X.B.toV b).rev at follows
  change startIn P.K J.e (20 * J.L) (15 * J.L) (P.X.B.fromV b) at hstart
  obtain ⟨T, σ, cc, -, -⟩ := N11_3Fin.exists_cut hB b
  have bc := N11_3Fin.run_cont b
  have σ01 : σ ∈ unitInterval := ⟨cc.σ_mem.1, cc.σ_mem.2.trans cc.T_mem.2⟩
  have tv : (P.X.B.toV b).trace = b.run '' Icc 0 σ := by
    rw [cc.toV, N11_3Fin.seg_trace bc N11_3Fin.I0 σ01, uIcc_of_le cc.σ_mem.1]
  have σv : b.run σ ∈ P.X.B.v := by
    have h := passes.1.1
    rw [cc.toV] at h
    have e : (N11_3Fin.seg b.run 0 σ).finish = b.run σ := by
      exact (N11_3Fin.seg_ends bc N11_3Fin.I0 σ01).2
    rwa [e] at h
  have vhalf : P.X.B.v ⊆ half := by
    rintro _ ⟨w, ⟨hw1, -⟩, rfl⟩
    exact hB.2.2 ⟨w, hw1, rfl⟩
  have σ0 : 0 < σ := by
    refine lt_of_le_of_ne σ01.1 fun k => turn_zero_notMem_half J.e ?_
    rw [← b0, k]
    exact vhalf σv
  have σ1 : σ < 1 := by
    refine lt_of_le_of_ne σ01.2 fun k => turn_pole_notMem_half J.e ?_
    rw [← b1, ← k]
    exact vhalf σv
  have after : ∀ s ∈ unitInterval, σ < s → b.run s ∉ P.X.B.v := by
    intro s hs1 lt k
    rcases le_or_gt s T with h | h
    · exact cc.v_off s hs1 lt h k
    have d := passes.2.2.2
    rw [cc.fromW, N11_3Fin.seg_trace bc cc.T_mem N11_3Fin.I1, uIcc_of_le cc.T_mem.2] at d
    exact disjoint_left.1 d ⟨s, ⟨h.le, hs1.2⟩, rfl⟩ k
  -- the cut at the gate
  have vc : IsClosed P.X.B.v := N11_3Fin.v_closed hB
  have gate_eq : g '' P.X.gate J.e h = P.X.B.v := by
    show g '' (m '' P.X.B.v) = _
    rw [image_image]
    simp only [gm, image_id']
  have gcl : IsClosed (P.X.gate J.e h) := isClosed_gate hB _ _
  have zmeet : (z.trace ∩ P.X.B.v).Nonempty := ⟨b.run σ, bt ▸ ⟨σ, σ01, rfl⟩, σv⟩
  have zfin : (z.cutTo J.e P.X.B.v).finish = b.run σ := by
    obtain ⟨fv, ft⟩ := finish_cutTo J.e vc zmeet
    obtain ⟨u, hu, eu⟩ : (z.cutTo J.e P.X.B.v).finish ∈ b.trace := bt ▸ ft
    have uσ : u ≤ σ := le_of_not_gt fun k => after u hu k (eu ▸ fv)
    have last := cut_last zs J.e (Z := P.X.B.v) hu eu
    obtain ⟨w, hw1, ew⟩ := last ⟨bt ▸ ⟨σ, σ01, rfl⟩, σv⟩
    have : w = σ := bs ⟨hw1.1, hw1.2.trans hu.2⟩ σ01 ew
    rw [← eu, le_antisymm uσ (this ▸ hw1.2)]
  have ztr : (z.cutTo J.e P.X.B.v).trace = b.run '' Icc 0 σ := by
    have zc : (z.cutTo J.e P.X.B.v).trace = b.rev.run '' Icc (b.rev.firstTime P.X.B.v) 1 :=
      trace_cutTo_simple zs J.e _
    have fin : (z.cutTo J.e P.X.B.v).finish = b.rev.run (b.rev.firstTime P.X.B.v) := by
      rw [finish_cutTo_through zs]
      exact Lib.N1_1J.part_finish _ _ _
    set τ' := b.rev.firstTime P.X.B.v
    have τm : τ' ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
    have rs : b.rev.Simple := N14_1.simple_rev bs
    have rt : b.rev.trace = b.trace := N14_1.trace_rev_eq b
    have r1 : b.rev.run 1 = b.run 0 := rev_finish' b
    have e1 : b.rev.run τ' = b.run σ := fin.symm.trans zfin
    have I1 : b.rev.run '' Icc τ' 1 = b.rev.run '' uIcc τ' 1 := by rw [uIcc_of_le τm.2]
    have I2 : b.run '' Icc 0 σ = b.run '' uIcc 0 σ := by rw [uIcc_of_le σ01.1]
    rw [zc]
    refine Subset.antisymm ?_ ?_
    · rw [I1]
      refine sub_min rs (I2 ▸ isPreconnected_arc b unitInterval.zero_mem σ01) ?_ τm unitInterval.one_mem
        (e1 ▸ ⟨σ, ⟨σ01.1, le_rfl⟩, rfl⟩) (r1 ▸ ⟨0, ⟨le_rfl, σ01.1⟩, rfl⟩)
      rw [rt]
      exact image_mono (Icc_subset_Icc le_rfl σ01.2)
    · rw [I2]
      refine sub_min bs (I1 ▸ isPreconnected_arc b.rev τm unitInterval.one_mem) ?_ unitInterval.zero_mem σ01
        (r1 ▸ ⟨1, ⟨τm.2, le_rfl⟩, rfl⟩) (e1 ▸ ⟨τ', ⟨le_rfl, τm.2⟩, rfl⟩)
      rw [← rt]
      exact image_mono (Icc_subset_Icc τm.1 le_rfl)
  have gs : (c.map g).Simple := N6_5.simple_map_dilation hs (Real.exp_pos _)
  have cut : (c.cutTo J.e (P.X.gate J.e h)).trace = m '' (b.run '' Icc 0 σ) := by
    have h1 := trace_cutTo_dilation hs J.e gcl (Real.exp_pos (-(J.e.sign * h)))
    rw [← hg, gate_eq] at h1
    change (z.cutTo J.e P.X.B.v).trace = _ at h1
    rw [← ztr, h1, image_image]
    simp only [mg, image_id']
  have cutEnd : (c.cutTo J.e (P.X.gate J.e h)).finish = m (b.run σ) := by
    have h1 := finish_cutTo_dilation hs J.e gcl (Real.exp_pos (-(J.e.sign * h)))
    rw [← hg, gate_eq] at h1
    change (z.cutTo J.e P.X.B.v).finish = _ at h1
    rw [← zfin, h1, mg]
  -- the central arc
  have hf : P.X.B.fromV b = b.part σ 1 := by
    change P.X.B.fromV b = N11_3Fin.seg b.run σ 1
    unfold EndBox.fromV
    rw [cc.toV]
    have h := N11_3Fin.seg_after (F := b.run) bc N11_3Fin.I0 N11_3Fin.I1 σ01
    rw [← N11_3Fin.seg_run b, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
    exact h
  obtain ⟨ψ, cl, fi, prun⟩ := N11_4.part_run bs σ01 unitInterval.one_mem σ1.ne
  rw [hf] at hstart
  obtain ⟨t₀, ht, hk, -, haft⟩ := hstart
  set k := (b.part σ 1).part 0 t₀ with hkdef
  set s₁ := σ + (1 - σ) * ψ t₀ with hs₁
  set φ : ℝ → ℝ := fun v => σ + (1 - σ) * ψ (t₀ * v) with hφ
  have σ' : 0 < 1 - σ := sub_pos.2 σ1
  have tv01 : ∀ v ∈ unitInterval, t₀ * v ∈ unitInterval := fun v hv => unitInterval.mul_mem ht hv
  have krun : ∀ v ∈ unitInterval, k.run v = b.run (φ v) := by
    intro v hv
    rw [hkdef, N1_1.part_run _ ht hv]
    exact prun _ (tv01 v hv)
  have φm : MonotoneOn φ unitInterval := by
    intro u hu v hv le
    have := cl.mono.monotoneOn (tv01 u hu) (tv01 v hv) (mul_le_mul_of_nonneg_left le ht.1)
    simp only [hφ]
    gcongr
  have φ0 : φ 0 = σ := by simp [hφ, cl.zero]
  have φ1 : φ 1 = s₁ := by simp [hφ, hs₁]
  have φc : ContinuousOn φ unitInterval := by
    refine continuousOn_const.add (continuousOn_const.mul (cl.cont.comp ?_ tv01))
    exact (continuous_const.mul continuous_id).continuousOn
  have φimg : ∀ s ∈ Icc σ s₁, ∃ v ∈ unitInterval, φ v = s := by
    intro s hs1
    have h := intermediate_value_Icc zero_le_one φc
    rw [φ0, φ1] at h
    exact h hs1
  have φmaps : ∀ v ∈ unitInterval, φ v ∈ Icc σ s₁ := fun v hv =>
    ⟨φ0 ▸ φm unitInterval.zero_mem hv hv.1, φ1 ▸ φm hv unitInterval.one_mem hv.2⟩
  have ψt := cl.maps ht
  have σs : σ ≤ s₁ := le_add_of_nonneg_right (mul_nonneg σ'.le ψt.1)
  have s1 : s₁ ≤ 1 := by
    have := mul_le_of_le_one_right σ'.le ψt.2
    rw [hs₁]
    linarith
  obtain ⟨-, -, -, staged, straight⟩ := edgeC.2 k hk
  have arc : k.trace = b.run '' Icc σ s₁ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨φ v, φmaps v hv, (krun v hv).symm⟩
    · rintro _ ⟨s, hs1, rfl⟩
      obtain ⟨v, hv, rfl⟩ := φimg s hs1
      exact ⟨v, hv, krun v hv⟩
  have near5 : ∀ s ∈ Icc σ s₁, b.run s ∉ closure (J.e.near (5 * J.L)) := fun s hs1 =>
    disjoint_left.1 staged.1 (arc ▸ ⟨s, hs1, rfl⟩)
  have far : ∀ s ∈ Icc s₁ 1, b.run s ∉ J.e.near (-(15 * J.L)) := by
    intro s hs1
    set r := (s - σ) / (1 - σ) with hr
    have er : σ + (1 - σ) * r = s := by
      rw [hr, mul_div_cancel₀ _ σ'.ne']
      ring
    have r1 : ψ t₀ ≤ r := by
      rw [hr, le_div_iff₀ σ']
      have := hs1.1
      rw [hs₁] at this
      linarith
    have r2 : r ≤ 1 := by
      rw [hr, div_le_one σ']
      linarith [hs1.2]
    have h := intermediate_value_Icc ht.2 (cl.cont.mono (Icc_subset_Icc ht.1 le_rfl))
    rw [cl.one] at h
    obtain ⟨u, hu, eu⟩ := h ⟨r1, r2⟩
    have k' := haft u hu
    rwa [prun u ⟨ht.1.trans hu.1, hu.2⟩, eu, er] at k'
  have stay : ∀ s ∈ Icc σ s₁, ∀ s' ∈ Icc s s₁, b.run s ∉ J.e.near (-(8 * J.L)) →
      b.run s' ∉ J.e.near (-(6 * J.L)) := by
    intro s hs1 s' hs2 h8
    obtain ⟨v, hv, ev⟩ := φimg s hs1
    obtain ⟨v', hv', ev'⟩ := φimg s' ⟨hs1.1.trans hs2.1, hs2.2⟩
    rcases hs2.1.eq_or_lt with e | lt
    · rw [← e]
      exact fun q => h8 (near_mono J.e (by have := hJ.pos; linarith) q)
    have vv : v ≤ v' := le_of_not_ge fun q => lt.not_ge (ev ▸ ev' ▸ φm hv' hv q)
    have q := staged.2 v hv v' hv' vv
    rw [krun v hv, krun v' hv', ev, ev'] at q
    exact q h8
  -- the gate
  have gateMid : b.run σ ∈ vMid P.X.B := by
    obtain ⟨u, hu, -, hin⟩ := straight.1
    obtain ⟨q, ⟨qf, qi⟩, eq⟩ := hin 0 ⟨le_rfl, hu.1⟩
    rw [krun 0 unitInterval.zero_mem, φ0] at eq
    obtain ⟨q', ⟨q'f, q'0⟩, eq'⟩ := σv
    have : q = q' := hB.2.1 qf q'f (eq.trans eq'.symm)
    exact ⟨q, ⟨qf, this ▸ q'0, qi.le⟩, eq⟩
  have depthσ : -(J.L / 2) ≤ J.e.sign * level (b.run σ) ∧ J.e.sign * level (b.run σ) ≤ J.L / 2 := by
    refine N11_4F.depth_box J.e hB hA ?_
    obtain ⟨q, hq, eq⟩ := σv
    exact ⟨q, hq.1, eq⟩
  have σhalf : b.run σ ∈ half := vhalf σv
  have σnear : ∀ x, J.L ≤ x → b.run σ ∉ J.e.near x := by
    intro x hx q
    have := (N11_4F.mem_near_iff J.e x σhalf).1 q
    linarith [depthσ.2, hJ.pos]
  -- the far tail
  set W := extendedLevel J.e (h + 10 * J.L) with hW
  have Wc : IsClosed W := N14_1.isClosed_atLevel _
  have gmeet : (c.trace ∩ P.X.gate J.e h).Nonempty :=
    by
    have h1 : m (b.run σ) ∈ m '' b.trace := ⟨_, ⟨σ, σ01, rfl⟩, rfl⟩
    have h2 : m (b.run σ) ∈ m '' P.X.B.v := ⟨_, σv, rfl⟩
    rw [trace] at h1
    exact ⟨_, h1, h2⟩
  have shape := cutTo_shape hs hh J.e (Z := P.X.gate J.e h)
    (by rw [cutEnd]; exact dil_half (Real.exp_pos _) σhalf) gcl gmeet
  set d := (c.cutTo J.e (P.X.gate J.e h)).rev with hd
  have ds : d.Simple := N14_1.simple_rev shape.1
  have dt : d.trace = m '' (b.run '' Icc 0 σ) := (N14_1.trace_rev_eq _).trans cut
  have d0 : d.run 0 = m (b.run σ) := (Lib.N1_1J.part_start _ 1 0).trans cutEnd
  have d1 : d.run 1 = J.e.turn (pt 0) := (rev_finish' _).trans shape.2
  have d0n : d.run 0 ∉ J.e.near (h + 10 * J.L) := by
    rw [d0, hm, near_up, show h + 10 * J.L - h = 10 * J.L by ring]
    exact σnear _ (by linarith [hJ.pos])
  have level_at : ∀ u ∈ unitInterval, d.run u ∈ J.e.near (h + 10 * J.L) →
      ∃ v ∈ Icc 0 u, d.run v ∈ W := by
    intro u hu hq
    have e : d.run '' Icc 0 u = d.run '' uIcc 0 u := by rw [uIcc_of_le hu.1]
    have pc : IsPreconnected (d.run '' Icc 0 u) := by
      rw [e]
      exact isPreconnected_arc d unitInterval.zero_mem hu
    obtain ⟨_, ⟨v, hv, rfl⟩, hvW⟩ := meets_level J.e (h + 10 * J.L) pc ⟨_, ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩, hq⟩
      (fun k => d0n (k ⟨0, ⟨le_rfl, hu.1⟩, rfl⟩))
    exact ⟨v, hv, hvW⟩
  have meet : (d.trace ∩ W).Nonempty := by
    obtain ⟨v, hv, hvW⟩ := level_at 1 unitInterval.one_mem (d1 ▸ end_near J.e _)
    exact ⟨_, ⟨v, hv, rfl⟩, hvW⟩
  set τd := d.firstTime W with hτd
  have τd01 : τd ∈ unitInterval := ⟨N2_9.firstTime_nonneg _ _, N2_9.firstTime_le_one _ _⟩
  have dτ : d.run τd ∈ W := run_firstTime_closed Wc meet
  have shallowd : ∀ u ∈ Icc 0 τd, d.run u ∉ J.e.near (h + 10 * J.L) := by
    intro u hu q
    obtain ⟨v, hv, hvW⟩ := level_at u ⟨hu.1, hu.2.trans τd01.2⟩ q
    have τv : τd ≤ v :=
      csInf_le ⟨0, fun y hy => by
        rcases hy with rfl | hy
        · exact zero_le_one
        · exact hy.1.1⟩ (Or.inr ⟨⟨hv.1, hv.2.trans (hu.2.trans τd01.2)⟩, hvW⟩)
    have : u = τd := le_antisymm hu.2 (τv.trans hv.2)
    exact level_notMem_near J.e _ dτ (this ▸ q)
  obtain ⟨_, ⟨τ, hτ, rfl⟩, eτ⟩ : d.run τd ∈ m '' (b.run '' Icc 0 σ) := dt ▸ ⟨τd, τd01, rfl⟩
  have τ01 : τ ∈ unitInterval := ⟨hτ.1, hτ.2.trans σ01.2⟩
  have levτ : b.run τ ∈ extendedLevel J.e (10 * J.L) := level_dil J.e h _ (by
    rw [show dilation (Real.exp (J.e.sign * h)) (b.run τ) = d.run τd from eτ]
    exact dτ)
  have τpos : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun q => ?_
    exact level_notMem_near J.e _ levτ (by rw [← q, b0]; exact end_near J.e _)
  have τσ : τ < σ := by
    refine lt_of_le_of_ne hτ.2 fun q => ?_
    have hl : b.run σ ∈ extendedLevel J.e (10 * J.L) := q ▸ levτ
    have : J.e.sign * level (b.run σ) = 10 * J.L := by
      rw [((atLevel_iff _ _).1 hl).2.2]
      cases J.e <;> simp [End.sign]
    linarith [depthσ.2, hJ.pos]
  have tail : (d.through W).trace = m '' (b.run '' Icc τ σ) := by
    have dtr : (d.through W).trace = d.run '' Icc 0 τd := N15_1.trace_part d le_rfl τd01.1 τd01.2
    have I1 : d.run '' Icc 0 τd = d.run '' uIcc 0 τd := by rw [uIcc_of_le τd01.1]
    have I2 : b.run '' Icc τ σ = b.run '' uIcc τ σ := by rw [uIcc_of_le hτ.2]
    have sub : b.run '' Icc τ σ ⊆ b.run '' Icc 0 σ := image_mono (Icc_subset_Icc hτ.1 le_rfl)
    rw [dtr]
    refine Subset.antisymm ?_ ?_
    · rw [I1]
      refine sub_min ds ((I2 ▸ isPreconnected_arc b τ01 σ01).image _ mc.continuousOn)
        (dt ▸ image_mono sub) unitInterval.zero_mem τd01 ?_ ?_
      · rw [d0]
        exact ⟨_, ⟨σ, ⟨hτ.2, le_rfl⟩, rfl⟩, rfl⟩
      · exact eτ ▸ ⟨_, ⟨τ, ⟨le_rfl, hτ.2⟩, rfl⟩, rfl⟩
    · have back : g '' (d.run '' Icc 0 τd) ⊆ b.trace := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨_, ⟨s, hs1, rfl⟩, es⟩ : d.run u ∈ m '' (b.run '' Icc 0 σ) :=
          dt ▸ ⟨u, ⟨hu.1, hu.2.trans τd01.2⟩, rfl⟩
        rw [← es, gm]
        exact ⟨s, ⟨hs1.1, hs1.2.trans σ01.2⟩, rfl⟩
      have h2 := sub_min bs ((I1 ▸ isPreconnected_arc d unitInterval.zero_mem τd01).image _ gc.continuousOn)
        back τ01 σ01 ⟨d.run τd, ⟨τd, ⟨τd01.1, le_rfl⟩, rfl⟩, by rw [← eτ, gm]⟩
        ⟨d.run 0, ⟨0, ⟨le_rfl, τd01.1⟩, rfl⟩, by rw [d0, gm]⟩
      rw [← I2] at h2
      refine (image_mono h2).trans ?_
      rw [image_image]
      simp only [mg, image_id', Subset.rfl]
  have shallow : ∀ s ∈ Icc τ σ, b.run s ∉ J.e.near (10 * J.L) := by
    intro s hs1 q
    obtain ⟨u, hu, eu⟩ : m (b.run s) ∈ d.run '' Icc 0 τd := by
      rw [← N15_1.trace_part d le_rfl τd01.1 τd01.2]
      change m (b.run s) ∈ (d.through W).trace
      rw [tail]
      exact ⟨_, ⟨s, hs1, rfl⟩, rfl⟩
    refine shallowd u hu ?_
    rw [eu, hm, near_up, show h + 10 * J.L - h = 10 * J.L by ring]
    exact q
  have closed : b.trace ⊆ closure half := bt ▸ zh.2.2
  have ft : farTail J .redraw c D t P = d.through W := by
    unfold farTail
    rw [hZdef]
  have tailEnd : (d.through W).finish = m (b.run τ) := (Lib.N1_1J.part_finish _ _ _).trans eτ.symm
  have fin : ∀ s ∈ Icc 0 σ, b.run s ∈ (P.X.B.toV b).trace := fun s hs1 => tv ▸ ⟨s, hs1, rfl⟩
  have ext : ∀ s ∈ Icc 0 σ, b.run s ∉ P.X.B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2} :=
    fun s hs1 => disjoint_left.1 passes.1.2 (fin s hs1)
  have patch : ∀ s ∈ Icc 0 σ, ∃ i < P.X.broad.n, b.run s ∈ P.X.broad.patch i := by
    intro s hs1
    refine N11_4F.mem_patch hn.ends.1 follows ?_
    rw [N14_1.trace_rev_eq]
    exact fin s hs1
  exact ⟨h, τ, σ, s₁, b, k, ⟨hh', bs, trace, closed, b0, τpos, τσ, σs, σ1, s1, hk, arc, near5, far, stay,
    hZdef ▸ cut, hZdef ▸ cutEnd, gateMid, ext, patch, ft ▸ tail, ft ▸ tailEnd, levτ, shallow⟩⟩

end IGBlueprint.Lib.N11_4Path
