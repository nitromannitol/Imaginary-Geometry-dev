import IGBlueprint.Lib.N11_4TtpLbl
import IGBlueprint.Lib.N11_4TfaHul
import IGBlueprint.Lib.N11_4TgcKey

/-! # Node 11.4, the readings of the alternative chord: what the labels say

For a middle chord of the shape `redraw`: the crossing of the first box (`Cr`) lies in the box (`cr_box`), it is off both flanks if the middle label of the first end is used (`cr_flank`),
and off the hull of the other end (`cr_hull`); the path is the crossing and what comes before it (`path_split`); the trimmed flanks do not reach the end (`trim_end`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Ttp

local notation "I" => unitInterval

variable {J J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The crossing of the first box, in the coordinates of the path. -/
def Cr (J₀ : Junction) (x : MidChord) : Set Sph := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace

theorem cr_closed : IsClosed (Cr J₀ x) :=
  ((N4_1.isCompact_trace _).image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem cr_conn : IsPreconnected (Cr J₀ x) := by
  refine IsPreconnected.image ?_ _ (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
  exact isPreconnected_Icc.image _ (N1_2.continuousOn_run _)

theorem past_mem {q : Sph} (hq : q ∈ x.P.trace) : zm J₀.e (x.height₀ J₀ .redraw) q ∈ (x.past J₀ .redraw).trace := by
  show _ ∈ (x.P.map (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))))).trace
  rw [N30_2Trace.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))]
  exact ⟨q, hq, rfl⟩

theorem past_back {q : Sph} (hq : q ∈ (x.past J₀ .redraw).trace) : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) q ∈ x.P.trace := by
  change q ∈ (x.P.map (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))))).trace at hq
  rw [N30_2Trace.trace_map _ (N17_2Rev.continuous_dilation (Real.exp_pos _))] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  rw [dil_cancel]; exact hp

/-- **The path is the crossing and what comes before it.** -/
theorem path_split (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) :
    (∀ q ∈ x.P.trace, q ∈ Cr J₀ x ∨ q ∈ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' ((J₀.box .redraw).F.box.toV (x.past J₀ .redraw)).trace) ∧
    Cr J₀ x ⊆ x.P.trace ∧ (∀ q ∈ Cr J₀ x, zm J₀.e (x.height₀ J₀ .redraw) q ∈ (J₀.box .redraw).F.box.area) ∧ x.P.finish ∈ Cr J₀ x := by
  have hV := (box_data hJ (κ := .redraw) trivial).1.valid
  obtain ⟨h1, h2, h3, h4, -⟩ := ok.front
  have hK := (hV.2.2.2.2.2.2.2.1 _ h3).2.2.2
  set z := x.past J₀ .redraw with hz
  have zr := N11_3Fin.run_cont z
  obtain ⟨T, σ, C, -⟩ := N11_3Fin.exists_cut hV.1 z
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans C.T_mem.2⟩
  have tz : z.trace = (z.part 0 T).trace := by
    have := congrArg Curve.trace h1; rwa [C.toW] at this
  have back : ∀ q, dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) (zm J₀.e (x.height₀ J₀ .redraw) q) = q := fun q => dil_cancel _ q
  have area : ∀ q ∈ Cr J₀ x, zm J₀.e (x.height₀ J₀ .redraw) q ∈ (J₀.box .redraw).F.box.area := by
    rintro _ ⟨p, hp, rfl⟩
    rw [zm_dil]
    obtain ⟨w, hw, e⟩ := hK hp
    exact ⟨w, hw.1.1, e⟩
  have cs : (x.cross J₀ .redraw).trace ⊆ z.trace := by
    intro p hp
    change p ∈ ((J₀.box .redraw).F.box.crossing z).trace at hp
    rw [C.cross] at hp
    obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem zr hσ C.T_mem C.σ_mem.2).1 hp
    exact ⟨u, ⟨hσ.1.trans hu.1, hu.2.trans C.T_mem.2⟩, rfl⟩
  refine ⟨fun q hq => ?_, ?_, area, ?_⟩
  · have hq' := past_mem (J₀ := J₀) hq
    rw [← hz, tz] at hq'
    obtain ⟨u, hu, e⟩ := (N11_4Rdn.seg_mem zr N11_3Fin.I0 C.T_mem C.T_mem.1).1 hq'
    rcases le_total u σ with h | h
    · right
      refine ⟨_, ?_, back q⟩
      rw [← e, C.toV]
      exact (N11_4Rdn.seg_mem zr N11_3Fin.I0 hσ hσ.1).2 ⟨u, ⟨hu.1, h⟩, rfl⟩
    · left
      refine ⟨_, ?_, back q⟩
      rw [← e]
      show _ ∈ ((J₀.box .redraw).F.box.crossing z).trace
      rw [C.cross]
      exact (N11_4Rdn.seg_mem zr hσ C.T_mem C.σ_mem.2).2 ⟨u, ⟨h, hu.2⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact past_back (cs hp)
  · refine ⟨(x.cross J₀ .redraw).finish, ⟨1, N11_3Fin.I1, rfl⟩, ?_⟩
    have hc : (x.cross J₀ .redraw).finish = z.finish := by
      show ((J₀.box .redraw).F.box.crossing z).finish = _
      rw [finish_crossing]; exact congrArg Curve.finish h1.symm
    rw [hc]
    have : z.finish = zm J₀.e (x.height₀ J₀ .redraw) x.P.finish :=
      finish_map_cont (N17_2Rev.continuous_dilation (Real.exp_pos (-(J₀.e.sign * x.height₀ J₀ .redraw)))) x.P
    rw [this]; exact back _

/-- The points of the crossing lie in the box of the middle, seen from the base. -/
theorem cr_box (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ Cr J₀ x) :
    N11_4Rdg.shiftH J₀ (dn J₀ x.D₀ q) ∈ (J₀.mid J₀.i).box.area ∧ q ∈ half ∧ q ∈ J₀.e.near (-(4 * J₀.L) + x.height₀ J₀ .redraw) := by
  have h1 := (path_split hJ ok).2.2.1 q hq
  have h2 : N11_4Rdg.shiftH J₀ (dn J₀ x.D₀ q) ∈ (J₀.mid J₀.i).box.area := by rw [shift_dn]; exact h1
  have hh : q ∈ half := by
    have := box_half hJ h2
    exact (dilP_half (Real.exp_pos _) q).1 this
  refine ⟨h2, hh, ?_⟩
  have h4 : zm J₀.e (x.height₀ J₀ .redraw) q ∈ J₀.e.near (-(4 * J₀.L)) :=
    N11_4.band_near J₀.e (by linarith [hJ.pos]) (N11_4Tff.box_area hJ (κ := .redraw) trivial h1)
  exact (N11_4F.near_dil _ _ _ _).1 h4

/-- **The crossing misses the flanks**, if the middle label is used. -/
theorem cr_flank (hJ : J₀.OK) (hfar : J₀.FarArc .redraw) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {q : Sph} (hq : q ∈ Cr J₀ x) (t : Side) :
    q ∉ (x.c t).trace := by
  intro hc
  have hL := hJ.pos
  obtain ⟨hb, hh, hn⟩ := cr_box hJ ok hq
  by_cases ht : J₀.e.wallValue (J₀.p.wall t) = 0
  · exact wall_off hJ (flank_none ht ▸ ok.flanks₀ t) hh hn hc
  have hG : ∀ t, J₀.e.wallValue (J₀.p.wall t) ≠ 0 → Go J₀ t ∧ (J₀.edgeK J₀.h t).Nonempty := fun t ht =>
    ⟨(use_go hJ ht (hx t).1 (hx t).2 (ok.flanks₀ t)).1, (use_go hJ ht (hx t).1 (hx t).2 (ok.flanks₀ t)).2.1⟩
  obtain ⟨N, ε, X⟩ := exists_fixed hJ hG
  obtain ⟨s, τ, T, S, -⟩ := chord_strand hJ X t (hx t).1 (hx t).2 (ok.flanks₀ t)
  obtain ⟨u, hu, rfl⟩ := (trace_path J₀ (x.c t)).1 hc
  have h1 : dn J₀ x.D₀ ((x.c t).run (dir J₀ u)) ∈ lev J₀ 15 := by
    refine (dn_near _ _ _ _).2 (near_mono ?_ hn)
    have h2 : J₀.deep x.D₀ ≤ x.D₀ + J₀.L := by
      have := mul_le_mul_of_nonneg_right (max_le_one hJ) hL.le
      show x.D₀ + _ * J₀.L ≤ _
      linarith
    have h3 : x.D₀ ≤ x.height₀ J₀ .redraw := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg J₀.a) hL.le)
    linarith
  have hM : (J₀.midK J₀.i).Nonempty := by obtain ⟨c, hc, -⟩ := hfar; exact ⟨c, hc⟩
  rcases le_total u s with h2 | h2
  · exact box_hid hJ t hb (S.early u ⟨hu.1, h2⟩)
  · rcases le_total u T with h3 | h3
    · exact box_arcQ hJ hM t hb (S.arc u ⟨h2, h3⟩ (lev_cap J₀ 20 (lev_mono hL (by norm_num) h1)))
    · exact S.far u ⟨h3, hu.2⟩ h1

/-- **The crossing misses the hull of the other end.** -/
theorem cr_hull (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {q : Sph} (hq : q ∈ Cr J₀ x) : q ∉ hull J₁ .redraw x.D₁ := by
  intro h
  have hL := E.ok₁.pos
  have hh := (cr_box E.ok₀ ok hq).2.1
  refine N11_4Tff.path_off (κ := .redraw) E trivial ok ((path_split E.ok₀ ok).2.1 hq) (subset_closure hh) ?_
  rw [hull_eq, mem_up] at h
  have h1 : dn J₁ x.D₁ q ∈ core0 J₁ := h.imp (fun h => ⟨h, subset_closure ((dilP_half (Real.exp_pos _) q).2 hh)⟩) id
  have h2 : q ∈ J₁.e.near (-(5 * J₁.L) + J₁.deep x.D₁) := (dn_near _ _ _ _).1 (core0_lev E.ok₁ h1)
  refine near_mono ?_ h2
  have : x.D₁ ≤ J₁.deep x.D₁ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
  linarith

/-- The end is on no cut. -/
theorem end_cut (hJ : J.OK) (t : Side) (D : ℝ) : J.e.turn (pt 0) ∉ cutOf J .redraw t D := by
  intro hp
  have hL := hJ.pos
  have fix : ∀ r : ℝ, dilation r (J.e.turn (pt 0)) = J.e.turn (pt 0) := fun r => dilation_turn_zero r J.e
  have nb : ∀ l r : ℝ, ¬ (¬ high l (J.e.turn (pt 0)) ∧ ¬ low r (J.e.turn (pt 0))) := fun l r k => by
    cases h : J.e
    · rw [h] at k; exact k.2 (Or.inl rfl)
    · rw [h] at k; exact k.1 (Or.inl N6_3.exchange_zero)
  unfold cutOf at hp
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · rw [flank_none h] at hp
    have h1 := (level_deep hL).1 hp
    rw [show dn J D (J.e.turn (pt 0)) = J.e.turn (pt 0) from fix _] at h1
    exact nb _ _ h1
  · rw [flank_some h] at hp
    have h1 : dn J D (J.e.turn (pt 0)) ∈ (J.A.edge J.h t).B.v := mem_gate.1 hp
    rw [show dn J D (J.e.turn (pt 0)) = J.e.turn (pt 0) from fix _] at h1
    obtain ⟨z, hz, e⟩ := h1
    exact nb _ _ ((hJ.valid.2.1 J.h t h).2.1 (e ▸ ⟨z, hz.1, rfl⟩))

/-- **The trimmed flanks do not reach the other end.** -/
theorem trim_end (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) (t : Side) :
    J₁.e.turn (pt 0) ∉ ((trim J₀ J₁ .redraw x).2.1 t).trace := by
  obtain ⟨s, α, τ, l⟩ := N11_4Tgm.exists_low (t := t) E.ok₀ (hx t).1 (hx t).2 (ok.flanks₀ t)
  obtain ⟨r, hτr, hr1, vr, or⟩ := N11_4Tgf.far_cut E.ok₀ E.ok₁ E.other E.scale t (hx t).1 (hx t).2 (ok.flanks₁ t) ok.apart l.reach
  have g0 : N11_4Tgf.cuts J₀ J₁ t x J₀.e = cutOf J₀ .redraw t x.D₀ := ite_eq_left rfl
  have g1 : N11_4Tgf.cuts J₀ J₁ t x J₁.e = cutOf J₁ .redraw t x.D₁ := ite_eq_right E.other.symm
  have gc : ∀ e, IsClosed (N11_4Tgf.cuts J₀ J₁ t x e) := fun e => by
    unfold N11_4Tgf.cuts
    by_cases h : e = J₀.e
    · rw [ite_eq_left h]; exact cutOf_closed E.ok₀ t _
    · rw [ite_eq_right h]; exact cutOf_closed E.ok₁ t _
  rw [N11_4Tgf.trim_flank, N11_4Tgc.trim_times E.other (hx t).2 gc l.s0 ((l.sα.trans l.ατ).trans_le hτr) hr1 (by rw [g0]; exact l.cut) (by rw [g0]; exact l.after)
      (by rw [g1]; exact vr) (by rw [g1]; exact or)]
  rintro ⟨u, hu, eu⟩
  -- the end is the last point of the flank
  have fix : ∀ r : ℝ, dilation r (J₁.e.turn (pt 0)) = J₁.e.turn (pt 0) := fun r => dilation_turn_zero r J₁.e
  have uI : u ∈ I := ⟨l.s0.trans hu.1, hu.2.trans hr1⟩
  have e1 : (x.c t).run (dir J₁ 0) = J₁.e.turn (pt 0) := by
    have := (path_ends (J := J₁) (D := x.D₁) (hx t).1).1
    rw [← up_path (J := J₁) (D := x.D₁) (c := x.c t) 0, this]; exact fix _
  have e2 : dir J₀ 1 = dir J₁ 0 := by rw [N11_4Tgc.dir_flip E.other]; norm_num
  have e3 : dir J₀ u = dir J₀ 1 := (hx t).2 (dir_mem J₀ uI) (dir_mem J₀ N11_3Fin.I1) (by rw [e2, e1]; exact eu)
  have e4 : u = 1 := by have := congrArg (dir J₀) e3; rwa [dir_dir, dir_dir] at this
  have e5 : r = 1 := le_antisymm hr1 (e4 ▸ hu.2)
  rw [e5, e2, e1] at vr
  exact end_cut E.ok₁ t _ vr

end IGBlueprint.Lib.N11_4Tgd
