import IGBlueprint.Lib.N11_4TggFlk
import IGBlueprint.Lib.N11_4TgjPth

/-! # Node 11.4, `TrimGateStmt`, L3: which curves lie where at one chord

`path_in`: the path lies in the hull and on the crossing. `mark_in`: a mark of the chord within `-14L` lies in the hull (the base of the path, or a point where it touches the line).
`site_of`: the clauses of `SiteStep` at one chord, from `Hull` and `Turns` (`N11_4TggFlk`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgf IGBlueprint.Lib.N11_4Tgj

local notation "I" => unitInterval

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem scl_inj (J : Junction) (x : MidChord) : Function.Injective (dilation (scl J x)) := N6_5.dilation_inj (Real.exp_pos _).ne'

theorem tail_finish (S : Set Sph) (c : Curve) : (tailOf S c).finish = c.finish :=
  (N31_6.finish_rev _).trans ((N31_6.start_part _ _ _).trans (N31_6.start_rev c))

/-- The end point is fixed by the dilations. -/
theorem dil_turn (a : ℝ) (e : End) : dilation a (e.turn (pt 0)) = e.turn (pt 0) := by
  cases e
  · show pt ((a : ℂ) * 0) = pt 0
    rw [mul_zero]
  · show dilation a (exchange (pt 0)) = exchange (pt 0)
    rw [exch_zero]; rfl

/-- The crossing of the key, in the picture. -/
theorem cross_pic (J₀ J₁ : Junction) (x : MidChord) : dilation (scl J₀ x) '' (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace =
    dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace := by
  have e : (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) '' (x.cross J₀ .redraw).trace :=
    N30_2Trace.trace_map _ (dil_ct _)
  rw [e, image_image]
  exact image_congr fun p _ => dil_box J₀ x p

/-- **The path lies in the hull and on the crossing**, in the closed half plane. -/
theorem path_in (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {p : Sph} (hc : p ∈ closure half) (hp : dilation (scl J₀ x) p ∈ x.P.trace) :
    p ∈ backN J₀ .redraw ∪ (crossA J₀ .redraw (x.key J₀ J₁ .redraw).2.1).trace := by
  rcases path_parts hJ ok hp with ⟨q, hq, e⟩ | h
  · have hq' : q ∈ closure half := (dil_cl' _).1 (e ▸ (dil_cl' _).2 hc)
    obtain ⟨p', hp', e'⟩ := past_back hJ ok hq hq'
    exact Or.inl (scl_inj J₀ x (e'.trans e) ▸ hp')
  · rw [← cross_pic J₀ J₁ x] at h
    obtain ⟨p', hp', e'⟩ := h
    exact Or.inr (scl_inj J₀ x e' ▸ hp')

/-- The crossing of the key is a part of the path. -/
theorem cross_path (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) :
    dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace ⊆ x.P.trace := by
  have hV := (box_data hJ (κ := .redraw) trivial).1.valid
  have e : x.past J₀ .redraw = (J₀.box .redraw).F.box.toW (x.past J₀ .redraw) := ok.front.1
  obtain ⟨T, σ, C, -⟩ := exists_cut hV.1 (x.past J₀ .redraw)
  have zr := N11_3Fin.run_cont (x.past J₀ .redraw)
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans C.T_mem.2⟩
  rintro _ ⟨q, hq, rfl⟩
  have h1 : q ∈ (x.past J₀ .redraw).trace := by
    unfold MidChord.cross at hq
    rw [C.cross] at hq
    obtain ⟨u, hu, rfl⟩ := (N11_4Rdn.seg_mem zr hσ C.T_mem C.σ_mem.2).1 hq
    exact ⟨u, ⟨hσ.1.trans hu.1, hu.2.trans C.T_mem.2⟩, rfl⟩
  have h2 : (x.past J₀ .redraw).trace = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) '' x.P.trace := N30_2Trace.trace_map _ (dil_ct _)
  rw [h2] at h1
  obtain ⟨p, hp, rfl⟩ := h1
  rwa [dil_neg]

/-- The end of the crossing is the tip of the path. -/
theorem cross_tip (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) :
    dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) (x.cross J₀ .redraw).finish = x.P.finish := by
  have hV := (box_data hJ (κ := .redraw) trivial).1.valid
  obtain ⟨T, σ, C, -⟩ := exists_cut hV.1 (x.past J₀ .redraw)
  have zr := N11_3Fin.run_cont (x.past J₀ .redraw)
  have hσ : σ ∈ I := ⟨C.σ_mem.1, C.σ_mem.2.trans C.T_mem.2⟩
  have e1 : (x.cross J₀ .redraw).finish = (x.past J₀ .redraw).finish := by
    have h1 : (x.past J₀ .redraw).finish = ((J₀.box .redraw).F.box.toW (x.past J₀ .redraw)).finish := congrArg Curve.finish ok.front.1
    rw [h1, C.toW, (seg_ends zr I0 C.T_mem).2]
    unfold MidChord.cross
    rw [C.cross, (seg_ends zr hσ C.T_mem).2]
  have e2 : (x.past J₀ .redraw).finish = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) x.P.finish := N62_6Fin.finish_map' (dil_ct _).continuousOn
  rw [e1, e2, dil_neg]

theorem far_C {J : Junction} (_hL : 0 < J.L) {p : Sph} (hc : p ∈ closure half) (h : p ∉ J.e.near (-(14 * J.L))) : p ∈ farC J :=
  ⟨hc, fun k => h (N11_4Rdn.near_mono (by linarith) k)⟩

/-- **A mark within the level `-14L`** lies in the hull or on the crossing at a point of the line. -/
theorem mark_in (hJ : J₀.OK) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {v : ℝ} (hv : v ∈ x.d.w.marks) (h0 : v ≠ 0) {p : Sph} (hc : p ∈ closure half)
    (hn : p ∈ J₀.e.near (-(14 * J₀.L))) (e : dilation (scl J₀ x) p = x.d.f (realPt v)) : p ∈ backN J₀ .redraw := by
  have hL := hJ.pos
  have hz : (zoomData J₀.e (x.height₀ J₀ .redraw) x.d).f (realPt v) = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw))) (dilation (scl J₀ x) p) :=
    congrArg (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ .redraw)))) e.symm
  have hoff : (0 : ℝ) ≤ (J₀.box .redraw).off := mul_nonneg (Nat.cast_nonneg J₀.a) hL.le
  have hw : (zoomData J₀.e (x.height₀ J₀ .redraw) x.d).f (realPt v) ∈ J₀.e.near (-(20 * J₀.L)) := by
    rw [hz, N11_4F.near_dil]
    have h1 : dilation (Real.exp (-(J₀.e.sign * x.D₀))) (dilation (scl J₀ x) p) ∈ J₀.e.near (-(14 * J₀.L)) := by
      unfold scl; rwa [neg_dil]
    refine N11_4Rdn.near_mono ?_ ((N11_4F.near_dil _ _ _ _).1 h1)
    have h2 : (J₀.box .redraw).off ≤ J₀.L := N11_4Tff.off_le hJ .redraw
    show -(20 * J₀.L) + (x.D₀ + (J₀.box .redraw).off) ≤ _
    linarith
  rcases ok.clean₀ v hv h0 hw with h | ⟨h, h'⟩
  · -- the base of the path is the end point
    have h1 : p = J₀.e.turn (pt 0) := by
      have two : ∀ a : ℝ, dilation a (J₀.e.turn (pt 0)) = J₀.e.turn (pt 0) := fun a => dil_turn a J₀.e
      have h2 : dilation (scl J₀ x) p = J₀.e.turn (pt 0) := N6_5.dilation_inj (Real.exp_pos _).ne' ((hz.symm.trans h).trans (two _).symm)
      exact scl_inj J₀ x (h2.trans (two _).symm)
    exact subset_closure (Or.inl (Or.inl (Or.inl ⟨hc, h1 ▸ N11_4Rfl.end_near _ _⟩)))
  · rw [← e] at h h'
    rcases path_in (J₁ := J₁) hJ ok hc h with h1 | h1
    · exact h1
    · -- the crossing lies in the open half plane
      refine absurd ?_ h'
      have hV := (box_data hJ (κ := .redraw) trivial).1.valid
      have h2 := mem_image_of_mem (dilation (scl J₀ x)) h1
      rw [cross_pic] at h2
      obtain ⟨q, hq, e2⟩ := h2
      rw [← e2]
      obtain ⟨w, hw, e3⟩ := (hV.2.2.2.2.2.2.2.1 _ ok.front.2.2.1).2.2.2 hq
      exact IGBlueprint.Lib.N11_4.dil_half (hV.1.2.2 (e3 ▸ ⟨w, hw.1.1, rfl⟩))

/-- **The clauses of `SiteStep` at one chord.** -/
theorem site_of (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hx : HalfFlanks x) {N C : Set Sph} {KA : Set Curve} {KB : Side → Set Curve}
    (H : Hull J₀ .redraw (x.key J₀ J₁ .redraw).2.1 N C KA KB) (hT : Turns J₀ .redraw (x.key J₀ J₁ .redraw).2.1 C) (s : Side) :
    let k := (x.key J₀ J₁ .redraw).2.1
    (∀ p ∈ (arcA J₀ .redraw k).trace, p ∉ N ∪ C → dilation (scl J₀ x) p ∉ flk J₀ x s ∪ flk J₀ x s.opp) ∧
    (∀ p ∈ (arcB J₀ .redraw k (departSide J₀.e s)).trace, p ∉ N ∪ C → dilation (scl J₀ x) p ∉ flk J₀ x s.opp ∪ x.P.trace) ∧
    dilation (scl J₀ x) '' (arcA J₀ .redraw k).trace ⊆ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace ∩ x.P.trace ∧
    half ∩ (flk J₀ x s ∪ x.P.trace) ⊆ dilation (scl J₀ x) '' (N ∪ C ∪ (arcA J₀ .redraw k).trace ∪ (arcB J₀ .redraw k (departSide J₀.e s)).trace) ∧
    (∀ v ∈ insert (0 : ℝ) x.d.w.marks, x.d.f (realPt v) ∉
      dilation (scl J₀ x) '' (((arcA J₀ .redraw k).trace ∪ (arcB J₀ .redraw k (departSide J₀.e s)).trace) \ (N ∪ C))) := by
  intro k
  have hJ := E.ok₀
  have hL := hJ.pos
  -- within `-14L` a flank is the arc of the key, or in `C`
  have near : ∀ t p, p ∈ closure half → p ∉ N ∪ C → dilation (scl J₀ x) p ∈ (x.c t).trace → p ∈ (flankB J₀ k t).trace := fun t p hc hn h => by
    have h1 : p ∈ J₀.e.near (-(14 * J₀.L)) := by
      by_contra h2; exact hn (Or.inr (H.far (far_C hL hc h2)))
    exact (flank_near hJ (hx t).1 (hx t).2 (ok.flanks₀ t) (k := k) rfl hT h1 h).resolve_right fun h2 => hn (Or.inr h2)
  have tA : (arcA J₀ .redraw k).trace ⊆ (crossA J₀ .redraw k).trace := tail_sub _ _
  have tB : ∀ t, (arcB J₀ .redraw k t).trace ⊆ (flankB J₀ k t).trace := fun t => (arcB_sub J₀ .redraw k t).trans (tail_sub _ _)
  have offA : ∀ p ∈ (arcA J₀ .redraw k).trace, p ∉ N ∪ C → ∀ t, dilation (scl J₀ x) p ∉ (x.c t).trace := fun p hp hn t h =>
    disjoint_left.1 (H.apart t) (tA hp) (near t p (H.isA.sub hp) hn h)
  have eo : departSide J₀.e s.opp = (departSide J₀.e s).opp := by unfold departSide; split_ifs <;> rfl
  have inP : ∀ p, p ∈ closure half → dilation (scl J₀ x) p ∈ x.P.trace → p ∈ N ∪ (arcA J₀ .redraw k).trace := fun p hc h =>
    (path_in (J₁ := J₁) hJ ok hc h).elim (fun h1 => Or.inl (H.back h1)) fun h1 => H.earlyA h1
  refine ⟨fun p hp hn h => ?_, fun p hp hn h => ?_, ?_, ?_, ?_⟩
  · exact h.elim (offA p hp hn _) (offA p hp hn _)
  · have hc := (H.isB _).sub hp
    rcases h with h | h
    · have h1 := near _ p hc hn h
      rw [eo] at h1
      exact disjoint_left.1 (H.sides _) ⟨hp, hn⟩ h1
    · rcases inP p hc h with h1 | h1
      · exact hn (Or.inl h1)
      · exact disjoint_left.1 (H.apart _) (tA h1) (tB _ hp)
  · have h1 : dilation (scl J₀ x) '' (arcA J₀ .redraw k).trace ⊆ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' (x.cross J₀ .redraw).trace := by
      rw [← cross_pic J₀ J₁ x]; exact image_mono tA
    exact subset_inter h1 (h1.trans (cross_path hJ ok))
  · rintro q ⟨hq, h⟩
    set p := dilation (Real.exp (-(J₀.e.sign * x.D₀))) q with hp
    have e : dilation (scl J₀ x) p = q := dil_neg _ q
    have hc : p ∈ closure half := (dil_cl' _).2 (subset_closure hq)
    refine ⟨p, ?_, e⟩
    rw [← e] at h
    rcases h with h | h
    · by_cases hn : p ∈ N ∪ C
      · exact Or.inl (Or.inl hn)
      · rcases H.earlyB _ (near _ p hc hn h) with h1 | h1
        · exact absurd (Or.inl h1) hn
        · exact Or.inr h1
    · rcases inP p hc h with h1 | h1
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inr h1)
  · rintro v hv ⟨p, ⟨hp, hn⟩, e⟩
    have hc : p ∈ closure half := hp.elim (fun h => H.isA.sub h) fun h => (H.isB _).sub h
    by_cases h0 : v = 0
    · -- the launch point is the end of the crossing
      have h1 : dilation (scl J₀ x) p = x.P.finish := by
        rw [e, h0, N7_3Fin.realPt_zero]; exact ok.tip
      have h2 : (arcA J₀ .redraw k).finish ∈ C := H.isA.finish
      have h3 : dilation (scl J₀ x) (arcA J₀ .redraw k).finish = x.P.finish := by
        have a1 : (arcA J₀ .redraw k).finish = (crossA J₀ .redraw k).finish := tail_finish _ _
        have a2 : (crossA J₀ .redraw k).finish = dilation (Real.exp (J₀.e.sign * (J₀.box .redraw).off)) (x.cross J₀ .redraw).finish :=
          N62_6Fin.finish_map' (dil_ct _).continuousOn
        rw [a1, a2, dil_box, cross_tip hJ ok]
      exact hn (Or.inr (scl_inj J₀ x (h1.trans h3.symm) ▸ h2))
    · have h1 : p ∈ J₀.e.near (-(14 * J₀.L)) := by
        by_contra h2; exact hn (Or.inr (H.far (far_C hL hc h2)))
      exact hn (Or.inl (H.back (mark_in hJ ok (hv.resolve_left h0) h0 hc h1 e)))

end IGBlueprint.Lib.N11_4Tgg
