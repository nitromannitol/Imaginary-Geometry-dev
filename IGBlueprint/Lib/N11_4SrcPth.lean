import IGBlueprint.Lib.N11_4SrcSit
import IGBlueprint.Lib.N11_4SrdTop
import IGBlueprint.Lib.N11_4SdpLaw
import IGBlueprint.Lib.N11_4SqfStr

/-! # Node 11.4, the middle of a walk, `SiteStepA`: the path at a boxed end

`run_in`: a run from the box lies in `C`. `front_zoom`: the crossing and the part before it in the coordinates of the shields. `Sit.box`: the crossing is an arc from
`N` to `C`, the path before it lies in `N`. `Sit.run_box`, `Sit.stroke_box`: the path after the crossing and the strokes lie in `C`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Src
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqg (HullA Sound outer Arc Ini famY)
open IGBlueprint.Lib.N12_2Fin (tip)
open IGBlueprint.Lib.N11_4Srd (cenW zoom_trace front_out crosses stroke_in)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

/-- **A run from the box lies in `C`** (`N11_4Srd.stroke_in`, for any curve `g` which begins where the crossing ends). -/
theorem run_in (S : Sound Φ) (H : HullA Φ.J₀ Φ.i Φ.s N C) (hL : 0 < Φ.L) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {y g : Curve} {u : Curve × Curve}
    (so : Sofar Φ y u g) (uh : u.1.trace ⊆ closure half) (gh : g.trace ⊆ closure half) (lk : g.start = u.1.finish) (hv : zm Φ.a (Φ.h Φ.a) u.1.start ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v)
    (hw : zm Φ.a (Φ.h Φ.a) u.1.finish ∈ N11_4Sqg.inner (Φ.J₀.edge Φ.J₀.h Φ.s)) {p : Sph} (hp : p ∈ g.trace) : zm Φ.a (Φ.h Φ.a) p ∈ C := by
  have hb' : N11_4Sde.Boxed Φ.i Φ.J₀.e (Φ.J₀.p.wall Φ.s) := by rw [S.b₀.at_, S.b₀.prof]; exact hb
  have zh : ∀ q ∈ closure half, zm Φ.a (Φ.h Φ.a) q ∈ closure half := fun q hq => N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) hq
  have link : (zoomEnd Φ.a (Φ.h Φ.a) u.1).finish = (zoomEnd Φ.a (Φ.h Φ.a) g).start := by
    have e1 : (zoomEnd Φ.a (Φ.h Φ.a) u.1).finish = zm Φ.a (Φ.h Φ.a) u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
    have e2 : (zoomEnd Φ.a (Φ.h Φ.a) g).start = zm Φ.a (Φ.h Φ.a) g.start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
    rw [e1, e2, lk]
  obtain ⟨⟨t, htI, ⟨c, hc, T, hT, eT⟩, far, tail⟩, dj⟩ := so.boxed hb
  set j := (zoomEnd Φ.a (Φ.h Φ.a) u.1).join (zoomEnd Φ.a (Φ.h Φ.a) g) with hj
  have jt : j.trace = zm Φ.a (Φ.h Φ.a) '' u.1.trace ∪ zm Φ.a (Φ.h Φ.a) '' g.trace := by
    rw [hj, N7_3Fin.trace_join link, zoom_trace, zoom_trace]
  have jh : j.trace ⊆ closure half := by
    rw [jt]
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact zh q (uh hq)
    · exact zh q (gh hq)
  have js : j.start ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v := by
    have e1 : j.start = (zoomEnd Φ.a (Φ.h Φ.a) u.1).start := N8_2Arc.tail_join_start link
    have e2 : (zoomEnd Φ.a (Φ.h Φ.a) u.1).start = zm Φ.a (Φ.h Φ.a) u.1.start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
    rw [e1, e2]; exact hv
  have jr := N11_3Fin.run_cont j
  have cr := N11_3Fin.run_cont c
  have L20 : Φ.a.near (-(6 * Φ.L)) ⊆ Φ.a.near (-(15 * Φ.L)) := N12_2Fin.near_anti (by linarith)
  -- the time of the joint
  obtain ⟨F, Fc, F1, F2, F3, -⟩ := N11_4Shg.join_seg link
  rw [← hj, seg_run j] at F1
  obtain ⟨r₀, h0, -, e2, e3⟩ := seg_move Fc jr I0 I1 I0 I1 zero_le_one F1.symm (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [F2] at e2
  rw [F3] at e3
  have jm : ∀ r ∈ Icc r₀ 1, j.run r ∈ zm Φ.a (Φ.h Φ.a) '' g.trace := fun r hr => by
    rw [← zoom_trace, e3]; exact (seg_mem jr h0 I1 h0.2).2 ⟨r, hr, rfl⟩
  have jw : j.run r₀ ∈ N11_4Sqg.inner (Φ.J₀.edge Φ.J₀.h Φ.s) := by
    have e4 : (zoomEnd Φ.a (Φ.h Φ.a) u.1).finish = zm Φ.a (Φ.h Φ.a) u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
    rw [← (seg_ends jr I0 h0).2, ← e2, e4]; exact hw
  have hmem : zm Φ.a (Φ.h Φ.a) p ∈ (zoomEnd Φ.a (Φ.h Φ.a) g).trace := by rw [zoom_trace]; exact ⟨p, hp, rfl⟩
  rw [e3] at hmem
  obtain ⟨r, hr, er⟩ := (seg_mem jr h0 I1 h0.2).1 hmem
  rcases le_or_gt t r with k | k
  · refine H.far ⟨zh p (gh hp), fun k' => ?_⟩
    rw [S.b₀.at_, S.b₀.len, ← er] at k'
    exact tail r ⟨k, hr.2⟩ (L20 k')
  · -- the two parametrizations of the common part
    have pe : (seg c.run 0 T) = seg j.run 0 t := eT
    have rt : r₀ ≤ t := hr.1.trans k.le
    obtain ⟨r₁, h1, e4, -, e5⟩ := seg_move jr cr I0 htI I0 hT hT.1 pe.symm ⟨h0.1, rt⟩
    have r1I := mem_I I0 hT h1
    have tr : ∀ {x y x' y' : ℝ}, x ∈ I → y ∈ I → x ≤ y → x' ∈ I → y' ∈ I → x' ≤ y' → seg c.run x y = seg j.run x' y' → c.run '' Icc x y = j.run '' Icc x' y' :=
      fun hx hy hxy hx' hy' hxy' e => by
        have h1 := congrArg Curve.trace e
        rwa [seg_trace cr hx hy, seg_trace jr hx' hy', uIcc_of_le hxy, uIcc_of_le hxy'] at h1
    have tr0 := tr I0 hT hT.1 I0 htI htI.1 pe
    have tr1 := tr r1I hT h1.2 h0 htI rt e5.symm
    obtain ⟨e6, e7⟩ := seg_finish cr jr I0 hT I0 htI pe
    refine cenW H hb' c hc (by rw [show c.start = c.run 0 from rfl, e6]; exact js) r₁ r1I T ⟨h1.2, hT.2⟩ (e4 ▸ jw) ?_ (fun r' hr' => ?_) (fun r' hr' => ?_) ?_
    · rw [e7, S.b₀.at_, S.b₀.len]; exact far
    · obtain ⟨v, hv, ev⟩ := tr1.subset ⟨r', hr', rfl⟩
      rw [← ev]
      refine ⟨jh ⟨v, ⟨h0.1.trans hv.1, hv.2.trans htI.2⟩, rfl⟩, fun k' => disjoint_left.1 dj ?_ k'⟩
      rw [zoom_trace]; exact jm v ⟨hv.1, hv.2.trans htI.2⟩
    · obtain ⟨v, hv, ev⟩ := tr0.subset ⟨r', hr', rfl⟩
      rw [← ev]; exact jh ⟨v, mem_I I0 htI hv, rfl⟩
    · rw [tr1, ← er]; exact ⟨r, ⟨hr.1, k.le⟩, rfl⟩

/-- The box of the strand, wherever the wall is active. -/
theorem box_act (S : Sound Φ) (ha : Φ.a.activePart Φ.u Φ.i) : N11_4Sdp.BoxOf Φ (Φ.J₀.edge Φ.J₀.h Φ.s) := by
  have g2 := act_ne ha
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [S.b₀.prof, S.b₀.at_]; exact g2
  have b := S.b₀.ok.models.edgeBox Φ.J₀.h Φ.s hw'
  have e2 : (Φ.J₀.edge Φ.J₀.h Φ.s).box = (lbl Φ Φ.a).B := by rw [show lbl Φ Φ.a = _ from S.ok.tied₀.edges Φ.s]; exact b.box
  obtain ⟨v1, v2⟩ := V_act ha
  refine ⟨b.valid.1, fun q => ?_, fun q => ?_⟩
  · rw [v1, e2]; exact mem_gate
  · rw [v2, e2]; exact mem_gateW

theorem front_zoom (S : Sound Φ) (ha : Φ.a.activePart Φ.u Φ.i) (c : Curve) :
    zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c) = (Φ.J₀.edge Φ.J₀.h Φ.s).box.toW (zoomEnd Φ.a (Φ.h Φ.a) c) ∧
    zoomEnd Φ.a (Φ.h Φ.a) (Φ.cross c) = (Φ.J₀.edge Φ.J₀.h Φ.s).box.crossing (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c)) ∧
      zoomEnd Φ.a (Φ.h Φ.a) (Φ.out c) = (Φ.J₀.edge Φ.J₀.h Φ.s).box.toV (zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c)) := by
  obtain ⟨e1, e2⟩ := N11_4Sdp.front_rec (N11_4Srb.geo_of S) (box_act S ha) c
  rw [← e1] at e2
  have back : ∀ d : Curve, zoomEnd Φ.a (Φ.h Φ.a) (zoomEnd Φ.a (-Φ.h Φ.a) d) = d := N11_4ProtectedStroke.zoom_neg_cancel _ _
  refine ⟨e1, ?_, ?_⟩
  · have h1 : Φ.cross c = _ := congrArg Prod.fst e2
    rw [h1]; exact back _
  · have h1 : Φ.out c = _ := congrArg Prod.snd e2
    rw [h1]
    refine (back _).trans ?_
    exact N6_5.rev_rev _

/-- The crossing and the part before it at a boxed end. -/
structure BoxFacts (Φ : Strand A) (N C : Set Sph) (z : Pt) : Prop where
  out : ∀ p ∈ z.u.2.trace, zt Φ p ∈ N
  half : ∀ p ∈ z.u.1.trace, p ∈ half
  arc : Arc N C (zoomEnd Φ.a (Φ.h Φ.a) z.u.1)
  ini : Ini (famY Φ.J₀ Φ.i Φ.s) (zoomEnd Φ.a (Φ.h Φ.a) z.u.1)
  first : zt Φ z.u.1.start ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v
  last : zt Φ z.u.1.finish ∈ N11_4Sqg.inner (Φ.J₀.edge Φ.J₀.h Φ.s)

namespace Sit

variable (T : Sit Φ N₀ B₀ z N C)
include T

theorem P_half : z.P.trace ⊆ closure half := N11_4Scw.P_sub.trans (N11_4Ssa.way_half T.r.1)

theorem boxJ (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : N11_4Sde.Boxed Φ.i Φ.J₀.e (Φ.J₀.p.wall Φ.s) := by rw [T.S.b₀.at_, T.S.b₀.prof]; exact hb

theorem box (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : BoxFacts Φ N C z := by
  have h := T.r.1
  have G := T.geo
  have hb' := T.boxJ hb
  obtain ⟨f1, f2, f3, f4⟩ := front_out G T.S.ok T.S.b₀ h hb
  obtain ⟨g1, g2⟩ := act_box hb
  have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [T.S.b₀.prof, T.S.b₀.at_]; exact g2
  have V := (T.S.b₀.ok.models.edgeBox Φ.J₀.h Φ.s hw').valid
  have o : ∀ p ∈ z.u.2.trace, zt Φ p ∈ N := fun p hp => by
    refine T.H.front hb' _ ?_ f1 (f2 ⟨p, hp, rfl⟩)
    rw [zoom_trace]
    rintro _ ⟨p, hp, rfl⟩
    exact N11_4Sqm.zm_half _ _ (N11_4Ssa.way_half h (N11_4Scw.pre_sub (N11_4Scw.cut_prefix _ _) hp))
  have e1 : z.u.1 = Φ.cross (way z.u z.m) := (congrArg Prod.fst h.way.front).symm
  have inK : zoomEnd Φ.a (Φ.h Φ.a) z.u.1 ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).K := by
    rw [e1, (front_zoom T.S g1 _).2.1]; exact f1.2.2.1
  have cr : N11_4R.Crosses (Φ.J₀.edge Φ.J₀.h Φ.s).box _ := V.2.2.2.2.2.2.2.1 _ inK
  have hh : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).trace ⊆ half := cr.2.2.2.trans ((image_mono fun _ h => h.1.1).trans V.1.2.2)
  have link := (N11_4Ssn.way_links h).1
  refine ⟨o, fun p hp => ?_, ⟨cr.1, hh.trans subset_closure, ?_, ?_⟩, ⟨_, ?_, N10_6.prefix_refl _⟩, f3, f4⟩
  · have h1 : zt Φ p ∈ half := hh (by rw [zoom_trace]; exact ⟨p, hp, rfl⟩)
    have h2 := (N7_3Pocket.dil_half (Real.exp_pos (Φ.a.sign * Φ.h Φ.a))).mapsTo h1
    rwa [show dilation (Real.exp (Φ.a.sign * Φ.h Φ.a)) (zt Φ p) = p from N11_4Srd.up_zm Φ _ p] at h2
  · have e2 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).start = zm Φ.a (Φ.h Φ.a) z.u.1.start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
    rw [e2, ← link]; exact o _ ⟨1, I1, rfl⟩
  · have e2 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).finish = zm Φ.a (Φ.h Φ.a) z.u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
    rw [e2]; exact T.H.box hb' f4
  · unfold famY; rw [ite_eq_left hb']; exact inK

/-- The path after the crossing. -/
theorem run_box (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : ∀ p ∈ z.m.trace, zt Φ p ∈ C := by
  have h := T.r.1
  have B := T.box hb
  intro p hp
  cases hz : z.μ with
  | fresh =>
    rw [(h.fresh hz).2.1, N7_3Base.curve_trace_const, mem_singleton_iff] at hp
    rw [hp]; exact T.H.box (T.boxJ hb) B.last
  | launch => exact stroke_in T.S T.H T.L0 h (by rw [hz]; exact Mode.noConfusion) hb (h.launch hz).2.2.2.1 B.first B.last hp
  | idle => exact absurd hb (h.idle hz).1

/-- The strokes. -/
theorem stroke_box (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) {σ : Curve} (s : Stroke Φ z σ) : ∀ p ∈ σ.trace, zt Φ p ∈ C := by
  have h := T.r.1
  have B := T.box hb
  have hi : z.μ ≠ .idle := fun hz => (h.idle hz).1 hb
  have lk := N11_4Sdm.join_ok h hi s
  have hm : z.m.trace ⊆ closure half := (N11_4Ssa.way_trace h).trans (N11_4Ssa.way_half h)
  have tr := N7_3Fin.trace_join lk
  intro p hp
  refine run_in T.S T.H T.L0 hb s.sofar (fun q hq => subset_closure (B.half q hq)) ?_ ?_ B.first B.last (p := p) (tr ▸ Or.inr hp)
  · rw [tr]; exact union_subset hm (N11_4Sqm.stroke_half h s)
  · exact (N8_2Arc.tail_join_start lk).trans h.link

/-- The path in the coordinates of the shields. -/
theorem path_box (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) : ∀ p ∈ z.P.trace, zt Φ p ∈ N ∨ p ∈ z.u.1.trace ∨ zt Φ p ∈ C := by
  have h := T.r.1
  intro p hp
  rw [N11_4Sqf.P_trace h fun hz => (h.idle hz).1 hb] at hp
  rcases hp with (hp | hp) | hp
  · exact Or.inl ((T.box hb).out p hp)
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (T.run_box hb p hp))

end Sit

end IGBlueprint.Lib.N11_4Src
