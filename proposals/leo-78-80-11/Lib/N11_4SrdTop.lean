import IGBlueprint.Lib.N11_4SrdFrt
import IGBlueprint.Lib.N11_4SqgA
import IGBlueprint.Lib.N11_4SqgRoot
import IGBlueprint.Lib.N11_4ShaGeo
import IGBlueprint.Lib.N11_4SqfReg
import IGBlueprint.Lib.N10_7Scale
import IGBlueprint.Lib.N8_2ArcJoin
import IGBlueprint.Lib.N11_4ShgWay

/-! # Node 11.4, the middle of a walk: the first end after the first stroke (`HeldStepA`)

`up_zm`: the two changes of coordinates. `ray_part`: the wall up to `-20L` lies on the ray, near the end. `stroke_in`: the path from the box, in the coordinates of the
shields, lies in `C`; it uses only `CenW`, so the proof holds
for both texts of `HullA.cen`. `heldStepA`: the part A4 of `SetStepA`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqg (HullA Sound Held HeldStepA rayArc arc₁ arc₂ arcY up outer)
open IGBlueprint.Lib.N12_2Fin (tip)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph}

theorem up_zm (Φ : Strand A) (e : End) (p : Sph) : up Φ e (zm e (Φ.h e) p) = p := dil_cancel (e.sign * Φ.h e) p

theorem zm_up (Φ : Strand A) (e : End) (p : Sph) : zm e (Φ.h e) (up Φ e p) = p := zm_dil e (Φ.h e) p

theorem zoom_trace (e : End) (h : ℝ) (c : Curve) : (zoomEnd e h c).trace = zm e h '' c.trace :=
  N62_6Fin.trace_map' (zm_cont e h).continuousOn

theorem up_ray (Φ : Strand A) (e : End) (s : Side) : up Φ e '' closure s.physicalRay = closure s.physicalRay := by
  have h := N10_7.image_ray107 (inv_pos.2 (Real.exp_pos (e.sign * Φ.h e))) id s
  rw [inv_inv, image_comp, image_id, image_id] at h
  exact h

/-- The wall up to the level `-20L`. -/
theorem ray_part (e : End) (s : Side) {L : ℝ} (hL : 0 < L) {q : Sph} (hq : q ∈ ((e.outward (alongRay s)).through (extendedLevel e (-(20 * L)))).trace) :
    q ∈ closure s.physicalRay ∧ q ∈ e.near (-(40 * L)) := by
  set c := e.outward (alongRay s) with hc
  have cr := N11_3Fin.run_cont c
  have ct : c.trace = closure s.physicalRay := by rw [hc, N11_4Sha.out_tr, N11_4Sdy.ray_tr]
  have cs : InjOn c.run I := N12_2Fin.out_simple (N7_3Fin.alongRay_simple s)
  obtain ⟨T, hT, off, -, e1⟩ := seg_through cr I0 I1 (level_closed e (-(20 * L)))
  simp only [sub_zero, one_mul, zero_add] at off e1
  rw [← seg_run c] at e1
  rw [e1] at hq
  obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hT hT.1).1 hq
  have hI := mem_I I0 hT hu
  refine ⟨ct ▸ ⟨u, hI, rfl⟩, ?_⟩
  by_cases k : c.run u ∈ e.near (-(20 * L))
  · exact N12_2Fin.near_anti (by linarith) k
  · obtain ⟨v, hv, h5⟩ := meets' cr (N12_2Fin.out_start (N11_4Sdy.ray_half s)) hI k
    have vI := mem_I I0 hI hv
    have h6 : T ≤ v := not_lt.1 fun h => off v vI h h5
    rw [le_antisymm (hu.2.trans h6) hv.2]
    exact N12_2Fin.level_near (by linarith) h5

/-- What is used of the clause `HullA.cen`: only the piece after the joint. It follows from the clause of 12-24, 00:56 CET, and from the corrected one (F114A1.md). -/
def CenW (J : Junction) (s : Side) (C : Set Sph) : Prop := ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → ∀ r₀ ∈ I, ∀ t ∈ Icc r₀ 1,
  c.run r₀ ∈ N11_4Sqg.inner (J.edge J.h s) → c.run t ∉ J.e.near (-(20 * J.L)) → (∀ r ∈ Icc r₀ t, c.run r ∈ closure half \ outer (J.edge J.h s)) →
    (∀ r ∈ Icc 0 t, c.run r ∈ closure half) → c.run '' Icc r₀ t ⊆ C

theorem cenW {J : Junction} {i : Bool} {s : Side} (H : HullA J i s N C) (hb : N11_4Sde.Boxed i J.e (J.p.wall s)) : CenW J s C := by
  intro c hc hs r₀ h0 t ht hi hf ho hh
  first
  | exact H.cen hb c hc hs r₀ h0 t ht hi hf ho
  | exact fun q hq => by
      obtain ⟨r, hr, rfl⟩ := hq
      exact H.cen hb c hc hs t ⟨h0.1.trans ht.1, ht.2⟩ hf hh ⟨⟨r, ⟨h0.1.trans hr.1, hr.2⟩, rfl⟩, (ho r hr).2⟩

/-- **The path from the box lies in `C`.** -/
theorem stroke_in (S : Sound Φ) (H : HullA Φ.J₀ Φ.i Φ.s N C) (hL : 0 < Φ.L) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u)
    (so : Sofar Φ z.y z.u z.m) (hv : zm Φ.a (Φ.h Φ.a) z.u.1.start ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v)
    (hw : zm Φ.a (Φ.h Φ.a) z.u.1.finish ∈ N11_4Sqg.inner (Φ.J₀.edge Φ.J₀.h Φ.s)) {p : Sph} (hp : p ∈ z.m.trace) : zm Φ.a (Φ.h Φ.a) p ∈ C := by
  have hb' : N11_4Sde.Boxed Φ.i Φ.J₀.e (Φ.J₀.p.wall Φ.s) := by rw [S.b₀.at_, S.b₀.prof]; exact hb
  have half_ : ∀ q ∈ z.P.trace, zm Φ.a (Φ.h Φ.a) q ∈ closure half := fun q hq => by
    rw [(N11_4Sqf.P_eq h hi).1] at hq
    exact N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (N11_4Ssa.way_half h hq)
  have ht := N11_4Sqf.P_trace h hi
  have link : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).finish = (zoomEnd Φ.a (Φ.h Φ.a) z.m).start := by
    have e1 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).finish = zm Φ.a (Φ.h Φ.a) z.u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
    have e2 : (zoomEnd Φ.a (Φ.h Φ.a) z.m).start = zm Φ.a (Φ.h Φ.a) z.m.start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
    rw [e1, e2, h.link]
  obtain ⟨⟨t, htI, ⟨c, hc, T, hT, eT⟩, far, tail⟩, dj⟩ := so.boxed hb
  set j := (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).join (zoomEnd Φ.a (Φ.h Φ.a) z.m) with hj
  have jt : j.trace = zm Φ.a (Φ.h Φ.a) '' z.u.1.trace ∪ zm Φ.a (Φ.h Φ.a) '' z.m.trace := by
    rw [hj, N7_3Fin.trace_join link, zoom_trace, zoom_trace]
  have jh : j.trace ⊆ closure half := by
    rw [jt]
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact half_ q (ht ▸ Or.inl (Or.inr hq))
    · exact half_ q (ht ▸ Or.inr hq)
  have js : j.start ∈ (Φ.J₀.edge Φ.J₀.h Φ.s).box.v := by
    have e1 : j.start = (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).start := N8_2Arc.tail_join_start link
    have e2 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).start = zm Φ.a (Φ.h Φ.a) z.u.1.start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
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
  have jm : ∀ r ∈ Icc r₀ 1, j.run r ∈ zm Φ.a (Φ.h Φ.a) '' z.m.trace := fun r hr => by
    rw [← zoom_trace, e3]; exact (seg_mem jr h0 I1 h0.2).2 ⟨r, hr, rfl⟩
  have jw : j.run r₀ ∈ N11_4Sqg.inner (Φ.J₀.edge Φ.J₀.h Φ.s) := by
    have e4 : (zoomEnd Φ.a (Φ.h Φ.a) z.u.1).finish = zm Φ.a (Φ.h Φ.a) z.u.1.finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
    rw [← (seg_ends jr I0 h0).2, ← e2, e4]; exact hw
  have hmem : zm Φ.a (Φ.h Φ.a) p ∈ (zoomEnd Φ.a (Φ.h Φ.a) z.m).trace := by rw [zoom_trace]; exact ⟨p, hp, rfl⟩
  rw [e3] at hmem
  obtain ⟨r, hr, er⟩ := (seg_mem jr h0 I1 h0.2).1 hmem
  rcases le_or_gt t r with k | k
  · refine H.far ⟨half_ p (ht ▸ Or.inr hp), fun k' => ?_⟩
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

/-- **A4. After the first stroke.** -/
theorem heldStepA : HeldStepA := by
  intro A Φ N₀ B₀ z N C S H hz hf hb
  have h : Ready Φ N₀ B₀ z := hz.1
  have hm : z.μ = .launch := by
    cases k : z.μ with
    | fresh => exact absurd k hf
    | launch => rfl
    | idle => exact absurd hb (h.idle k).1
  have hi : z.μ ≠ .idle := by rw [hm]; exact Mode.noConfusion
  have hL : 0 < Φ.L := S.b₀.len ▸ S.b₀.ok.pos
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := fun e => by
    have key : ∀ {e : End} {J : Junction}, Based Φ.p Φ.L A e J → (A e).valid Φ.p e Φ.L := fun {e J} B => by
      have := B.ok.valid
      rwa [B.lab, B.prof, B.at_, B.len] at this
    rcases end_cases Φ.i e with k | k
    · subst k; exact key S.b₀
    · subst k; exact key S.b₁
  have G : Geo Φ := N11_4Sdc.geo_of hv S.b₀ S.b₁ (by linarith) S.ok
  have hb' : N11_4Sde.Boxed Φ.i Φ.J₀.e (Φ.J₀.p.wall Φ.s) := by rw [S.b₀.at_, S.b₀.prof]; exact hb
  obtain ⟨f1, f2, f3, f4⟩ := front_out G S.ok S.b₀ h hb
  obtain ⟨l0, -, l2, so, -⟩ := h.launch hm
  have hle : Φ.i = false → Φ.a.wallValue Φ.u ≤ 0 := fun hi => by
    unfold N11_4Sde.Boxed at hb
    rw [hi] at hb
    exact le_of_lt hb
  have ew := (N11_4Sqf.P_eq h hi).1
  have ht := N11_4Sqf.P_trace h hi
  have cl : ∀ q ∈ z.P.trace, zm Φ.a (Φ.h Φ.a) q ∈ closure half := fun q hq =>
    N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (N11_4Ssa.way_half h (ew ▸ hq))
  have ea : arc₂ Φ 0 (key Φ z) = zoomEnd Φ.a (Φ.h Φ.a) z.u.1 := ite_eq_left hb
  have win : ∀ {q : Sph}, q ∉ wnd Φ Φ.a → zm Φ.a (Φ.h Φ.a) q ∉ Φ.J₀.e.near (-(6 * Φ.J₀.L)) := fun {q} hq k => by
    rw [S.b₀.at_, S.b₀.len] at k
    exact hq (N12_2Fin.near_anti (by linarith) ((zoom_mem_near Φ.a (Φ.h Φ.a) _ _).1 k))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    refine ⟨zm Φ.a (Φ.h Φ.a) q, ?_, up_zm Φ _ q⟩
    rw [ht] at hq
    rcases hq with (hq | hq) | hq
    · refine Or.inl (Or.inl (H.front hb' _ ?_ f1 (f2 ⟨q, hq, rfl⟩)))
      rw [zoom_trace]
      rintro _ ⟨p, hp, rfl⟩
      refine N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (N11_4Ssa.way_half h ?_)
      obtain ⟨τ, hτ, -, -, e1⟩ := path_times G h.way.dep.hit
      rw [e1] at hp
      obtain ⟨u, hu, rfl⟩ := (seg_mem (N11_3Fin.run_cont _) I0 hτ hτ.1).1 hp
      exact ⟨u, mem_I I0 hτ hu, rfl⟩
    · rw [ea, zoom_trace]; exact Or.inr ⟨q, hq, rfl⟩
    · exact Or.inl (Or.inr (stroke_in S H hL h hi hb so f3 f4 hq))
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ ((Φ.J₀.e.outward (alongRay Φ.s)).through (extendedLevel Φ.J₀.e (-(20 * Φ.J₀.L)))).trace := hq
    rw [S.b₀.at_, S.b₀.len] at hq'
    obtain ⟨k1, k2⟩ := ray_part Φ.a Φ.s hL hq'
    have k3 : up Φ Φ.a q ∈ closure Φ.s.physicalRay := up_ray Φ Φ.a Φ.s ▸ mem_image_of_mem _ k1
    refine ⟨((N11_4Sha.ray_wal h.around.first hle).symm.subset ⟨k3, ?_⟩).1, k3⟩
    have := (zoom_mem_near Φ.a (Φ.h Φ.a) (-(40 * Φ.L)) (up Φ Φ.a q)).1 (by rw [show dilation (Real.exp (-(Φ.a.sign * Φ.h Φ.a))) (up Φ Φ.a q) = q from zm_up Φ Φ.a q]; exact k2)
    exact N12_2Fin.near_anti (by linarith) this
  · refine ⟨zm Φ.a (Φ.h Φ.a) z.d.launch, H.far ⟨?_, win ?_⟩, up_zm Φ _ _⟩
    · rw [l0]; exact cl _ (ht ▸ Or.inr ⟨1, I1, rfl⟩)
    · rw [l0]; exact fun k => l2 (Or.inl k)
  · intro p hp hn
    by_contra k
    exact hn ⟨zm Φ.a (Φ.h Φ.a) p, Or.inr (H.far ⟨N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) hp, win k⟩), up_zm Φ _ p⟩
  · exact N11_4Sqg.goal_off S.b₀ S.b₁ (by linarith) S.ok h
  · obtain ⟨σ, τ, K⟩ := N11_4Ssa.cut_front G h.way.front
    refine N11_4Ssa.way_near G S.b₀ h ?_
    rw [K.path, K.fin]
    exact (seg_mem (N11_3Fin.run_cont _) I0 K.hτ K.hτ.1).2 ⟨τ, ⟨K.hτ.1, le_rfl⟩, rfl⟩

end IGBlueprint.Lib.N11_4Srd
