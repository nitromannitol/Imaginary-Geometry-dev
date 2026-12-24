import IGBlueprint.Lib.N11_4TfaPth
import IGBlueprint.Lib.N11_4TffLev

/-! # Node 11.4, the third gate: a flank with a shield label

`flank_more`: the times of a flank which uses the label (as `N11_4Rfl.flankPath_of`, with the last visit of the gate `v` and the way behind it).
`shield_strand`: such a flank is a strand. `hid`, `arcQ`: what lies behind the cut, and the places of the central arc, in the coordinates of the shields. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

theorem flank_more {A : ArcLabel} {e : End} {L : ℝ} (hL : 0 < L) (hE : A.B.valid) (hT : Through A.broad e L 12)
    {K : Set Curve} (hK : ∀ y ∈ K, Staged e L y) {c : Curve} {h : ℝ} (hc : halfChord c) (sc : c.Simple)
    (hu : A.uses e false (zoomEnd e h c)) (hs : startIn K e (20 * L) (15 * L) (centralPart A e (zoomEnd e h c))) :
    ∃ s t, N11_4Rfl.FlankPath A e L K (pth e h c.run) s t ∧ pth e h c.run s ∈ A.B.v ∧ (∀ u ∈ I, s < u → pth e h c.run u ∉ A.B.v) ∧
      Way A e (seg (pth e h c.run) s 0) ∧ pth e h c.run t ∉ e.near (-(20 * L)) ∧
      pth e h c.run s ∈ A.B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} := by
  have hcc := N11_3Fin.run_cont c
  have hF := pth_cont e h hcc
  have hh := pth_half e h hc
  obtain ⟨u1, -, u3⟩ := hu
  rw [outward_zoom] at u1 u3
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times hE hF u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  have hV : centralPart A e (zoomEnd e h c) = seg (pth e h c.run) s 1 := by
    unfold centralPart
    rw [outward_zoom]
    exact (box_times hE hF a1 a2 a3 a4 a5 a6).2.2.2
  rw [hV] at hs
  obtain ⟨r, hr, k1, k2, k3⟩ := (N11_4Arr.seg_startIn hF hsI I1 K e _ _).1 hs
  set t := s + (1 - s) * r with ht
  have hst : s ≤ t := by nlinarith [hsI.2, hr.1]
  have htI : t ∈ I := mid_mem hsI I1 hr
  have tr : (seg (pth e h c.run) s 0).trace = pth e h c.run '' Icc 0 s := by
    rw [seg_trace hF hsI I0, uIcc_of_ge hsI.1]
  have fol : (A.broad).follows (seg (pth e h c.run) s 0) := by
    rw [a7, seg_rev hF I0 hsI] at u3
    exact u3
  have hnear : ∀ u ∈ Icc 0 s, pth e h c.run u ∈ e.near (-(4 * L)) := fun u hu => by
    refine follows_near hT.banks fol ?_ (tr ▸ ⟨u, hu, rfl⟩)
    rw [tr]
    rintro _ ⟨v, hv, rfl⟩
    exact hh v ⟨hv.1, hv.2.trans hsI.2⟩
  have hfar : ∀ u ∈ Icc t 1, pth e h c.run u ∉ e.near (-(15 * L)) := fun u hu => by
    rcases hsI.2.eq_or_lt with h1 | h1
    · have : u = t := le_antisymm (hu.2.trans (h1 ▸ hst)) hu.1
      rw [this]
      exact k3 r ⟨le_rfl, hr.2⟩
    · have h2 : 0 < 1 - s := by linarith
      have e1 : s + (1 - s) * ((u - s) / (1 - s)) = u := by rw [mul_div_cancel₀ _ h2.ne']; ring
      rw [← e1]
      refine k3 _ ⟨?_, (div_le_one h2).2 (by linarith [hu.2])⟩
      rw [le_div_iff₀ h2]
      have := hu.1
      rw [ht] at this
      linarith
  have hst' := N11_4Rfl.staged_seg hF hsI htI hst (hK _ k1)
  have oc := outward_ends (e := e) (z := zoomEnd e h c) (N6_5.halfChord_map_dilation hc (Real.exp_pos _))
  rw [outward_zoom, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oc
  refine ⟨s, t, ⟨hF, pth_inj e h sc, hh, oc.1, oc.2, ⟨a1.1, hst⟩, htI, hnear,
    fun u hu => N11_4Rfl.follows_mem fol (tr ▸ ⟨u, hu, rfl⟩), k1, hfar, fun u hu v hv huv k => ?_⟩, a3, a6, ⟨?_, ?_, ?_, fol, ?_⟩, k2, ?_⟩
  · have h1 : s ≤ u := by
      by_contra h1
      exact k (near_mono (by linarith) (hnear u ⟨hu.1, (not_le.1 h1).le⟩))
    rcases le_or_gt v t with h2 | h2
    · exact hst' u ⟨h1, huv.trans h2⟩ v ⟨h1.trans huv, h2⟩ huv k
    · exact N11_4Rfl.not_near_mono (by linarith) (hfar v ⟨h2.le, hv.2⟩)
  · rw [tr]
    rintro _ ⟨v, hv, rfl⟩
    exact hh v ⟨hv.1, hv.2.trans hsI.2⟩
  · rw [(seg_ends hF hsI I0).1]; exact a3
  · rw [(seg_ends hF hsI I0).2]; exact oc.1
  · rw [seg_rev hF hsI I0, ← a7]; exact u1.1
  · have h1 := u1.2.1.2.2.2.1
    rw [(box_times hE hF a1 a2 a3 a4 a5 a6).1] at h1
    obtain ⟨z, hz, e1⟩ := h1 ((seg_mem hF hsI a2 a1.2).2 ⟨s, ⟨le_rfl, a1.2⟩, rfl⟩)
    obtain ⟨w, hw, e2⟩ := a3
    have e3 := hE.2.1 hz.1.1 hw.1 (e1.trans e2.symm)
    exact ⟨z, ⟨hz.1.1, e3 ▸ hw.2, hz.1.2.le⟩, e1⟩

variable (J : Junction)

/-- What lies behind the cut of the flank on the side `t`, in the coordinates of the shields. -/
def hid (t : Side) : Set Sph :=
  if J.e.wallValue (J.p.wall t) = 0 then closure t.physicalRay ∩ closure (lev J 0)
  else (J.A.edge J.h t).B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} ∪ closure (⋃ r ∈ {r | Way (J.A.edge J.h t) J.e r}, r.trace)

/-- The places of the central arc of the flank on the side `t`, up to the level `20L`. -/
def arcQ (t : Side) : Set Sph :=
  if J.e.wallValue (J.p.wall t) = 0 then closure t.physicalRay ∩ (cap J 20 \ lev J 0)
  else closure half ∩ ({q | ∃ y ∈ J.edgeK J.h t, q ∈ y.trace} ∩ cap J 20)

variable {J}

theorem flank_some {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) : J.flank .redraw t = some (J.edgePiece t) := ite_eq_left h

theorem flank_none {t : Side} (h : J.e.wallValue (J.p.wall t) = 0) : J.flank .redraw t = none := ite_eq_right (not_not.2 h)

/-- **A flank with a shield label is a strand.** -/
theorem shield_strand (hJ : J.OK) {t : Side} (h : J.e.wallValue (J.p.wall t) ≠ 0) {D k ε : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D k c)
    (hε : ∀ y ∈ J.edgeK J.h t, ∀ a b c : ℝ, a ∈ I → c ∈ I → a ≤ b → b ≤ c → y.run a ∈ cap J 8 → y.run b ∉ lev J 11 → y.run c ∈ cap J 20 →
      2 * ε ≤ rdist J (y.run c) (y.run a)) :
    ∃ s τ T, Strand J (hid J t) (arcQ J t) ε (path J D c) s τ T ∧ s < τ ∧ c.run (dir J s) ∈ cutOf J .redraw t D ∧
      ∀ u ∈ I, s < u → c.run (dir J u) ∉ cutOf J .redraw t D := by
  have hL := hJ.pos
  rw [flank_some h] at hf
  obtain ⟨⟨-, -, u3⟩, h2⟩ := hf
  have hB := hJ.models.edgeBox J.h t h
  have hK := (hJ.central.edgeCompact J.h t h).2
  obtain ⟨s, T, P, hv, hv', hw, h20, -⟩ := flank_more hL (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h) (fun y hy => (hK y hy).2.2.2.1) hc sc u3 h2
  have P' : N11_4Rfl.FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (path J D c) s T := P
  have h20' : path J D c T ∉ lev J 20 := h20
  obtain ⟨τ, hτ, hr, -, ht⟩ := first_time J P'.cont P'.t_mem P'.start h20'
  have hsI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have hs4 : ∀ u ∈ Icc 0 s, path J D c u ∈ lev J 4 := P.near
  have htop : path J D c τ ∉ lev J 20 := fun k => ((mem_lev J).1 k).2.ne ((mem_level J).1 ht).2
  have hsτ : s < τ := by
    by_contra k
    exact htop (lev_mono hL (by norm_num) (hs4 τ ⟨hτ.1, not_lt.1 k⟩))
  have hw' : Way (J.A.edge J.h t) J.e (seg (path J D c) s 0) := hw
  have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some h]; rfl
  have mem : ∀ u ∈ Icc s T, ∃ x ∈ I, (seg (path J D c) s T).run x = path J D c u ∧ True := fun u hu => by
    obtain ⟨θ, -, -, h3, -, -, h6⟩ := run_seg P'.cont P'.inj hsI.1 (hsτ.trans_le hτ.2) P.t_mem.2
    obtain ⟨x, hx, rfl⟩ := h3 hu
    exact ⟨x, hx, h6 x hx, trivial⟩
  refine ⟨s, τ, T, ⟨P'.cont, P'.inj, P'.half, P'.start, P'.fin, hsI.1, hsτ.le, hτ.2, P.t_mem.2, hr, ht, fun u hu => ?_, fun u hu h1 => ?_, P.far, h20', P.late,
    fun a b c' ha hab hbc hc' h8 h11 h20 => ?_⟩, hsτ, ?_, fun u hu hsu => ?_⟩
  · unfold hid
    rw [ite_eq_right h]
    refine Or.inr (subset_closure (mem_biUnion hw' ?_))
    rw [seg_trace P'.cont hsI I0, uIcc_of_ge hsI.1]
    exact ⟨u, hu, rfl⟩
  · unfold arcQ
    rw [ite_eq_right h]
    obtain ⟨x, hx, e, -⟩ := mem u hu
    exact ⟨P'.half u ⟨hsI.1.trans hu.1, hu.2.trans P.t_mem.2⟩, ⟨_, P'.arc, x, hx, e⟩, h1⟩
  · obtain ⟨θ, h1, -, h3, -, -, h6⟩ := run_seg P'.cont P'.inj hsI.1 (hsτ.trans_le hτ.2) P.t_mem.2
    obtain ⟨a, ha', rfl⟩ := h3 ⟨ha, (hab.trans hbc).trans hc'⟩
    obtain ⟨b, hb', rfl⟩ := h3 ⟨ha.trans hab, hbc.trans hc'⟩
    obtain ⟨d, hd', rfl⟩ := h3 ⟨(ha.trans hab).trans hbc, hc'⟩
    have := hε _ P'.arc a b d ha' hd' ((h1.le_iff_le ha' hb').1 hab) ((h1.le_iff_le hb' hd').1 hbc)
    rw [h6 a ha', h6 b hb', h6 d hd'] at this
    exact this h8 h11 h20
  · rw [hg, mem_gate]; exact hv
  · rw [hg, mem_gate]; exact hv' u hu hsu

end IGBlueprint.Lib.N11_4Tfa
