import IGBlueprint.Lib.N11_4WlkTwin
import IGBlueprint.Lib.N11_4RflRoot

/-!
# Node 11.4, the departure of a walk: copies for `Fit`

Written by `scratch/F114K/gen.py` from `N11_4RflPath`, `N11_4RflArc`: the proofs are the same, with `Fit J` for `J.OK`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Wlk

/-! ### From `N11_4RflPath` -/

section

open IGBlueprint.Lib.N11_4Rfl

open Set Filter Topology

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

/-- **The flank which uses a shield label is such a path.** -/
theorem flankPath_of {A : ArcLabel} {e : End} {L : ℝ} (hL : 0 < L) (hE : A.B.valid) {n : ℝ} (hT : Through A.broad e L n)
    {K : Set Curve} (hK : ∀ y ∈ K, Staged e L y) {c : Curve} {h : ℝ} (hc : halfChord c) (sc : c.Simple)
    (hu : A.uses e false (zoomEnd e h c))
    (hs : startIn K e (20 * L) (15 * L) (centralPart A e (zoomEnd e h c))) :
    ∃ s t, FlankPath A e L K (pth e h c.run) s t := by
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
  obtain ⟨r, hr, k1, -, k3⟩ := (N11_4Arr.seg_startIn hF hsI I1 K e _ _).1 hs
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
  have hst' := staged_seg hF hsI htI hst (hK _ k1)
  have oc := outward_ends (e := e) (z := zoomEnd e h c) (N6_5.halfChord_map_dilation hc (Real.exp_pos _))
  rw [outward_zoom, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oc
  refine ⟨s, t, hF, pth_inj e h sc, hh, oc.1, oc.2, ⟨a1.1, hst⟩, htI, hnear,
    fun u hu => follows_mem fol (tr ▸ ⟨u, hu, rfl⟩), k1, hfar, fun u hu v hv huv k => ?_⟩
  have h1 : s ≤ u := by
    by_contra h1
    exact k (near_mono (by linarith) (hnear u ⟨hu.1, (not_le.1 h1).le⟩))
  rcases le_or_gt v t with h2 | h2
  · exact hst' u ⟨h1, huv.trans h2⟩ v ⟨h1.trans huv, h2⟩ huv k
  · exact not_near_mono (by linarith) (hfar v ⟨h2.le, hv.2⟩)

end

/-! ### From `N11_4RflArc` -/

section

open IGBlueprint.Lib.N11_4Rfl

open Set Filter Topology

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
  IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdg IGBlueprint.Lib.N11_4Fre

local notation "I" => unitInterval

variable {J : Junction} {x : DepChord}

theorem wall_flk {t : Side}
    (h0 : (x.c t).trace ∩ J.e.near (x.height J .redraw - 20 * J.L) ⊆ closure t.physicalRay) : flk J x t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay := by
  rintro _ ⟨⟨w, hw, rfl⟩, hz⟩
  have hf : (x.c t).trace ∩ J.e.near (x.height J .redraw - 20 * J.L) ⊆ closure t.physicalRay := h0
  have hw' := (zoom_mem_near J.e (x.height J .redraw) (-(20 * J.L)) w).1 hz
  rw [← sub_eq_add_neg] at hw'
  have hmem := hf ⟨hw, hw'⟩
  refine closure_mono ?_ (image_closure_subset_closure_image
    (depShift J .redraw x).continuous (mem_image_of_mem _ hmem))
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨Real.exp (-(J.e.sign * x.height J .redraw)) * u, ?_, (N61_1.dilation_realPt _ _).symm⟩
  show 0 < t.sign * (Real.exp (-(J.e.sign * x.height J .redraw)) * u)
  rw [mul_left_comm]
  exact mul_pos (Real.exp_pos _) hu

end

end IGBlueprint.Lib.N11_4Wlk
