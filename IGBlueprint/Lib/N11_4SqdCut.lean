import IGBlueprint.Lib.N11_4SqdLay
import IGBlueprint.Lib.N11_4TfbTop

/-! # Node 11.4, the middle of a walk: the part of the half plane which is left after the gate has been shut -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Tfr (rect_open rect_conv open_img arc_closed)

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {L : ℂ → Sph}

/-- What the new chord sees, in the chart of the old one. -/
def cutPart (E : Comparison 1) (L : ℂ → Sph) : Set Sph := E.before.common ∪ L '' rect

/-- The far end of the long rectangle. -/
def fin : Set ℂ := {p | p ∈ long ∧ p.re = 4}

theorem fin_long : fin ⊆ long := fun _ h => h.1
theorem fin_compact : IsCompact fin := long_compact.inter_right (isClosed_eq Complex.continuous_re continuous_const)
theorem mid_compact : IsCompact transverse := N11_4Tfb.trans_compact

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g L)
include hL

theorem Low.closed_mid : IsClosed (L '' transverse) := arc_closed (hL.cont.mono withRails_sub_long)
theorem Low.closed_fin : IsClosed (L '' fin) := (fin_compact.image_of_continuousOn (hL.cont.mono fin_long)).isClosed
theorem Low.closed_long : IsClosed (L '' long) := (long_compact.image_of_continuousOn hL.cont).isClosed

include hv hs

/-- A connected part of the half plane off the middle line which meets the common part lies in it. -/
theorem Low.join {W : Set Sph} (hW : IsPreconnected W) (hh : W ⊆ half \ L '' transverse) {c : Sph} (hc : c ∈ W) (hc' : c ∈ E.before.common) : W ⊆ E.before.common := by
  rw [hL.common_eq hv hs] at hc' ⊢
  rw [connectedComponentIn_eq hc']
  exact hW.subset_connectedComponentIn hc (by rw [wall_compl]; exact hh)

/-- **The rectangle beyond the middle line stays away from the common part.** -/
theorem Low.beyond {p : ℂ} (hp : p ∈ long) (h0 : 0 < p.re) : L p ∉ closure E.before.common := by
  intro k
  have hn : L p ∉ L '' transverse := by
    rintro ⟨t, ht, e⟩
    have := hL.inj hs (N11_4Scw.trans_long ht) hp e
    rw [← this, ht.2] at h0; exact lt_irrefl _ h0
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local (q := L p) (s := (L '' transverse)ᶜ) (mem_nhdsWithin_of_mem_nhds (hL.closed_mid.isOpen_compl.mem_nhds hn))
  obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 hWn
  obtain ⟨c, hcO, hc⟩ := mem_closure_iff.1 k O hO hqO
  have hsub := hL.join hv hs hWc (fun w hw => ⟨hWh hw, hW hw⟩) (hOs ⟨hcO, common_half hv hc⟩) hc
  have hcl : p ∈ closure (rect ∩ {z : ℂ | 0 < z.re}) := long_closure (m := ⟨2, 1/2⟩) ⟨by norm_num, by norm_num⟩ hp fun t ht ht1 => by
    show 0 < (p + t • ((⟨2, 1/2⟩ : ℂ) - p)).re
    have : (p + t • ((⟨2, 1/2⟩ : ℂ) - p)).re = p.re + t * (2 - p.re) := by simp
    rw [this]; nlinarith
  have h1 := ((hL.cont p hp).mono fun z hz => rect_sub_long hz.1).mem_closure_image (s := rect ∩ {z : ℂ | 0 < z.re}) hcl
  obtain ⟨_, hzO, z, hz, rfl⟩ := mem_closure_iff.1 h1 O hO hqO
  exact lt_asymm hz.2 ((hL.side hv hs hz.1).1 (hsub (hOs ⟨hzO, hL.maps (rect_inn hz.1)⟩)))

/-- The inner points before the middle line belong to the common part, also at the near end. -/
theorem Low.ahead {p : ℂ} (hp : p ∈ Inn) (h0 : p.re < 0) : L p ∈ E.before.common := by
  have hS : IsPreconnected (Inn ∩ {z : ℂ | z.re < 0}) := (inn_conv.inter (convex_halfSpace_re_lt 0)).isPreconnected
  refine hL.join hv hs (hS.image _ (hL.cont.mono fun z hz => hz.1.1)) ?_ ⟨⟨-1, 1/2⟩, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩, rfl⟩ (hL.front_mem hv hs) ⟨p, ⟨hp, h0⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨hL.maps hz.1, ?_⟩
  rintro ⟨t, ht, e⟩
  have := hL.inj hs (N11_4Scw.trans_long ht) hz.1.1 e
  have h1 : z.re < 0 := hz.2
  rw [← this, ht.2] at h1; exact lt_irrefl _ h1

theorem Low.cut_half : cutPart E L ⊆ half := by
  rintro _ (h | ⟨p, hp, rfl⟩)
  · exact common_half hv h
  · exact hL.maps (rect_inn hp)

theorem Low.common_open : IsOpen E.before.common := by
  rw [hL.common_eq hv hs]
  exact (wall_closed mid_compact (hL.cont.mono N11_4Scw.trans_long)).isOpen_compl.connectedComponentIn

theorem Low.cut_open : IsOpen (cutPart E L) :=
  (hL.common_open hv hs).union (open_img rect_open (hL.cont.mono rect_sub_long) ((hL.inj hs).mono rect_sub_long) fun _ hz => hL.maps (rect_inn hz))

theorem Low.cut_conn : IsPreconnected (cutPart E L) := by
  refine IsPreconnected.union (L ⟨-1, 1/2⟩) (hL.front_mem hv hs) ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ (rect_conv.isPreconnected.image _ (hL.cont.mono rect_sub_long))
  rw [hL.common_eq hv hs]; exact isPreconnected_connectedComponentIn

theorem Low.cut_off : cutPart E L ⊆ half \ L '' fin := by
  refine fun q hq => ⟨hL.cut_half hv hs hq, ?_⟩
  rintro ⟨p, hp, rfl⟩
  rcases hq with h | ⟨z, hz, e⟩
  · exact hL.beyond hv hs hp.1 (by rw [hp.2]; norm_num) (subset_closure h)
  · have := hL.inj hs (rect_sub_long hz) hp.1 e
    have h1 := hz.1
    rw [this, hp.2] at h1; norm_num at h1

theorem Low.cut_closure : closure (cutPart E L) ⊆ closure E.before.common ∪ L '' long := by
  rw [cutPart, closure_union]
  exact union_subset_union_right _ (closure_minimal (image_mono rect_sub_long) hL.closed_long)

/-- What is left is relatively closed in the half plane without the end of the gate. -/
theorem Low.cut_closed {q : Sph} (hq : q ∈ closure (cutPart E L)) (hh : q ∈ half) (hn : q ∉ L '' fin) : q ∈ cutPart E L := by
  have key : ∀ p ∈ long, q = L p → q ∈ cutPart E L := by
    rintro p hp rfl
    have hi := (hL.half_iff hs hp).1 hh
    rcases lt_or_ge p.re 0 with h | h
    · exact Or.inl (hL.ahead hv hs hi h)
    · have h4 : p.re ≠ 4 := fun e => hn ⟨p, ⟨hp, e⟩, rfl⟩
      exact Or.inr ⟨p, ⟨abs_lt.2 ⟨by linarith, lt_of_le_of_ne (abs_le.1 hp.1).2 h4⟩, hi.2⟩, rfl⟩
  rcases hL.cut_closure hv hs hq with h | ⟨p, hp, e⟩
  · by_cases k : q ∈ L '' transverse
    · obtain ⟨p, hp, e⟩ := k
      exact key p (N11_4Scw.trans_long hp) e.symm
    · exact Or.inl (hL.closure_common hv hs h hh k)
  · exact key p hp e.symm

/-- A connected part of the half plane off the end of the gate which meets what is left lies in it. -/
theorem Low.cut_join {W : Set Sph} (hW : IsPreconnected W) (hh : W ⊆ half \ L '' fin) {c : Sph} (hc : c ∈ W) (hc' : c ∈ cutPart E L) : W ⊆ cutPart E L :=
  hW.subset_of_closure_inter_subset (hL.cut_open hv hs) ⟨c, hc, hc'⟩ fun _ hq => hL.cut_closed hv hs hq.1 (hh hq.2).1 (hh hq.2).2

/-- **What is left is what the end of the gate cuts off.** -/
theorem Low.cut_eq : cutPart E L = connectedComponentIn (wall L fin)ᶜ (L rCenter) := by
  have hc : L rCenter ∈ cutPart E L := Or.inr ⟨_, N11_4Scw.rCenter_rect, rfl⟩
  rw [wall_compl]
  refine Subset.antisymm ((hL.cut_conn hv hs).subset_connectedComponentIn hc (hL.cut_off hv hs)) ?_
  exact hL.cut_join hv hs isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn (hL.cut_off hv hs hc)) hc

/-- **It is locally connected at each point of its closure.** -/
theorem Low.cut_local {q : Sph} (hq : q ∈ closure (cutPart E L)) : LocalAt (cutPart E L) q := by
  intro s hs'
  obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 hs'
  by_cases k : q ∈ L '' fin
  · obtain ⟨p, hp, rfl⟩ := k
    have hb := hL.beyond hv hs hp.1 (by rw [hp.2]; norm_num)
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 ((hL.cont p hp.1).preimage_mem_nhdsWithin (hO.mem_nhds hqO))
    refine ⟨L '' (Metric.ball p r ∩ rect), ?_, ?_, ((convex_ball p r).inter rect_conv).isPreconnected.image _ (hL.cont.mono fun z hz => rect_sub_long hz.2)⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hOs ⟨hrs ⟨hz.1, rect_sub_long hz.2⟩, Or.inr ⟨z, hz.2, rfl⟩⟩
    · have hK : IsClosed (L '' (long \ Metric.ball p r)) :=
        ((long_compact.diff Metric.isOpen_ball).image_of_continuousOn (hL.cont.mono sdiff_subset)).isClosed
      refine mem_nhdsWithin.2 ⟨(closure E.before.common)ᶜ ∩ (L '' (long \ Metric.ball p r))ᶜ, isClosed_closure.isOpen_compl.inter hK.isOpen_compl, ⟨hb, ?_⟩, ?_⟩
      · rintro ⟨z, hz, e⟩
        rw [hL.inj hs hz.1 hp.1 e] at hz
        exact hz.2 (Metric.mem_ball_self hr)
      · rintro _ ⟨⟨h1, h2⟩, h | ⟨z, hz, rfl⟩⟩
        · exact absurd (subset_closure h) h1
        · exact ⟨z, ⟨by_contra fun h => h2 ⟨z, ⟨rect_sub_long hz, h⟩, rfl⟩, hz⟩, rfl⟩
  · obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local (q := q) (s := O ∩ (L '' fin)ᶜ) (mem_nhdsWithin_of_mem_nhds ((hO.inter hL.closed_fin.isOpen_compl).mem_nhds ⟨hqO, k⟩))
    obtain ⟨O', hO', hqO', hOs'⟩ := mem_nhdsWithin.1 hWn
    obtain ⟨c, hcO, hc⟩ := mem_closure_iff.1 hq O' hO' hqO'
    have hsub := hL.cut_join hv hs hWc (fun w hw => ⟨hWh hw, (hW hw).2⟩) (hOs' ⟨hcO, hL.cut_half hv hs hc⟩) hc
    exact ⟨W, fun w hw => hOs ⟨(hW hw).1, hsub hw⟩, nhdsWithin_mono _ (hL.cut_half hv hs) hWn, hWc⟩

/-- The end of the gate, the rails and the common part lie in the closure. -/
theorem Low.long_sub : L '' long ⊆ closure (cutPart E L) := by
  rintro _ ⟨p, hp, rfl⟩
  exact closure_mono subset_union_right (((hL.cont p hp).mono rect_sub_long).mem_closure_image (long_sub_closure hp))

end

end IGBlueprint.Lib.N11_4Sqd
