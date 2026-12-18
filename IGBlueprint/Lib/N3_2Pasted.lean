import IGBlueprint.Lib.N3_2Subcurve

/-! All clauses of pasting, including endpoints of accumulating disks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2
open N4_3Rep N4_5B

variable {c : Curve} (hc : Free c) {Y : Disks c → Curve} (hY : ∀ i, Piece c i (Y i))

theorem pasted_chord : halfChord (pastedPath hc hY) := by
  obtain ⟨ha,hb⟩ := end_contacts hc.2.1
  have h₀ := run_Phi (raw_inj hc hY) 0
  have h₁ := run_Phi (raw_inj hc hY) 1
  rw [Phi_zero _ (clock_pos (raw_inj hc hY))] at h₀
  rw [Phi_one _ (clock_pos (raw_inj hc hY))] at h₁
  refine ⟨h₀.trans ((paste_contact hc ha).trans hc.2.1.1),
    h₁.trans ((paste_contact hc hb).trans hc.2.1.2.1),?_⟩
  rw [pasted_trace]
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ contacts c
  · rw [paste_contact hc h]
    exact negative_subset h.2
  obtain ⟨p,hp,hs,hu⟩ := interval_exists hc hx h
  exact closure_mono ((N6_6Region.dom_in hp).trans diff_subset)
    (paste_in hc hY hp hs (Ioo_subset_Icc_self hu))

theorem pasted (hm : Thin c) : Pasted c (pastedPath hc hY) .left := by
  refine ⟨pasted_chord hc hY,pasted_simple hc hY,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
    rw [pasted_trace]
    exact ⟨x,hx,paste_contact hc ⟨hx,subset_closure hz⟩⟩
  · intro p hp hs
    refine ⟨?_,?_⟩
    · obtain ⟨he,hx⟩ := ends_pasted (Y := Y) hc hp hs
      obtain ⟨ha,hb⟩ := left_contacts hp hs
      rw [he,hx]
      exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le
    · rw [between_pasted hc hY hp hs]
      exact (hY (diskOf hp hs)).2.2.2
  · intro p q hp hs hq ht h
    rw [(ends_pasted (Y := Y) hc hp hs).2,(ends_pasted (Y := Y) hc hq ht).1]
    exact pasted_precedes hc hY (left_contacts hp hs).2.1 (left_contacts hq ht).1.1 h
  · rw [pasted_trace]
    rintro _ ⟨x,hx,rfl⟩
    refine closure_mono ?_ (((paste_cont hc hY x hx).mono diff_subset).mem_closure_image
      (gaps_dense hc hm hx))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨p,hp,hs,hu⟩ := interval_exists hc ht.1 ht.2
    refine mem_iUnion₂.mpr ⟨p,⟨hp,hs⟩,?_⟩
    rw [between_pasted hc hY hp hs,in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)

end IGBlueprint.Lib.N3_2
