import IGBlueprint.Lib.N28_2TrialMerger

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- A matched helper continues to be fresh along a simple new
segment as long as that segment misses its entire earlier closed
history. The assertion uses the actual earlier closure including
possible seed and past accumulation points. -/
theorem freshInterval_of_clear_extension {a : Passage} {r t : ℝ}
    (hrt : r<t) (hI : Icc r t⊆a.I) (hc : ContinuousOn a.pos (Icc r t))
    (hi : InjOn a.pos (Icc r t)) (hArc : ∀ s∈Icc r t,a.localArc s)
    (hr : a.fresh r) (hClear : Disjoint (a.earlier r) (a.pos '' Ioc r t)) :
    a.freshInterval r t := by
  refine ⟨hrt,hI,fun s hs => ?_⟩
  rcases hs.1.lt_or_eq with hrs|hEq
  · refine ⟨hArc s hs,⟨hI hs,le_rfl⟩,?_⟩
    intro N hN hclos
    obtain ⟨V,hVsub,hVo,hsV⟩ := mem_nhds_iff.1 hN
    let K := Icc r s \ V
    have hKc : IsCompact K := isCompact_Icc.inter_right hVo.isClosed_compl
    have hKsub : K⊆Icc r t := sdiff_subset.trans (Icc_subset_Icc_right hs.2)
    have hClosed : IsClosed (a.earlier r ∪ a.pos '' K) :=
      isClosed_closure.union (hKc.image_of_continuousOn (hc.mono hKsub)).isClosed
    have hPast : a.pos '' ((a.I ∩ Iic s) \ N) ⊆ a.earlier r ∪ a.pos '' K := by
      rintro _ ⟨u,hu,rfl⟩
      rcases le_or_gt u r with hur|hru
      · exact Or.inl (subset_closure ⟨u,⟨hu.1.1,hur⟩,rfl⟩)
      · exact Or.inr ⟨u,⟨⟨hru.le,hu.1.2⟩,fun h => hu.2 (hVsub h)⟩,rfl⟩
    rcases closure_minimal hPast hClosed hclos with hOld|hNew
    · exact disjoint_left.1 hClear hOld ⟨s,⟨hrs,hs.2⟩,rfl⟩
    · obtain ⟨u,hu,he⟩ := hNew
      have hus := hi (hKsub hu) hs he
      exact hu.2 (hus.symm ▸ hsV)
  · exact hEq ▸ hr

/-- When two actual directed simple pieces coincide, disjointness
of the receiver's forward trace from the incoming helper history
can be read directly on the helper's own actual interval. -/
theorem freshInterval_after_matched_cut {a b : Passage} {r t u v : ℝ}
    (hrt : r<t) (huv : u<v) (ha : ContinuousOn a.pos (Icc r t))
    (hb : ContinuousOn b.pos (Icc u v)) (hB : Icc u v ⊆ b.I)
    (hbi : InjOn b.pos (Icc u v)) (hArc : ∀ s∈Icc u v,b.localArc s) (hu : b.fresh u)
    (hSame : a.piece r t = b.piece u v)
    (hClear : Disjoint (b.earlier u) (a.pos '' Ioc r t)) : b.freshInterval u v := by
  have hTrace : b.pos '' Icc u v = a.pos '' Icc r t := by
    rw [← interval_piece_finiteTrace huv hb,← interval_piece_finiteTrace hrt ha,hSame]
  have hStart : a.pos r=b.pos u := by
    have hh := congrArg Curve.start hSame
    rw [intervalRaw_piece a hrt.le ha,intervalRaw_piece b huv.le hb,
      start_ofRaw,start_ofRaw] at hh
    exact OnePoint.coe_injective (by simpa [intervalRaw,intervalTime] using hh)
  apply freshInterval_of_clear_extension huv hB hb hbi hArc hu
  apply hClear.mono_right
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨q,hq,hEq⟩ := hTrace ▸ mem_image_of_mem b.pos (Ioc_subset_Icc_self hs)
  have hqr : r<q := by
    refine lt_of_le_of_ne hq.1 fun he => ?_
    rw [← he,hStart] at hEq
    exact hs.1.ne (hbi ⟨le_rfl,huv.le⟩ (Ioc_subset_Icc_self hs) hEq)
  exact ⟨q,⟨hqr,hq.2⟩,hEq⟩

end IGBlueprint.Lib.N28_2
