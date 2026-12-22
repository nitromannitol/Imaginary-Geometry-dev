import IGBlueprint.Lib.N28_2BridgeDefs

/-! A point off the last loop is fresh on the true strand. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

theorem fresh_of_new {p : Seed} {x : PlanePair p} (hx : PlaneReg p x) (i j : ℤ) {u t S s : ℝ}
    (hc : x.1.closes u t) (hts : t < s) (hsS : s < S) (hi : InjOn x.1.η (Icc t S))
    (hs : x.1.η s ∉ x.1.η '' Icc u t) : (strand p x i j).fresh s := by
  obtain ⟨hI, hpos, hloc⟩ := hx.strand i j
  refine ⟨hloc s, ⟨by rw [hI]; trivial, le_refl s⟩, fun N hN hcl => ?_⟩
  rw [hI, hpos, univ_inter] at hcl
  have hsub : Iic s \ N ⊆ Iic t ∪ (Icc t s \ interior N) := by
    rintro y ⟨hy, hyN⟩
    rcases le_total y t with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨h, hy⟩, fun h' => hyN (interior_subset h')⟩
  have hcl' := closure_mono (image_mono hsub) hcl
  rw [image_union, closure_union] at hcl'
  rcases hcl' with h | h
  · rcases N27_3.closure_tail hx.cont.continuousOn hx.start h with h2 | h2
    · exact hx.ne s h2
    · exact hs (hx.loop u t hc s hts h2)
  · have hK : IsCompact (Icc t s \ interior N) := isCompact_Icc.diff isOpen_interior
    rw [(hK.image hx.cont).isClosed.closure_eq] at h
    obtain ⟨y, hy, hys⟩ := h
    have h2 : y = s := hi ⟨hy.1.1, hy.1.2.trans hsS.le⟩ ⟨hts.le, hsS.le⟩ hys
    exact hy.2 (h2 ▸ mem_interior_iff_mem_nhds.2 hN)

end IGBlueprint.Lib.N28_2
