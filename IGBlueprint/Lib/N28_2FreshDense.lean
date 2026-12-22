import IGBlueprint.Lib.N28_2StrandFresh
import IGBlueprint.Lib.N23_1Capacity

/-! Fresh times of the true strand are dense before its first closed loop,
and all times shortly before a time off the last loop are fresh. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

/-- A new point of a simple stretch is fresh, although the past before the
stretch may touch it later. -/
theorem fresh_of_not_trace {p : Seed} {x : PlanePair p} (hx : PlaneReg p x) (i j : ℤ)
    {v y : ℝ} (hvy : v ≤ y) (hi : InjOn x.1.η (Icc v y)) (hy : x.1.η y ∉ x.1.trace v) :
    (strand p x i j).fresh y := by
  obtain ⟨hI, hpos, hloc⟩ := hx.strand i j
  refine ⟨hloc y, ⟨by rw [hI]; trivial, le_refl y⟩, fun N hN hcl => ?_⟩
  rw [hI, hpos, univ_inter] at hcl
  have hsub : Iic y \ N ⊆ Iic v ∪ (Icc v y \ interior N) := by
    rintro w ⟨hw, hwN⟩
    rcases le_total w v with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨h, hw⟩, fun h' => hwN (interior_subset h')⟩
  have hcl' := closure_mono (image_mono hsub) hcl
  rw [image_union, closure_union] at hcl'
  rcases hcl' with h | h
  · exact hy (N27_3.closure_tail hx.cont.continuousOn hx.start h)
  · have hK : IsCompact (Icc v y \ interior N) := isCompact_Icc.diff isOpen_interior
    rw [(hK.image hx.cont).isClosed.closure_eq] at h
    obtain ⟨w, hw, hwy⟩ := h
    have h2 : w = y := hi hw.1 (right_mem_Icc.2 hvy) hwy
    exact hw.2 (h2 ▸ mem_interior_iff_mem_nhds.2 hN)

theorem fresh_dense {p : Seed} {x : PlanePair p} (hx : PlaneReg p x) (hg : x.1.generated)
    (i j : ℤ) {c t s : ℝ} (hi : InjOn x.1.η (Ico c t)) (hs : s ∈ Ioc c t) :
    ∃ᶠ s' in 𝓝[<] s, (strand p x i j).fresh s' := by
  rw [frequently_iff]
  intro U hU
  obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs.1).1 hU
  have hls : l < s := hl
  obtain ⟨v, hv1, hv2⟩ := exists_between (max_lt hs.1 hls)
  obtain ⟨w, hvw, hws⟩ := exists_between hv2
  have hcv : c < v := (le_max_left c l).trans_lt hv1
  have hlv : l < v := (le_max_right c l).trans_lt hv1
  obtain ⟨z, ⟨y, hy, rfl⟩, hyn⟩ := not_subset.1 (N29_1.not_retrace hg hvw)
  refine ⟨y, hlU ⟨hlv.trans_le hy.1, hy.2.trans_lt hws⟩, ?_⟩
  refine fresh_of_not_trace hx i j hy.1 (hi.mono fun r hr => ?_) hyn
  exact ⟨hcv.le.trans hr.1, (hr.2.trans hy.2).trans_lt (hws.trans_le hs.2)⟩

theorem fresh_before {p : Seed} {x : PlanePair p} (hx : PlaneReg p x) (i j : ℤ) {u t s : ℝ}
    (hc : x.1.closes u t) (hts : t < s) (hi : InjOn x.1.η (Icc t s))
    (hs : x.1.η s ∉ x.1.η '' Icc u t) :
    ∀ᶠ s' in 𝓝[<] s, (strand p x i j).fresh s' := by
  have hK : IsClosed (x.1.η '' Icc u t) := (isCompact_Icc.image hx.cont).isClosed
  have h1 : ∀ᶠ s' in 𝓝[<] s, x.1.η s' ∈ (x.1.η '' Icc u t)ᶜ :=
    nhdsWithin_le_nhds ((hx.cont.tendsto s).eventually (hK.isOpen_compl.mem_nhds hs))
  have h2 : ∀ᶠ s' in 𝓝[<] s, s' ∈ Ioo t s := Ioo_mem_nhdsLT hts
  filter_upwards [h1, h2] with s' h h'
  exact fresh_of_new hx i j hc h'.1 h'.2 hi h

end IGBlueprint.Lib.N28_2
