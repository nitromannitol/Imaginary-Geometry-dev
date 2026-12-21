import IGBlueprint.Traversals

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A continuous increasing local clock carries the full right-hand
neighborhood filter onto the right-hand filter at its matched time. -/
theorem eventually_right_clock_iff {R : ℝ → ℝ} {s : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 s) (hmono : StrictMonoOn R J) (hc : ContinuousOn R J)
    (P : ℝ → Prop) :
    (∀ᶠ x in 𝓝[>] s, P (R x)) ↔ ∀ᶠ y in 𝓝[>] (R s), P y := by
  have hs := mem_of_mem_nhds hJ
  have hRc := (hc s hs).continuousAt hJ
  constructor
  · intro h
    obtain ⟨b,hb,hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hJ
    let w := s+min (ε/2) ((b-s)/2)
    have hsw : s < w := by dsimp [w]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.2 hb))]
    have hwb : w < b := by dsimp [w]; linarith [min_le_right (ε/2) ((b-s)/2)]
    have hsub : Icc s w ⊆ J := by
      intro x hx
      apply hball
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hx.1)]
      dsimp [w] at hx
      linarith [hx.2,min_le_left (ε/2) ((b-s)/2)]
    have hRw := hmono hs (hsub ⟨hsw.le,le_rfl⟩) hsw
    apply mem_nhdsGT_iff_exists_Ioo_subset.2
    refine ⟨R w,hRw,?_⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc hsw.le (hc.mono hsub) ⟨hy.1.le,hy.2.le⟩
    have hxs : s < x := lt_of_le_of_ne hx.1 (fun he => hy.1.ne (by rw [he,hxy]))
    rw [← hxy]
    exact hP ⟨hxs,hx.2.trans_lt hwb⟩
  · intro h
    obtain ⟨b,hb,hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    have hupper : ∀ᶠ x in 𝓝 s, R x < b := hRc.eventually (Iio_mem_nhds hb)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hJ,
      eventually_nhdsWithin_of_eventually_nhds hupper,self_mem_nhdsWithin] with x hx hxb hxs
    exact hP ⟨hmono hs hx hxs,hxb⟩

/-- A continuous increasing local clock also carries the full left-hand
neighborhood filter onto the matched left-hand filter. -/
theorem eventually_left_clock_iff {R : ℝ → ℝ} {s : ℝ} {J : Set ℝ}
    (hJ : J ∈ 𝓝 s) (hmono : StrictMonoOn R J) (hc : ContinuousOn R J)
    (P : ℝ → Prop) :
    (∀ᶠ x in 𝓝[<] s, P (R x)) ↔ ∀ᶠ y in 𝓝[<] (R s), P y := by
  have hs := mem_of_mem_nhds hJ
  have hRc := (hc s hs).continuousAt hJ
  constructor
  · intro h
    obtain ⟨b,hb,hP⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hJ
    let w := s-min (ε/2) ((s-b)/2)
    have hws : w < s := by dsimp [w]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.2 hb))]
    have hbw : b < w := by dsimp [w]; linarith [min_le_right (ε/2) ((s-b)/2)]
    have hsub : Icc w s ⊆ J := by
      intro x hx
      apply hball
      rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hx.2)]
      dsimp [w] at hx
      linarith [hx.1,min_le_left (ε/2) ((s-b)/2)]
    have hRw := hmono (hsub ⟨le_rfl,hws.le⟩) hs hws
    apply mem_nhdsLT_iff_exists_Ioo_subset.2
    refine ⟨R w,hRw,?_⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc hws.le (hc.mono hsub) ⟨hy.1.le,hy.2.le⟩
    have hxs : x < s := lt_of_le_of_ne hx.2 (fun he => hy.2.ne (by rw [← he,hxy]))
    rw [← hxy]
    exact hP ⟨hbw.trans_le hx.1,hxs⟩
  · intro h
    obtain ⟨b,hb,hP⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    have hlower : ∀ᶠ x in 𝓝 s, b < R x := hRc.eventually (Ioi_mem_nhds hb)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hJ,
      eventually_nhdsWithin_of_eventually_nhds hlower,self_mem_nhdsWithin] with x hx hbx hxs
    exact hP ⟨hbx,hmono hx hs hxs⟩

end IGBlueprint.Lib.N28_2
