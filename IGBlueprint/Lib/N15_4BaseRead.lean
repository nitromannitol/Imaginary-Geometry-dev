import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.N5_2PocketReady

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2 InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- Reading the same heights along a strictly increasing genuine base
preserves the two initial weights, the genuine jump positions, and the
boundary heights away from the jumps after recentering at corresponding seeds. -/
theorem recentered_base_read {k x : ℝ} (hk : 0<k) {b d : Steps} (hb : b.valid) (hd : d.valid)
    {U S : Set ℝ} (hU : IsOpen U) (hS : S.Finite) {f : ℝ→ℝ}
    (hf : ContinuousOn f U) (hm : StrictMonoOn f U) (he : ∀ y∈U,y∉S → d.value y=b.value (f y))
    (hx : x∈U) (h0 : f x=0) (hw : (b.word k 0 0).ready) :
    let v := d.word k x 0
    let w := b.word k 0 0
    v.ready ∧ ∀ y∈U,(y-x∈v.marks ↔ f y∈w.marks) ∧
      (f y∉w.marks → v.heights k (y-x)=w.heights k (f y)) := by
  intro v w
  have hl (y : ℝ) (hy : y∈U) : leftLim d.value y=leftLim b.value (f y) ∧
      rightLim d.value y=rightLim b.value (f y) := by
    simpa only [add_zero] using one_sided_chart_heights hb hU hS hf hm (height:=0) (fun y hy hyS=>by rw [he y hy hyS,add_zero]) hy
  have hrdy : v.ready := by
    apply N61_1.ready_of (word_ordered d k x 0)
    have hseedL : -2<w.cum .left 0 := by
      by_contra h; apply hw.2; left; rw [N61_1.sum_filter_left]; exact le_of_not_gt h
    have hseedR : -2<w.cum .right 0 := by
      by_contra h; apply hw.2; right; rw [N61_1.sum_filter_right]; exact le_of_not_gt h
    have hlim := hl x hx
    rw [h0] at hlim
    intro s
    cases s with
    | left =>
      rw [left_cum_height hk hd x 0 le_rfl,sub_zero,hlim.1,zero_mul,add_zero]
      rw [left_cum_height hk hb 0 0 le_rfl,sub_zero,zero_mul,add_zero] at hseedL
      exact hseedL
    | right =>
      rw [right_cum_height hk hd x 0 le_rfl,add_zero,hlim.2,zero_mul,add_zero]
      rw [right_cum_height hk hb 0 0 le_rfl,add_zero,zero_mul,add_zero] at hseedR
      exact hseedR
  refine ⟨hrdy,?_⟩
  intro y hy
  have hlim := hl y hy
  have he0 : y-x=0 ↔ f y=0 := by
    rw [sub_eq_zero,←h0]
    exact ⟨fun h=>congrArg f h,fun h=>hm.injOn hy hx h⟩
  have hJ : y∈jumpSet d.value d.changes ↔ f y∈jumpSet b.value b.changes := by
    rw [mem_jumpSet_iff_lims_ne hd,mem_jumpSet_iff_lims_ne hb,hlim.1,hlim.2]
  have hmark : y-x∈v.marks ↔ f y∈w.marks := by
    change y-x∈(d.word k x 0).marks ↔ f y∈(b.word k 0 0).marks
    rw [marks_flowWord,marks_flowWord,sub_add_cancel,add_zero,he0,hJ]
  refine ⟨hmark,fun hn=>?_⟩
  have hnot : y-x∉v.marks := fun h=>hn (hmark.mp h)
  have hne : f y≠0 := fun he=>hn (Or.inl he)
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · have hneg' : y-x<0 := by
      by_contra! h
      have hh := hm.monotoneOn hx hy (show x ≤ y by linarith)
      rw [h0] at hh
      linarith
    rw [word_height_left_limit hk hd x 0 hneg' hnot,word_height_left_limit hk hb 0 0 hneg hn,
      show x+(y-x)=y by ring,zero_add,hlim.1]
  · have hpos' : 0<y-x := by
      by_contra! h
      have hh := hm.monotoneOn hy hx (show y ≤ x by linarith)
      rw [h0] at hh
      linarith
    rw [word_height_right_limit hk hd x 0 hpos',word_height_right_limit hk hb 0 0 hpos,
      show x+(y-x)=y by ring,zero_add,hlim.2]

end IGBlueprint.Lib.N15_4
