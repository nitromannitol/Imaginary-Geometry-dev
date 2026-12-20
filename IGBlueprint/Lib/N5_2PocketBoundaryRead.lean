import IGBlueprint.Lib.N5_2BoundaryLimits
import IGBlueprint.Lib.N5_2PocketProfile

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3 InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- An ambient word reads the actual outward boundary limit, including
at passive candidates, whenever the centered site is off its marks. -/
theorem word_height_right_limit {k : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    (x θ : ℝ) {r : ℝ} (hr : 0<r) :
    (b.word k x θ).heights k r=rightLim b.value (x+r)+θ*QuantumZipper.chiC k := by
  rw [heights_right (word_ordered b k x θ) k hr.le,right_cum_height hk hb x θ hr.le]
  unfold Sec4.cumWeightRight
  have h := Sec4.sleLambda_pos hk
  field_simp [h.ne'] <;> ring

theorem word_height_left_limit {k : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    (x θ : ℝ) {r : ℝ} (hr : r<0) (hm : r∉(b.word k x θ).marks) :
    (b.word k x θ).heights k r=leftLim b.value (x+r)+θ*QuantumZipper.chiC k := by
  rw [heights_left (word_ordered b k x θ) k hr (fun i hi=>hm (Or.inr (Or.inl ⟨i,hi⟩))),abs_of_neg hr,
    left_cum_height hk hb x θ (neg_nonneg.2 hr.le),sub_neg_eq_add]
  unfold Sec4.cumWeightLeft
  have h := Sec4.sleLambda_pos hk
  field_simp [h.ne'] <;> ring

/-- At every genuine pocket base point, the corresponding one-sided
boundary limits equal the original field's angle-shifted limits. -/
theorem pocket_base_limits {k u θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {r : ℝ} (hr : r∈p.side.ray) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    leftLim d.value r=leftLim b.value (p.atReal r+u)+θ*QuantumZipper.chiC k ∧
      rightLim d.value r=rightLim b.value (p.atReal r+u)+θ*QuantumZipper.chiC k := by
  intro d
  obtain ⟨S,hS,he⟩ := pocket_height_read (u := u) (v := u) (θ := θ) hk hb hp
  have ho : IsOpen p.side.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  apply one_sided_chart_heights hb ho hS (f := fun y=>p.atReal y+u)
    ((N4_5ZE.continuousOn_hR hp).add continuousOn_const)
    (fun a ha b hb hab=>by linarith [pocket_atReal_strictMono hp ha hb hab])
    (fun y hy hyS=>(he y hy hyS).2.2.2) hr

/-- The recentered local and original ambient words identify exactly
the same genuine marks at corresponding points of the common flat. -/
theorem pocket_word_base_read {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {r x : ℝ} (hr : r∈p.side.ray) (hx : x∈p.side.ray)
    (h0 : p.atReal x=v-u) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let W := d.word k x 0
    let B := b.word k v θ
    let z := p.atReal r-(v-u)
    (r-x∈W.marks ↔ z∈B.marks) ∧
      (z∉B.marks → W.heights k (r-x)=B.heights k z) := by
  intro d W B z
  have hl := pocket_base_limits (u := u) (θ := θ) hk hb hp hr
  have hm := pocket_atReal_strictMono hp
  have he0 : r-x=0 ↔ z=0 := by
    dsimp [z]
    rw [sub_eq_zero,sub_eq_zero,←h0]
    exact ⟨fun h=>congrArg p.atReal h,fun h=>hm.injOn hr hx h⟩
  have hj : r∈jumpSet d.value d.changes ↔ p.atReal r+u∈jumpSet b.value b.changes := by
    rw [mem_jumpSet_iff_lims_ne (wordSteps_valid k _),mem_jumpSet_iff_lims_ne hb,hl.1,hl.2]
    exact not_congr add_right_cancel_iff
  have hmark : r-x∈W.marks ↔ z∈B.marks := by
    change r-x∈(d.word k x 0).marks ↔ z∈(b.word k v θ).marks
    rw [marks_flowWord,marks_flowWord,sub_add_cancel,he0,show z+v=p.atReal r+u by dsimp [z]; ring,hj]
  refine ⟨hmark,fun hn=>?_⟩
  have hW : r-x∉W.marks := fun he=>hn (hmark.1 he)
  have hz0 : z≠0 := fun h=>hn (Or.inl h)
  rcases lt_or_gt_of_ne hz0 with hneg|hpos
  · have hneg' : r-x<0 := by
      by_contra h
      have he := hm.monotoneOn hx hr (by linarith)
      rw [h0] at he
      dsimp [z] at hneg
      linarith
    rw [word_height_left_limit hk (wordSteps_valid k _) x 0 hneg' hW,word_height_left_limit hk hb v θ hneg hn]
    rw [show x+(r-x)=r by ring,show v+z=p.atReal r+u by dsimp [z]; ring,hl.1,zero_mul,add_zero]
  · have hpos' : 0<r-x := by
      by_contra h
      have he := hm.monotoneOn hr hx (by linarith)
      rw [h0] at he
      dsimp [z] at hpos
      linarith
    rw [word_height_right_limit hk (wordSteps_valid k _) x 0 hpos',word_height_right_limit hk hb v θ hpos]
    rw [show x+(r-x)=r by ring,show v+z=p.atReal r+u by dsimp [z]; ring,hl.2,zero_mul,add_zero]

end IGBlueprint.Lib.N5_2
