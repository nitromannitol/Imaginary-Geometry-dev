import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.N61_1B

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3 InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- At the interior base seed, the actual local continuation has the
same initial two cumulatives as its original ambient continuation. -/
theorem pocket_ready_of_ambient {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {x : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt (v-u)) (hw : (b.word k v θ).ready) :
    ((wordSteps k (pocketWord p (b.word k u θ) (-2))).word k x 0).ready := by
  let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
  have hx0 : p.atReal x=v-u := by rw [Pocket.atReal,h0]; rfl
  have hl := pocket_base_limits (u := u) (θ := θ) hk hb hp hx
  rw [hx0,sub_add_cancel] at hl
  apply N61_1.ready_of (word_ordered d k x 0)
  have hseedL : -2 < (b.word k v θ).cum .left 0 := by
    by_contra h
    apply hw.2
    left
    rw [N61_1.sum_filter_left]
    exact le_of_not_gt h
  have hseedR : -2 < (b.word k v θ).cum .right 0 := by
    by_contra h
    apply hw.2
    right
    rw [N61_1.sum_filter_right]
    exact le_of_not_gt h
  intro s
  cases s with
  | left =>
    rw [left_cum_height hk (wordSteps_valid k _) x 0 le_rfl,sub_zero,hl.1,zero_mul,add_zero]
    rw [left_cum_height hk hb v θ le_rfl,sub_zero] at hseedL
    exact hseedL
  | right =>
    rw [right_cum_height hk (wordSteps_valid k _) x 0 le_rfl,add_zero,hl.2,zero_mul,add_zero]
    rw [right_cum_height hk hb v θ le_rfl,add_zero] at hseedR
    exact hseedR

end IGBlueprint.Lib.N5_2
