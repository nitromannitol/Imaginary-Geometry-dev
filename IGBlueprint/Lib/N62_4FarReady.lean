import IGBlueprint.Lib.N62_4ProbeHeight
import IGBlueprint.Lib.N5_2WeightRead
import InteractingSLE.Spec.Restart.FCK2BdryVisit
import IGBlueprint.Lib.N61_1B

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 Restart.FCPlumb

/-- Admissible incident heights on the actual physical ray give ready
translated seed weights, even when central original weights are illegal. -/
theorem far_probe_ready {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {s : Side} {v : ℝ} (hv : v∈s.ray) (hv0 : v≠0)
    (hf : ∀ t,v∈t.ray → Far w t v) (hm : v∉w.marks)
    (hg : w.total s∈Ioo (-2) 0) (hm' : -2<w.total s.opp) :
    ((N7_1H.stepsOf k w).word k v 0).ready := by
  let b := N7_1H.stepsOf k w
  have hb := N7_1H.stepsOf_valid k w
  obtain ⟨hL,hR⟩ := far_probe_safe hk hw hv hv0 hf hm hg hm'
  apply N61_1.ready_of (word_ordered b k v 0)
  intro r
  cases r with
  | left =>
    rw [left_cum_height hk hb _ _ le_rfl,sub_zero,zero_mul,add_zero,cumWeightLeft_gt_iff hk]
    exact hL le_rfl
  | right =>
    rw [right_cum_height hk hb _ _ le_rfl,add_zero,zero_mul,add_zero,cumWeightRight_gt_iff hk]
    exact hR le_rfl

/-- Every point on a far pocket base has strict weight in the actual
translated word. The legal incident height is read in the correct direction. -/
theorem far_probe_strict_read {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {s r : Side} {v z : ℝ} (hv : v∈s.ray) (hz : z∈r.ray) (hy : z+v≠0)
    (hf : ∀ t,z+v∈t.ray → Far w t (z+v)) (hm : z+v∉w.marks)
    (hg : w.total s∈Ioo (-2) 0) (hm' : -2<w.total s.opp) :
    -2<((N7_1H.stepsOf k w).word k v 0).cum r |z| := by
  let b := N7_1H.stepsOf k w
  have hb := N7_1H.stepsOf_valid k w
  obtain ⟨hL,hR⟩ := far_probe_safe hk hw hv hy hf hm hg hm'
  cases r with
  | left =>
    have hz' : z<0 := by simpa [Side.ray,Side.sign] using hz
    rw [left_cum_height hk hb _ _ (abs_nonneg z),abs_of_neg hz',sub_neg_eq_add,add_comm v z,
      zero_mul,add_zero,cumWeightLeft_gt_iff hk]
    exact hL (by linarith)
  | right =>
    have hz' : 0<z := by simpa [Side.ray,Side.sign] using hz
    rw [right_cum_height hk hb _ _ (abs_nonneg z),abs_of_pos hz',add_comm v z,
      zero_mul,add_zero,cumWeightRight_gt_iff hk]
    exact hR (by linarith)

end IGBlueprint.Lib.N62_4
