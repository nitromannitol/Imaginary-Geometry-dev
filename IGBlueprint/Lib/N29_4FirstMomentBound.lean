import IGBlueprint.Lib.N29_4WordBound
import IGBlueprint.Lib.N29_4ExteriorLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The exact first sine coefficient is uniformly bounded on a bounded
physical hull with bounded constant height shift. -/
theorem first_moment_bound {a : HalfPath} (ha : a.valid) (t : ℝ≥0) (q : ℝ) {w : Word}
    (hw : w.legal) (b W e : ℝ) {R E : ℝ} (hR : 0 < R)
    (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (ht : a.track t ⊆ closedBall (0 : ℂ) R)
    (hW : W ∈ Icc (a.edge .left t) (a.edge .right t)) (he : |e| ≤ E) :
    |-(Real.sqrt q)⁻¹*(2*readA a w t W e)| ≤
      |(Real.sqrt q)⁻¹| *(2+absTotal w .left+absTotal w .right+2*E)*(8*R^2+2*wordRadius w R)+
      |chi q| *(32*R^2) := by
  have h := (actual_force_readout ha q w b t W e).abs
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop (8*R+4*wordRadius w R+2)] with r hr
  exact uniform_force_mean ha t q w b W e hR hK
    (wordRadius_driver ha t w hR hK ht hW)
    ((edge_bound ha t hR hK ht .left).trans (wordRadius_ge w R))
    ((edge_bound ha t hR hK ht .right).trans (wordRadius_ge w R))
    (fun s i => wordRadius_mark ha t hw hR hK ht s i) he hr

end IGBlueprint.Lib.N29_4
