import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Node 27.1, card 178. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1


theorem MeanImaginary {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn F (sphere (0 : ℂ) r)) :
    Real.circleAverage (fun z => (F z).im) 0 r = (Real.circleAverage F 0 r).im := by
  have hi : CircleIntegrable F 0 r := hc.circleIntegrable hr.le
  unfold Real.circleAverage
  rw [Complex.smul_im]
  congr 1
  exact Complex.imCLM.intervalIntegral_comp_comm hi

end IGBlueprint.Lib.N27_1
