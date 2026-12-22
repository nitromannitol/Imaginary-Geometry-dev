import IGBlueprint.Lib.DefectA06Cut

/-!
# Two maps which agree on the trace of a curve have the same image of the curve
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.CurveMapCongr

theorem map_congr {c : Curve} {f f' : SphereMap} (h : EqOn f f' c.trace) :
    c.map f = c.map f' := by
  unfold Curve.map Curve.ofFun
  congr 2
  funext p
  refine propext (forall_congr' fun u => ?_)
  show p u = f (c.run u) ↔ p u = f' (c.run u)
  rw [h ⟨u, u.2, rfl⟩]

end IGBlueprint.Lib.CurveMapCongr
