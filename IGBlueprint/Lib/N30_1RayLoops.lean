import IGBlueprint.Lib.N28_1JordanGeom
import IGBlueprint.S28Loops

/-! The actual closed ray traversal in 28.1 is a Jordan loop, and
its excluded seed is on its bounded side. These are the geometric
inputs for compact truncation of the stopped prefixes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N30_1RayLoops

/-- A closed ray traversal in 28.1 is a Jordan loop whose seed is
strictly on the bounded side. -/
theorem closes_jordan {e : PlaneRay} {u t : ℝ} (hc : ContinuousOn e.η (Icc u t))
    (h : e.closes u t) :
    IsJordanCurve (e.η '' Icc u t) ∧ 0 ∈ jordanIn (e.η '' Icc u t) := by
  obtain ⟨hut,he,hi,hzero,hpole,-⟩ := h
  have hJ := isJordanCurve_image_loop hut hc hi he
  refine ⟨hJ,?_⟩
  have h0 : (0 : ℂ) ∈ jordanIn (e.η '' Icc u t) ∪ jordanOut (e.η '' Icc u t) :=
    InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut _ ▸ hzero
  exact h0.resolve_right (fun h => hpole (pt_mem_unboundedComp_of_jordanOut hJ h))

end IGBlueprint.Lib.N30_1RayLoops
