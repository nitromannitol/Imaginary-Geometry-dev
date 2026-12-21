import IGBlueprint.Lib.N28_2RetainedGap

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A retained circle point in the closure of a radial survivor and
outside its compact trace has a whole small interior half-neighborhood
in the survivor component. This gives actual open access to that gap. -/
theorem retained_gap_open_access {r : Radial} {d : ℝ≥0} {z : ℂ}
    (hg : diskGenerated r.W d) (hc : ContinuousOn r.tip (Icc 0 d))
    (hz : z ∈ closure (r.dom d)) (hm : z ∉ r.trace d) :
    ∃ ε > 0, ball z ε ∩ D ⊆ r.dom d := by
  have htr : IsClosed (r.trace d) := (isCompact_Icc.image_of_continuousOn hc).isClosed
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (htr.isOpen_compl.mem_nhds hm)
  let K := ball z ε ∩ D
  have hDom : r.dom d = connectedComponentIn (D \ r.trace d) 0 := hg.2.2.2.2.2
  have hsub : K ⊆ D \ r.trace d := fun x hx => ⟨hx.2,hball hx.1⟩
  have hconn : IsPreconnected K := ((convex_ball z ε).inter (convex_ball (0 : ℂ) 1)).isPreconnected
  obtain ⟨w,hwB,hwD⟩ := mem_closure_iff.1 hz (ball z ε) isOpen_ball (mem_ball_self hε)
  have hwK : w ∈ K := ⟨hwB, (show r.dom d ⊆ D from hDom ▸
    (connectedComponentIn_subset (D \ r.trace d) 0).trans sdiff_subset) hwD⟩
  have hwC : w ∈ connectedComponentIn (D \ r.trace d) 0 := hDom ▸ hwD
  have hcomp := hconn.subset_connectedComponentIn hwK hsub
  rw [← connectedComponentIn_eq hwC] at hcomp
  exact ⟨ε,hε,hDom.symm ▸ hcomp⟩

end IGBlueprint.Lib.N28_2
