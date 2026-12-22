import IGBlueprint.Lib.N27_1HalfData

/-! Node 27.1, card 249: the geometry restricted to the cut time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem InitialGeometry {b : PlaneRay} {s T : ℝ} (hg : b.geometricTo T) (hs : s ≤ T) :
    b.geometricTo s ∧ reciprocalDisk (b.trace s) s (b.inv s) := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  have h : b.geometricTo s := by
    refine ⟨g0, g1.mono (Iic_subset_Iic.2 hs), g2.mono (Iic_subset_Iic.2 hs), fun u hu => ?_⟩
    obtain ⟨x0, x1, x2, x3⟩ := g3 u (hu.trans hs)
    exact ⟨x0, x1, x2.mono (fun t ht => le_trans ht hs), fun t ht => x3 t (le_trans ht hs)⟩
  exact ⟨h, (h.2.2.2 s le_rfl).2.1.1⟩

end IGBlueprint.Lib.N27_1
