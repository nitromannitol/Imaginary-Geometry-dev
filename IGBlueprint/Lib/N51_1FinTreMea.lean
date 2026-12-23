import IGBlueprint.Lib.N51_1FinTreGeo

/-!
# Node 51.1, the step `TreeMeas`

A boundary branch is the image by a homeomorphism of the path read from the field of the changed word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_1Fin.Tre

open IGBlueprint IGBlueprint.Lib

/-- **The step `TreeMeas`.** -/
theorem _root_.IGBlueprint.Lib.N51_1Fin.treeMeas : TreeMeas := by
  intro _ K w hK hw v hv
  have hK0 : 0 < K := by linarith [hK.1]
  by_cases h0 : v = pt 0
  · have : targetBranch K w v = fun _ => Curve.const (pt 0) := funext fun g => by unfold targetBranch; exact ite_eq_left h0
    rw [this]; exact aemeasurable_const
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · have : targetBranch K w pole = graphPath K w := funext fun g => by
      unfold targetBranch; rw [ite_eq_right h0, ite_eq_left rfl]
    rw [this]; exact (N15_6.fieldGraph_graphPath hK0 hw.1.1).1.aemeasurable
  · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
    have hh : pt (x : ℂ) ∉ half := (N4_5B.realPt_mem_frontier x).2
    have hp : pt (x : ℂ) ≠ pole := OnePoint.coe_ne_infty _
    have : targetBranch K w (pt x) = (fun c : Curve => c.map (targetMap x)) ∘ graphPath K (w.retarget K x) ∘ targetField K x := funext fun g => by
      unfold targetBranch
      rw [ite_eq_right h0, ite_eq_right hp, ite_eq_right hh]; rfl
    rw [this]
    have h1 : AEMeasurable (graphPath K (w.retarget K x)) ((w.field K).map (targetField K x)) := by
      rw [N49_3Fin.target_law hK0 hw.1.1 hx]
      exact (N15_6.fieldGraph_graphPath hK0 (N35_3.sums35 K w hK.1 hw x hx).1).1.aemeasurable
    exact (N61_1.measurable_cmap (N33_1FinBd.mob_target hx).cont).comp_aemeasurable
      (h1.comp_aemeasurable (N33_1FinBd.measurable_targetField hx).aemeasurable)

end IGBlueprint.Lib.N51_1Fin.Tre
