import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far

/-! Node 27.1, card 72: a component of the cut complement and its frontier. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem ComponentAvoid {K : Set ℂ} {p q : ℂ} {d : ℝ} {U : Set Sph}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hop : IsOpen U) :
    U ⊆ half \ pt '' cutSet K q d ∧
    frontier U ⊆ halfᶜ ∪ (pt '' cutSet K q d) := by
  obtain ⟨z, hz, rfl⟩ := hu
  refine ⟨connectedComponentIn_subset _ _, fun b hb => ?_⟩
  rw [hop.frontier_eq] at hb
  by_contra h
  rw [mem_union, not_or, mem_compl_iff, not_not] at h
  have hbG : b ∈ half \ pt '' cutSet K q d := ⟨h.1, h.2⟩
  have hpc : IsPreconnected (insert b (connectedComponentIn (half \ pt '' cutSet K q d) z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hb.1 subset_closure)
  exact hb.2 (hpc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
    (insert_subset hbG (connectedComponentIn_subset _ _)) (mem_insert _ _))

end IGBlueprint.Lib.N27_1
