import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_6ClosedHit

/-! Cutting at a target met later does not change an earlier cut (Node 27.4, card 163). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem through_earlier {c : Curve} {E F : Set Sph} (hE : IsClosed E)
    (hd : Disjoint (c.through E).trace F) :
    (c.through F).through E = c.through E := by
  have he := N4_1.firstTime_mem c E
  have hf := N4_1.firstTime_mem c F
  have hef : c.firstTime E ≤ c.firstTime F := by
    refine le_csInf (insert_nonempty _ _) fun t ht => ?_
    rcases ht with h1 | ⟨ht, htF⟩
    · rw [h1]
      exact he.2
    · by_contra hlt
      have h2 : c.run t ∈ (c.through E).trace := by
        unfold Curve.through
        rw [N15_1.trace_part c le_rfl he.1 he.2]
        exact ⟨t, ⟨ht.1, (not_le.1 hlt).le⟩, rfl⟩
      exact Set.disjoint_left.1 hd h2 htF
  by_cases hE' : Disjoint c.trace E
  · have e1 : (1 : ℝ) ≤ c.firstTime E := by
      refine le_csInf (insert_nonempty _ _) fun t ht => ?_
      rcases ht with h1 | ⟨ht, htE⟩
      · exact h1.ge
      · exact absurd htE (Set.disjoint_left.1 hE' ⟨t, ht, rfl⟩)
    have f1 : c.firstTime F = 1 := le_antisymm hf.2 (e1.trans hef)
    have f2 : c.through F = c := by
      unfold Curve.through
      rw [f1]
      exact N1_1.part_zero_one c
    rw [f2]
  · exact N4_6ClosedHit.through_part hf hef (N4_6ClosedHit.first_hits hE hE')

end IGBlueprint.Lib.N27_4
