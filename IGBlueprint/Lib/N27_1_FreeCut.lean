import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_Outward

/-! Node 27.1, card 57: the free side misses the cut set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem FreeCut {K : Set ℂ} (hk : K ⊆ closedBall Complex.I (1/2))
    {s : ℝ} {q : ℂ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, s * (seg q (-6*s) t).re ≤ 0) :
    pt '' freeSide s ⊆ half \ pt '' cutSet K q (-6*s) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
  rintro ⟨w, hw, hwz⟩
  have e : w = z := OnePoint.coe_injective hwz
  subst e
  rcases hw with hw | ⟨t, ht, hw⟩
  · exact absurd (mem_closedBall.1 (hk hw)) (not_le.2 hz.2.2)
  · have h1 := hseg t ht
    rw [hw] at h1
    exact absurd hz.2.1 (not_lt.2 h1)

end IGBlueprint.Lib.N27_1
