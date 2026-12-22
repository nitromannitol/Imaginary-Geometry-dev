import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far

/-! Node 27.1, card 70: a finite real preimage of a boundary point. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem FiniteEnd {S : Sph ≃ₜ Sph} (hs : S '' half = disc)
    {a : Sph} (ha : a ∈ closure disc) (hn : a ∉ disc) (hp : S pole ≠ a) :
    ∃ x : ℝ, S (realPt x) = a := by
  obtain ⟨b, hSb⟩ : ∃ b, S b = a := ⟨S.symm a, S.apply_symm_apply a⟩
  have hbc : b ∈ closure half := by
    have : S b ∈ S '' closure half := by rw [S.image_closure, hs, hSb]; exact ha
    obtain ⟨y, hy, he⟩ := this
    exact S.injective he ▸ hy
  have hbn : b ∉ half := fun h => hn (by rw [← hs]; exact ⟨b, h, hSb⟩)
  have hfr : b ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]; exact ⟨hbc, hbn⟩
  rcases N17_2Far.frontier_half_cases hfr with h | ⟨r, h⟩
  · exact absurd (show S pole = a by rw [← h]; exact hSb) hp
  · exact ⟨r, show S (pt (r : ℂ)) = a by rw [← h]; exact hSb⟩

end IGBlueprint.Lib.N27_1
