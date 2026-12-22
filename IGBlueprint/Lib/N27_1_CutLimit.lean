import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_ComponentAvoid

/-! Node 27.1, card 77: the chart limit at a boundary parameter off the artificial segment. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem CutLimit {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hf : Extended F half U)
    {V : Window} (hv : points V = {z : ℂ | z + Complex.I ∈ IGBlueprint.H \ K})
    {t : ℝ} {z : ℂ} (hz : F (realPt t) = pt z) (ha : z ∉ seg q d '' Icc 0 1) :
    z - Complex.I ∉ points V ∧
    Tendsto (fun z => localCoord F z - Complex.I) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (z - Complex.I)) := by
  have hsub := ComponentAvoid (p := 0) hu hf.1.2.1.1
  have hUh : U ⊆ half := hsub.1.trans diff_subset
  have hfr : F (realPt t) ∈ frontier U :=
    N25_6.extended_half_maps_frontier hf hUh (N17_2Far.pt_real_mem t)
  rw [hz] at hfr
  refine ⟨fun h => ?_, ?_⟩
  · rw [hv] at h
    have h' : z - Complex.I + Complex.I ∈ IGBlueprint.H \ K := h
    rw [sub_add_cancel] at h'
    rcases hsub.2 hfr with h1 | ⟨w, hw, he⟩
    · exact h1 ⟨z, h'.1, rfl⟩
    · have : w = z := OnePoint.coe_injective he
      subst this
      rcases hw with hw | hw
      · exact h'.2 hw
      · exact ha hw
  · have hc : ContinuousWithinAt F (closure half) (realPt t) :=
      hf.2 _ (frontier_subset_closure (N17_2Far.pt_real_mem t))
    exact (tendsto_localCoord_of_continuousWithinAt hc hz).sub_const Complex.I

end IGBlueprint.Lib.N27_1
