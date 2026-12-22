import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_ClearWall

/-! Card 9.3/06: the derivative tail is carried by the approach event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem TailSubset {p : Profile} (hw : p.one = none) {μ : Measure Curve} [IsProbabilityMeasure μ] (hm : ∀ᵐ c ∂μ, p.isMiddle c) {x h : ℝ} (hx : x ≠ 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    μ.real {c | 48 / h < sideD c x} ≤ μ.real (N9_2.approaches x h) := by
  have hle : μ {c | 48 / h < sideD c x} ≤ μ (N9_2.approaches x h) := by
    refine measure_mono_ae ?_
    filter_upwards [hm] with c hc htail
    by_contra hnot
    obtain ⟨s, hxs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases hx.lt_or_gt with hn | hp
      · exact ⟨Side.left, by simp only [Side.ray, Side.sign, mem_setOf_eq]; linarith⟩
      · exact ⟨Side.right, by simp only [Side.ray, Side.sign, mem_setOf_eq]; linarith⟩
    have hdisj : Disjoint c.trace s.physicalRay := hc.2.2.2 s (Or.inl hw)
    exact absurd (ClearWall hc.1 hc.2.1 hdisj hxs hh hnot) (not_le.2 htail)
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

end IGBlueprint.Lib.N9_3
