import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_BetweenExists
import IGBlueprint.Lib.N9_3_SameRegion

set_option autoImplicit false

/-! 9.3/59. The chosen between chart realizes the two banks. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

theorem BetweenChosen {M : Curve} {W : Walks} (hm : Middle M)
    (hl : SafeWalks .left M W.1) (hr : SafeWalks .right M W.2) :
    ∃ U : Region, U ⊆ half ∧ IsBetween (shield W.1) (shield W.2) U
      (betweenChart (shield W.1) (shield W.2)) := by
  obtain ⟨U, f, hU, h⟩ := BetweenExists hm hl hr
  have hc : ∃ f, ∃ U, IsBetween (shield W.1) (shield W.2) U f := ⟨f, U, h⟩
  obtain ⟨V, hV⟩ : ∃ V, IsBetween (shield W.1) (shield W.2) V
      (betweenChart (shield W.1) (shield W.2)) := Classical.epsilon_spec hc
  have h0 : (shield W.1).start = pt 0 := hl.2.1.1
  have h1 : (shield W.1).finish = pole := hl.2.1.2.1
  have hf : StripChart f U (pt 0) pole := h0 ▸ h1 ▸ h.1
  have hg : StripChart (betweenChart (shield W.1) (shield W.2)) V (pt 0) pole := h0 ▸ h1 ▸ hV.1
  have e : U = V := by
    refine SameRegion hf hg fun s => ?_
    cases s
    · rw [h.2.2.2.1, hV.2.2.2.1]
    · rw [h.2.2.2.2, hV.2.2.2.2]
  exact ⟨V, e ▸ hU, hV⟩

end IGBlueprint.Lib.N9_3
