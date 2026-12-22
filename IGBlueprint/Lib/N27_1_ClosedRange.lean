import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far

/-! Node 27.1, card 67: boundary points of the range come from the circle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut
open HydroBdry

theorem ClosedRange {U : Set Sph} {g : SphereMap} (hg : Extended g disc U)
    {p : Sph} (hp : p ∈ closure U) (hn : p ∉ U) :
    ∃ a ∈ closure disc, a ∉ disc ∧ g a = p := by
  have hc : IsCompact (closure disc) := isClosed_closure.isCompact
  have hcl : IsClosed (g '' closure disc) := (hc.image_of_continuousOn hg.2).isClosed
  have hsub : U ⊆ g '' closure disc :=
    hg.1.2.2.1.surjOn.trans (image_mono subset_closure)
  obtain ⟨a, ha, rfl⟩ := closure_minimal hsub hcl hp
  exact ⟨a, ha, fun h => hn (hg.1.2.2.1.mapsTo h), rfl⟩

end IGBlueprint.Lib.N27_1
