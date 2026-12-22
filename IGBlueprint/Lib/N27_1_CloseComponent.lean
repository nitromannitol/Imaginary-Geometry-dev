import IGBlueprint.Lib.N27_1TipCut

/-! Node 27.1, card 58: the component containing the escape path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem CloseComponent {W : Set ℂ} {G : Set Sph} (hw : IsConnected W) (hg : pt '' W ⊆ G)
    {p : ℂ} (hp : p ∈ closure W) (hz : (0 : ℂ) ∈ closure W) :
    ∃ U : Set Sph, IsComp G U ∧ pt p ∈ closure U ∧ pt 0 ∈ closure U := by
  obtain ⟨z, hzW⟩ := hw.nonempty
  have hzG : pt z ∈ G := hg (mem_image_of_mem pt hzW)
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hc : IsPreconnected (pt '' W) := hw.isPreconnected.image pt hpt.continuousOn
  have hsub : pt '' W ⊆ connectedComponentIn G (pt z) :=
    hc.subset_connectedComponentIn (mem_image_of_mem pt hzW) hg
  have hm : MapsTo pt W (connectedComponentIn G (pt z)) := fun w hw' =>
    hsub (mem_image_of_mem pt hw')
  exact ⟨connectedComponentIn G (pt z), ⟨pt z, hzG, rfl⟩,
    map_mem_closure hpt hp hm, map_mem_closure hpt hz hm⟩

end IGBlueprint.Lib.N27_1
