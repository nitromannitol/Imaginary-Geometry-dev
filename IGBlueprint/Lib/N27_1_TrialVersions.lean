import IGBlueprint.Lib.N27_1_PairSets
import IGBlueprint.Lib.N27_1_RecordMap
import IGBlueprint.Lib.N27_1_InputKernel
import IGBlueprint.Lib.N27_1_EligibleSet
import IGBlueprint.Lib.N27_1_SelectSlice
import IGBlueprint.Lib.N27_1_SelectKernel

/-! Node 27.1, item 13: the Borel trial versions, assembled from its pieces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

theorem trialVersions {k : ℝ} (hk : flowing k) : I13 k := by
  intro Ω mΩ d hv j
  obtain ⟨K,hK,hg,hi⟩ := SelectKernel hv.1
  obtain ⟨ρ,hm,hr⟩ := Versions.recordMap hv
  obtain ⟨R,hR,hG,hρ⟩ := Versions.inputKernel hv hm hr
  obtain ⟨E,hE,he⟩ := Versions.eligibleSet hv hG.1
  obtain ⟨jf,hj,h0,hinj,hsel,hs⟩ := Versions.selectSlice hv hR hG hE he
  obtain ⟨A,hA,ha,hb⟩ := Versions.pairSets hv hK hg hR hG hm hr hρ j
  refine ⟨⟨K,jf,R,E,A⟩,hK,hg,hi,hj,h0,hinj,hsel,hR,hG,hE,he,hA,ha,?_⟩
  filter_upwards [hs,hb] with r hs' hb'
  intro h
  obtain ⟨hlt,hjf⟩ := hs' h
  filter_upwards [hjf,hb' hlt] with x hx hy
  exact ⟨hx, by rw [hx]; exact hy⟩

end Items

end IGBlueprint.Lib.N27_1.Q025
