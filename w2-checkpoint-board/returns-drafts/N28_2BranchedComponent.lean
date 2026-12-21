import IGBlueprint.Lib.N30_1AttachedChart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint SphereRiemann

/-- A connected compact locally connected exterior joined to two
simple compact recorded prefixes has extended uniformizations on
all complementary components. The two attachments may be at any
points of the closed exterior. -/
theorem branched_component_chart {K : Region} (hK : IsCompact K)
    (hKc : IsConnected K) (hKn : K.Nontrivial) (hKl : LocConn K)
    {a b : ℝ→ℂ} (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hai : InjOn a (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (hAa : (K∩pt '' arc a).Nonempty) (hAb : (K∩pt '' arc b).Nonempty)
    {S : Region} (hS : IsComp (K∪pt '' arc a∪pt '' arc b)ᶜ S) :
    ∃ F, Extended F disc S := by
  let A := pt '' arc a
  let B := pt '' arc b
  have hAc : IsCompact A := (isCompact_Icc.image_of_continuousOn ha).image OnePoint.continuous_coe
  have hBc : IsCompact B := (isCompact_Icc.image_of_continuousOn hb).image OnePoint.continuous_coe
  have hAcon : IsConnected A := ((isConnected_Icc zero_le_one).image a ha).image pt
    OnePoint.continuous_coe.continuousOn
  have hBcon : IsConnected B := ((isConnected_Icc zero_le_one).image b hb).image pt
    OnePoint.continuous_coe.continuousOn
  have hAl : LocConn A := HydroTrack.locConn_pt_image (N30_1AttachedChart.locConn_arc ha hai)
  have hBl : LocConn B := HydroTrack.locConn_pt_image (N30_1AttachedChart.locConn_arc hb hbi)
  have hU : IsCompact (K∪A∪B) := (hK.union hAc).union hBc
  have hUcon : IsConnected (K∪A∪B) := by
    obtain ⟨z,hz⟩ := hAb
    exact IsConnected.union ⟨z,Or.inl hz.1,hz.2⟩ (IsConnected.union hAa hKc hAcon) hBcon
  have hUn : (K∪A∪B).Nontrivial := hKn.mono (subset_union_left.trans subset_union_left)
  have hUl : LocConn (K∪A∪B) := HydroTrack.locConn_union (hK.union hAc).isClosed hBc.isClosed
    (HydroTrack.locConn_union hK.isClosed hAc.isClosed hKl hAl) hBl
  exact SphereRiemann.exists_extended hU hUcon hUn (locallyConnectedSpace_of_locConn hUl) hS

end IGBlueprint.Lib.N28_2
