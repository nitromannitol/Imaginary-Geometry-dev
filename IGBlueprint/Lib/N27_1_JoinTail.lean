import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_KeepFoot

/-! Node 27.1, card 229: joining the later tail to the escape component. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem JoinTail {a : PlaneRay} {s T : ℝ} (hs : s < T) (hc : Continuous a.η)
    {W : Set ℂ} (hw : IsConnected W) (ht : above a T ∈ closure W)
    (hz : (0 : ℂ) ∈ closure W) (hb : W ⊆ ball 0 2)
    {G : Set Sph} (hW : pt '' W ⊆ G)
    (ha : ∀ t ∈ Ioc s T, pt (above a t) ∈ G ∧ ‖above a t‖ < 2) :
    ∃ U : Set Sph, IsComp G U ∧ pt (above a s) ∈ closure U ∧ pt 0 ∈ closure U ∧
      (∀ t ∈ Ioc s T, pt (above a t) ∈ U) ∧
      ∃ S : Set ℂ, IsConnected S ∧ S ⊆ ball 0 2 ∧ pt '' S ⊆ U ∧
        above a '' Ioc s T ⊆ S ∧ (0 : ℂ) ∈ closure S := by
  have hca : Continuous (above a) := hc.add continuous_const
  have hT : T ∈ Ioc s T := ⟨hs, le_rfl⟩
  set V : Set ℂ := above a '' Ioc s T with hVdef
  have hTV : above a T ∈ V := mem_image_of_mem _ hT
  have hV : IsConnected V := (isConnected_Ioc hs).image _ hca.continuousOn
  have hW' : IsConnected (insert (above a T) W) :=
    hw.subset_closure (subset_insert _ _) (insert_subset ht subset_closure)
  set S : Set ℂ := insert (above a T) W ∪ V with hSdef
  have hS : IsConnected S :=
    IsConnected.union ⟨above a T, mem_insert _ _, hTV⟩ hW' hV
  have hSG : ∀ z ∈ S, pt z ∈ G ∧ z ∈ ball (0:ℂ) 2 := by
    rintro z ((rfl | hz') | ⟨t, htm, rfl⟩)
    · exact ⟨(ha T hT).1, mem_ball_zero_iff.2 (ha T hT).2⟩
    · exact ⟨hW (mem_image_of_mem pt hz'), hb hz'⟩
    · exact ⟨(ha t htm).1, mem_ball_zero_iff.2 (ha t htm).2⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hsub : pt '' S ⊆ connectedComponentIn G (pt (above a T)) := by
    refine (hS.isPreconnected.image pt hpt.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pt (Or.inr hTV)) ?_
    rintro _ ⟨z, hz', rfl⟩
    exact (hSG z hz').1
  have hm : MapsTo pt S (connectedComponentIn G (pt (above a T))) := fun z hz' =>
    hsub (mem_image_of_mem pt hz')
  have hs0 : above a s ∈ closure S := by
    refine closure_mono (subset_union_right : V ⊆ S) ?_
    refine mem_closure_of_tendsto (hca.continuousAt.continuousWithinAt (s := Ioi s)) ?_
    filter_upwards [Ioc_mem_nhdsGT hs] with t htm
    exact mem_image_of_mem _ htm
  have h0S : (0:ℂ) ∈ closure S :=
    closure_mono ((subset_insert _ _).trans subset_union_left) hz
  refine ⟨connectedComponentIn G (pt (above a T)), ⟨_, (ha T hT).1, rfl⟩,
    map_mem_closure hpt hs0 hm, map_mem_closure hpt h0S hm, fun t htm => ?_,
    S, hS, fun z hz' => (hSG z hz').2, hsub, subset_union_right, h0S⟩
  exact hm (Or.inr (mem_image_of_mem _ htm))

end IGBlueprint.Lib.N27_1
