import IGBlueprint.Lib.N30_1AttachedChart
import IGBlueprint.Lib.N30_1ArcFrontier
import IGBlueprint.Lib.N30_1SphereCrosscut
import IGBlueprint.Lib.N30_1Straighten

/-! A simple planar arc admits a Jordan completion by an auxiliary
return arc avoiding infinity. This supplies a global topological
straightening at every proper interior point of the original arc. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1ArcSphereChart

/-- The spherical complement of a compact simple planar arc is connected.
This uses the planar arc nonseparation theorem and closure at infinity. -/
theorem isConnected_sphere_compl_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) : IsConnected (pt '' arc w)ᶜ := by
  let A := arc w
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hwc
  have hconn : IsConnected Aᶜ := InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc zero_lt_one hwc hwi
  have he : (pt '' A)ᶜ = insert pole (pt '' Aᶜ) := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      constructor
      · intro _; exact Or.inl rfl
      · rintro - ⟨z,hz,he⟩
        exact OnePoint.coe_ne_infty z he
    | coe z =>
      constructor
      · intro h
        exact Or.inr ⟨z,fun hz => h ⟨z,hz,rfl⟩,rfl⟩
      · rintro (h | ⟨u,hu,he⟩) ⟨v,hv,hve⟩
        · exact OnePoint.coe_ne_infty z h
        · exact hu (OnePoint.coe_injective (hve.trans he.symm) ▸ hv)
  have hpole : pole ∈ closure (pt '' Aᶜ) := by
    have ht := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [Filter.coclosedCompact_eq_cocompact] at ht
    exact mem_closure_of_tendsto ht ((show ∀ᶠ z in cocompact ℂ, z ∈ Aᶜ from hAc.compl_mem_cocompact).mono fun z hz => mem_image_of_mem pt hz)
  rw [he]
  exact ⟨⟨pole,mem_insert _ _⟩,(hconn.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_closure
    (subset_insert _ _) (insert_subset hpole subset_closure)⟩

/-- The spherical complement is a Carathéodory disk chart. -/
theorem exists_sphere_arc_chart {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) :
    ∃ F : SphereMap, Extended F disc (pt '' arc w)ᶜ := by
  let K := pt '' arc w
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hwc).image OnePoint.continuous_coe
  have hKc : IsConnected K := ((isConnected_Icc zero_le_one).image w hwc).image pt OnePoint.continuous_coe.continuousOn
  have hKn : K.Nontrivial := by
    refine ⟨pt (w 0),⟨w 0,⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,rfl⟩,
      pt (w 1),⟨w 1,⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩,rfl⟩,?_⟩
    intro h
    exact zero_ne_one (hwi ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ (OnePoint.coe_injective h))
  have hKL := HydroTrack.locConn_pt_image (N30_1AttachedChart.locConn_arc hwc hwi)
  have hU : IsComp Kᶜ Kᶜ := by
    obtain ⟨p,hp⟩ := (isConnected_sphere_compl_arc hwc hwi).nonempty
    refine ⟨p,hp,?_⟩
    exact (connectedComponentIn_subset _ _).antisymm' ((isConnected_sphere_compl_arc hwc hwi).isPreconnected.subset_connectedComponentIn hp subset_rfl)
  exact SphereRiemann.exists_extended hK hKc hKn (SphereRiemann.locallyConnectedSpace_of_locConn hKL) hU

/-- Every finite point of the original arc is on the spherical frontier
of its complement. -/
theorem arc_subset_sphere_frontier {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) : pt '' arc w ⊆ frontier (pt '' arc w)ᶜ := by
  let K := pt '' arc w
  have hK : IsClosed K := ((isCompact_Icc.image_of_continuousOn hwc).image OnePoint.continuous_coe).isClosed
  rintro _ ⟨z,hz,rfl⟩
  have hz' : pt z ∉ interior K := by
    intro h
    have hpre : IsOpen (pt ⁻¹' interior K) := isOpen_interior.preimage OnePoint.continuous_coe
    have hsub : pt ⁻¹' interior K ⊆ arc w := by
      intro y hy
      obtain ⟨x,hx,he⟩ := interior_subset hy
      exact OnePoint.coe_injective he ▸ hx
    have hzi : z ∈ interior (arc w) := mem_interior_iff_mem_nhds.2
      (mem_of_superset (hpre.mem_nhds h) hsub)
    rw [N30_1ArcFrontier.interior_arc_eq_empty hwc hwi] at hzi
    exact hzi
  rw [hK.isOpen_compl.frontier_eq,closure_compl]
  exact ⟨hz',fun hn => hn (mem_image_of_mem pt hz)⟩

/-- A planar Jordan completion of any simple arc, using the extended
spherical disk chart to draw the other arc away from infinity. -/
theorem exists_jordan_completion {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) :
    ∃ v : ℝ → ℂ, IsArcFrom v (w 0) (w 1) ∧ arc w ∩ arc v ⊆ {w 0,w 1} := by
  obtain ⟨F,hF⟩ := exists_sphere_arc_chart hwc hwi
  have hfr := arc_subset_sphere_frontier hwc hwi
  have hne : w 0 ≠ w 1 := fun he => zero_ne_one (hwi ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ he)
  have hw0 : w 0 ∈ arc w := ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
  have hw1 : w 1 ∈ arc w := ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
  obtain ⟨v,hv,hvOff⟩ := N30_1SphereCrosscut.exists_planar_crosscut hF
    (hfr (mem_image_of_mem pt hw0)) (hfr (mem_image_of_mem pt hw1)) hne
  refine ⟨v,hv,?_⟩
  rintro z ⟨hz,hzv⟩
  rcases hv.mem_arc hzv with h | rfl | rfl
  · exact (hvOff h (mem_image_of_mem pt hz)).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every open point of a simple planar arc has an ambient straightening.
The full open arc is the image of the flat diameter. -/
theorem exists_straighten_simple_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {p : ℂ} (hp : p ∈ arcInt w) :
    ∃ F : ℂ ≃ₜ ℂ, F 0 = p ∧ F '' (Complex.ofReal '' Ioo (-1) 1) = arcInt w := by
  obtain ⟨v,hv,hmeet⟩ := exists_jordan_completion hwc hwi
  obtain ⟨F,hF0,hFarc,-⟩ := N30_1Straighten.exists_straighten_at ⟨hwc,hwi,rfl,rfl⟩ hv hmeet hp
  exact ⟨F,hF0,hFarc⟩

end IGBlueprint.Lib.N30_1ArcSphereChart
