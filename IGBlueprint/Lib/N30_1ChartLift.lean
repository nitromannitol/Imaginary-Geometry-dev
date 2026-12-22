import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_1Lift
import IGBlueprint.Lib.N30_1Chart

/-! A new circular-chart approach inside an old face has a unique old
prime-end lift when the limiting old fiber is finite. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1ChartLift

/-- The chart approach itself has a basis of preconnected images. -/
theorem tendsto_lift_of_circular_approach {O K : Set ℂ} {x p : ℂ}
    {f g : ℂ → ℂ} (hO : circularDomain O) (hx : x ∈ frontier O)
    (hK : IsCompact K) (hfK : MapsTo f O K) (hf : ContinuousOn f O)
    (hg : ContinuousOn g K) (hlim : Tendsto (g ∘ f) (𝓝[O] x) (𝓝 p))
    (hfinite : (K ∩ g ⁻¹' {p}).Finite) :
    ∃ y ∈ K, g y = p ∧ Tendsto f (𝓝[O] x) (𝓝 y) := by
  have : NeBot (𝓝[O] x) := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hx)
  refine N30_1Lift.tendsto_lift_of_connected_basis hK
    (mem_of_superset self_mem_nhdsWithin hfK) hg hlim hfinite ?_
  intro U hU
  obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hU
  obtain ⟨l,a,R,hpos,hdis,hEq⟩ := hO
  rw [hEq] at hx
  obtain ⟨δ,hδ,hδr,hpre⟩ := N30_1Approach.circular_loc a R hpos hdis hx r hr
  rw [← hEq] at hpre
  refine ⟨ball x δ ∩ O,Metric.nhdsWithin_basis_ball.mem_iff.2 ⟨δ,hδ,subset_rfl⟩,?_ ,?_⟩
  · exact (inter_subset_inter_left _ (ball_subset_ball hδr)).trans hsub
  · rw [inter_comm]
    exact hpre.image f (hf.mono inter_subset_left)

/-- Composing a new chart with the inverse of the old chart at interior
points gives a unique old boundary lift. This requires only the
finite fiber above the physical value of the new prime end. -/
theorem exists_old_boundary_lift {A B O P : Set ℂ} {F G : SphereMap}
    (hO : circularDomain O) (hP : circularDomain P)
    (hF : Extended F (pt '' O) (pt '' A)) (hG : Extended G (pt '' P) (pt '' B))
    (hAc : IsCompact (closure A)) (hBc : IsCompact (closure B)) (hBA : B ⊆ A)
    {x : ℂ} (hx : x ∈ frontier P) (hp : localCoord G x ∈ frontier A)
    (hfinite : (frontier O ∩ (localCoord F) ⁻¹' {localCoord G x}).Finite) :
    ∃ g : ℂ → ℂ, ContinuousOn g P ∧ MapsTo g P O ∧
      EqOn ((localCoord F) ∘ g) (localCoord G) P ∧
      ∃ y ∈ frontier O, localCoord F y = localCoord G x ∧ Tendsto g (𝓝[P] x) (𝓝 y) := by
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  obtain ⟨-,hgc,hgb,-⟩ := N30_1Chart.coordinate_data hG hBc
  let C := QuantumZipper.CA.univalentOPH hOo hfd hfb.injOn
  let g := C.symm ∘ localCoord G
  have hCA : C.target = A := hfb.image_eq
  have hsource : C.source = O := rfl
  have hmap : MapsTo (localCoord G) P C.target := fun z hz => hCA.symm ▸ hBA (hgb.mapsTo hz)
  have hgc' : ContinuousOn g P := C.symm.continuousOn.comp (hgc.mono subset_closure) hmap
  have hgm : MapsTo g P O := fun z hz => C.map_target (hmap hz)
  have hEq : EqOn ((localCoord F) ∘ g) (localCoord G) P := fun z hz => C.right_inv (hmap hz)
  have hOc : IsCompact (closure O) := by
    obtain ⟨l,a,R,hpos,hdis,hEqO⟩ := hO
    rw [hEqO]
    exact (isBounded_ball.subset sdiff_subset).isCompact_closure
  have hlim : Tendsto ((localCoord F) ∘ g) (𝓝[P] x) (𝓝 (localCoord G x)) := by
    apply ((hgc x (frontier_subset_closure hx)).mono subset_closure).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hEq hz).symm
  have hf' : (closure O ∩ (localCoord F) ⁻¹' {localCoord G x}) ⊆
      (frontier O ∩ (localCoord F) ⁻¹' {localCoord G x}) := by
    intro z hz
    refine ⟨hOo.frontier_eq.symm ▸ ⟨hz.1,?_⟩,hz.2⟩
    intro hzO
    exact hp.2 (hAo.interior_eq.symm ▸ (mem_singleton_iff.1 hz.2 ▸ hfb.mapsTo hzO))
  obtain ⟨y,hy,he,ht⟩ := tendsto_lift_of_circular_approach hP hx hOc
    (hgm.mono_right subset_closure) hgc' hfc hlim (hfinite.subset hf')
  exact ⟨g,hgc',hgm,hEq,y,(hf' ⟨hy,he⟩).1,he,ht⟩

end IGBlueprint.Lib.N30_1ChartLift
