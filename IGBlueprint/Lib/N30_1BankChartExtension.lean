import IGBlueprint.Lib.N30_1HalfDiskLift
import IGBlueprint.Lib.N30_1DiskEmbedding

/-! At a regular retained access, a circular chart agrees locally on
its closed domain with an ambient homeomorphism. Consequently a later
lifted bank can be transported to the original physical plane, also
at a regular tangent contact with the old frontier. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1BankChartExtension

/-- Finite frontier fibers give finite fibers throughout the compact
chart closure. An interior target value has a unique source point. -/
theorem finite_closed_fiber {A O : Set ℂ} {F : SphereMap}
    (hF : Extended F (pt '' O) (pt '' A)) (hAc : IsCompact (closure A))
    (hfin : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    {p : ℂ} (hp : p ∈ closure A) :
    (closure O ∩ (localCoord F) ⁻¹' {p}).Finite := by
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  have hAo := OnePoint.isOpen_image_coe.1 hF.1.2.1.1
  obtain ⟨-,hfc,hfb,-⟩ := N30_1Chart.coordinate_data hF hAc
  by_cases hpA : p ∈ A
  · obtain ⟨q,hq,hqp⟩ := hfb.surjOn hpA
    refine (finite_singleton q).subset ?_
    rintro z ⟨hz,hzp⟩
    have hzO : z ∈ O := by
      by_contra hn
      have hzfr : z ∈ frontier O := hOo.frontier_eq.symm ▸ ⟨hz,hn⟩
      exact (N30_1Chart.mapsTo_frontier hF hOo hAo hAc hzfr).2
        (hAo.interior_eq.symm ▸ (mem_singleton_iff.1 hzp).symm ▸ hpA)
    exact hfb.injOn hzO hq ((mem_singleton_iff.1 hzp).trans hqp.symm)
  · refine (hfin p (hAo.frontier_eq.symm ▸ ⟨hp,hpA⟩)).subset ?_
    rintro z ⟨hz,hzp⟩
    exact ⟨hOo.frontier_eq.symm ▸ ⟨hz,fun h => hpA (mem_singleton_iff.1 hzp ▸ hfb.mapsTo h)⟩,hzp⟩

/-- A retained one-sided access gives a global homeomorphism agreeing
with the old chart on a closed-domain neighborhood of that access. -/
theorem exists_local_extension_at_access {c : Curve} {A O : Set ℂ} {F : SphereMap}
    (hF : Extended F (pt '' O) (pt '' A)) (hAc : IsCompact (closure A))
    (hOc : IsCompact (closure O))
    (hfin : ∀ p ∈ frontier A, (frontier O ∩ (localCoord F) ⁻¹' {p}).Finite)
    {x : ℂ} (hx : x ∈ frontier O) (haccess : oneSidedAccess c A O (localCoord F) x) :
    ∃ W : ℂ ≃ₜ ℂ, ∃ r > 0, EqOn W (localCoord F) (ball x r ∩ closure O) ∧
      W x = localCoord F x := by
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  let f := localCoord F
  let C := QuantumZipper.CA.univalentOPH hOo hfd hfb.injOn
  let g := C.symm
  have hCA : C.target = A := hfb.image_eq
  have hgc : ContinuousOn g A := hCA ▸ C.symm.continuousOn
  have hgO : MapsTo g A O := fun z hz => C.map_target (hCA.symm ▸ hz)
  have hfg : EqOn (f ∘ g) id A := fun z hz => C.right_inv (hCA.symm ▸ hz)
  obtain ⟨E,s,t,hs,hst,ht,hc,hE0,hEbank,hEside,hEapp⟩ := haccess
  let S := H ∩ D
  have hEt (t : ℂ) (ht : t ∈ closure S) : E t ∈ closure A := by
    have he : E t ∈ E '' closure S := mem_image_of_mem E ht
    rw [E.image_closure] at he
    exact closure_mono hEside he
  obtain ⟨u,huc,hum,huEq,hui,hug⟩ := N30_1HalfDiskLift.exists_inverse_closed_halfDisk
    hOc hfc hgc hgO hfg E hEside (fun t ht => finite_closed_fiber hF hAc hfin (hEt t ht))
  have huo : IsOpen (u '' S) := by
    rw [hug.image_eq]
    change IsOpen ((fun z => g (E z)) '' S)
    rw [← image_image g E S]
    exact C.symm.isOpen_image_of_subset_source (E.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball))
      (show E '' S ⊆ C.target from hCA.symm ▸ hEside)
  obtain ⟨J,hJ⟩ := N30_1DiskEmbedding.exists_homeo_extending_halfDisk huc hui huo
  have hJg : EqOn J (g ∘ E) S := (hJ.mono subset_closure).trans hug
  have hJf : EqOn (f ∘ J) E (closure S) := fun t ht =>
    (congrArg f (hJ ht)).trans (huEq ht)
  have hnear : ∀ᶠ z in 𝓝[O] x, z ∈ J '' S := by
    filter_upwards [hEapp,self_mem_nhdsWithin] with z hz hzO
    obtain ⟨q,hq,he⟩ := hz
    refine ⟨q,hq,?_⟩
    change J q = z
    rw [hJg hq]
    change g (E q) = z
    rw [he]
    exact C.left_inv hzO
  obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hnear
  have hJloc : ball x r ∩ closure O ⊆ J '' closure S := by
    refine isOpen_ball.inter_closure.trans ?_
    rw [J.image_closure]
    exact closure_mono hsub
  let W := J.symm.trans E
  have hW : EqOn W f (ball x r ∩ closure O) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := hJloc hz
    change E (J.symm (J q)) = f (J q)
    rw [J.symm_apply_apply]
    exact (hJf hq).symm
  exact ⟨W,r,hr,hW,hW ⟨mem_ball_self hr,frontier_subset_closure hx⟩⟩

end IGBlueprint.Lib.N30_1BankChartExtension
