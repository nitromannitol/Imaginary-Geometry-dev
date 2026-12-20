import IGBlueprint.Lib.N30_1BankChartExtension
import IGBlueprint.Lib.N30_1AffineDiskEmbedding

/-! The inverse old chart transports an actual further-cut physical
face to the corresponding lifted face. Interior old points also
admit local ambient extensions of the chart. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1PhysicalLiftFace

/-- Cutting by a set and its inverse image under the old chart
gives corresponding complementary components. -/
theorem exists_lifted_face {A B O K L : Set ℂ} {F : SphereMap}
    (hF : Extended F (pt '' O) (pt '' A)) (hAc : IsCompact (closure A))
    (hcut : ∀ z ∈ O, localCoord F z ∈ K ↔ z ∈ L)
    (hB : IsComp (A \ K) B) :
    ∃ g : ℂ → ℂ, ContinuousOn g A ∧ MapsTo g A O ∧
      EqOn (localCoord F ∘ g) id A ∧ EqOn (g ∘ localCoord F) id O ∧
      ∃ B' : Set ℂ, IsComp (O \ L) B' ∧ MapsTo g B B' ∧ MapsTo (localCoord F) B' B := by
  let f := localCoord F
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  let C := QuantumZipper.CA.univalentOPH hOo hfd hfb.injOn
  let g := C.symm
  have hCA : C.target = A := hfb.image_eq
  have hgc : ContinuousOn g A := hCA ▸ C.symm.continuousOn
  have hgO : MapsTo g A O := fun z hz => C.map_target (hCA.symm ▸ hz)
  have hfg : EqOn (f ∘ g) id A := fun z hz => C.right_inv (hCA.symm ▸ hz)
  have hgf : EqOn (g ∘ f) id O := fun z hz => C.left_inv hz
  have hgCut : MapsTo g (A \ K) (O \ L) := by
    intro z hz
    refine ⟨hgO hz.1,fun h => hz.2 ?_⟩
    have he : localCoord F (g z) = z := hfg hz.1
    rw [← he]
    exact (hcut (g z) (hgO hz.1)).2 h
  have hfCut : MapsTo f (O \ L) (A \ K) := fun z hz =>
    ⟨hfb.mapsTo hz.1,fun h => hz.2 ((hcut z hz.1).1 h)⟩
  obtain ⟨z,hz,rfl⟩ := hB
  let B := connectedComponentIn (A \ K) z
  let B' := connectedComponentIn (O \ L) (g z)
  have hBs : B ⊆ A \ K := connectedComponentIn_subset _ _
  have hB's : B' ⊆ O \ L := connectedComponentIn_subset _ _
  have hgB : MapsTo g B B' := by
    have hpre : IsPreconnected (g '' B) :=
      isPreconnected_connectedComponentIn.image g (hgc.mono (hBs.trans sdiff_subset))
    have hsub : g '' B ⊆ B' := hpre.subset_connectedComponentIn
      (mem_image_of_mem g (mem_connectedComponentIn hz)) (image_subset_iff.2 (hgCut.mono_left hBs))
    exact fun z hz => hsub (mem_image_of_mem g hz)
  have hfB : MapsTo f B' B := by
    have hpre : IsPreconnected (f '' B') :=
      isPreconnected_connectedComponentIn.image f (hfc.mono (hB's.trans (sdiff_subset.trans subset_closure)))
    have hz' : z ∈ f '' B' := ⟨g z,mem_connectedComponentIn (hgCut hz),hfg hz.1⟩
    have hsub : f '' B' ⊆ B := hpre.subset_connectedComponentIn hz'
      (image_subset_iff.2 (hfCut.mono_left hB's))
    exact fun z hz => hsub (mem_image_of_mem f hz)
  exact ⟨g,hgc,hgO,hfg,hgf,B',⟨g z,hgCut hz,rfl⟩,hgB,hfB⟩

/-- At an interior point the old univalent chart agrees locally with
an ambient homeomorphism by extending its embedded small closed ball. -/
theorem exists_local_extension_interior {A O : Set ℂ} {F : SphereMap}
    (hF : Extended F (pt '' O) (pt '' A)) (hAc : IsCompact (closure A)) {y : ℂ}
    (hy : y ∈ O) :
    ∃ W : ℂ ≃ₜ ℂ, ∃ r > 0, EqOn W (localCoord F) (ball y r ∩ closure O) ∧
      W y = localCoord F y := by
  have hOo := OnePoint.isOpen_image_coe.1 hF.1.1.1
  obtain ⟨-,hfc,hfb,hfd⟩ := N30_1Chart.coordinate_data hF hAc
  obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.1 hOo y hy
  let r := ρ/2
  have hr : 0 < r := div_pos hρ (by norm_num)
  have hlt : r < ρ := by dsimp [r]; linarith
  have hcl : closedBall y r ⊆ O := (closedBall_subset_ball hlt).trans hsub
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball
    (hfd.mono (ball_subset_closedBall.trans hcl)) (hfb.injOn.mono (ball_subset_closedBall.trans hcl))
  obtain ⟨W,hW⟩ := N30_1AffineDiskEmbedding.exists_homeo_extending_ball hr
    (hfc.mono (hcl.trans subset_closure)) (hfb.injOn.mono hcl) ho
  exact ⟨W,r,hr,hW.mono (inter_subset_left.trans ball_subset_closedBall),hW (mem_closedBall_self hr.le)⟩

end IGBlueprint.Lib.N30_1PhysicalLiftFace
