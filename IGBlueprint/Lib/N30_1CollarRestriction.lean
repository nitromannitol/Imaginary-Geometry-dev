import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N30_1CollarFiber

/-! A disk chart for a collar transfers its finite access fibers back to that collar. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1CollarRestriction

private theorem image_closure_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} {f : X → Y} (hk : IsCompact (closure s))
    (hf : ContinuousOn f (closure s)) : f '' closure s = closure (f '' s) :=
  (ContinuousWithinAt.image_closure fun x hx => (hf x hx).mono subset_closure).antisymm
    (closure_minimal (image_mono subset_closure) (hk.image_of_continuousOn hf).isClosed)

private theorem pt_localCoord_of_mem_image {F : SphereMap} {z : ℂ} {A : Set ℂ}
    (h : F (pt z) ∈ pt '' A) : pt (localCoord F z) = F (pt z) := by
  obtain ⟨w, -, he⟩ := h
  simp [localCoord, ← he, N30_1Approach.value_pt]

/-- Restrict the extended chart to the image of a disk in its source. The restriction
composed with the disk uniformization remains an extended chart. -/
theorem extended_comp_restriction {F G : SphereMap} {O A K : Set ℂ}
    (hF : Extended F (pt '' O) (pt '' A)) (hA : IsCompact (closure A))
    (hG : Extended G disc (pt '' K)) (hK : IsOpen K) (hKO : K ⊆ O) :
    Extended (F ∘ G) disc (F '' (pt '' K)) := by
  have hKO' : pt '' K ⊆ pt '' O := image_mono hKO
  have hFK : MapsTo F (pt '' K) (pt '' A) := hF.1.2.2.1.mapsTo.mono_left hKO'
  obtain ⟨-, -, hbij, hd⟩ := N30_1Chart.coordinate_data hF hA
  have himg : F '' (pt '' K) = pt '' (localCoord F '' K) := by
    rw [image_image, image_image]
    exact image_congr fun z hz => (pt_localCoord_of_mem_image (hFK (mem_image_of_mem pt hz))).symm
  have hOpen : IsOpen (F '' (pt '' K)) := by
    rw [himg]
    exact OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn'
      hK (hd.mono hKO) (hbij.injOn.mono hKO))
  have hGmaps : MapsTo G (closure disc) (closure (pt '' K)) :=
    hG.1.2.2.1.mapsTo.closure_of_continuousOn hG.2
  have hComp : ContinuousOn (F ∘ G) (closure disc) :=
    hF.2.comp hG.2 (hGmaps.mono_right (closure_mono hKO'))
  have hbijF : BijOn F (pt '' K) (F '' (pt '' K)) :=
    ⟨mapsTo_image _ _, hF.1.2.2.1.injOn.mono hKO', surjOn_image _ _⟩
  refine ⟨⟨hG.1.1, ⟨hOpen, hG.1.2.1.2.image _ (hF.1.2.2.2.1.mono hKO')⟩,
    hbijF.comp hG.1.2.2.1, hComp.mono subset_closure, ?_⟩, hComp⟩
  intro z hz _
  have hzD : z ∈ D := by
    obtain ⟨w, hw, he⟩ := hz
    exact OnePoint.coe_injective he ▸ hw
  have hGfin : ∀ w ∈ D, G (pt w) ∈ pt '' K := fun w hw =>
    hG.1.2.2.1.mapsTo (mem_image_of_mem pt hw)
  have hGcoord : ∀ w ∈ D, pt (localCoord G w) = G (pt w) := fun w hw =>
    pt_localCoord_of_mem_image (hGfin w hw)
  have hGzK : localCoord G z ∈ K := by
    obtain ⟨w, hw, h⟩ := hGfin z hzD
    exact OnePoint.coe_injective ((hGcoord z hzD).trans h.symm) ▸ hw
  have hGd := hG.1.2.2.2.2 z hz (by rw [← hGcoord z hzD]; exact N30_1Approach.pt_ne_pole _)
  have hFd : DifferentiableAt ℂ (localCoord F) (localCoord G z) := by
    have hp : pt (localCoord G z) ∈ pt '' O := mem_image_of_mem pt (hKO hGzK)
    obtain ⟨w, -, hw⟩ := hF.1.2.2.1.mapsTo hp
    exact hF.1.2.2.2.2 _ hp (by rw [← hw]; exact N30_1Approach.pt_ne_pole w)
  have hev : localCoord (F ∘ G) =ᶠ[𝓝 z] localCoord F ∘ localCoord G := by
    filter_upwards [isOpen_ball.mem_nhds hzD] with w hw
    change value (F (G (pt w))) = value (F (pt (localCoord G w)))
    rw [hGcoord w hw]
  exact (hev.differentiableAt_iff).mpr (hFd.comp z hGd)

/-- Boundary values of a restricted collar chart come from its own frontier. -/
theorem frontier_image_subset {F G : SphereMap} {O A K : Set ℂ}
    (hF : Extended F (pt '' O) (pt '' A)) (hA : IsCompact (closure A))
    (hG : Extended G disc (pt '' K)) (hK : IsOpen K) (hKO : K ⊆ O) :
    frontier (F '' (pt '' K)) ⊆ F '' frontier (pt '' K) := by
  have hU := (extended_comp_restriction hF hA hG hK hKO).1.2.1.1
  have hCl := image_closure_eq isClosed_closure.isCompact
    (hF.2.mono (closure_mono (image_mono hKO)))
  intro y hy
  obtain ⟨x, hx, he⟩ : y ∈ F '' closure (pt '' K) := hCl.symm ▸ frontier_subset_closure hy
  have hxo : x ∉ pt '' K := fun h => (hU.frontier_eq ▸ hy).2 ⟨x, h, he⟩
  exact ⟨x, (hG.1.2.1.1.frontier_eq).symm ▸ ⟨hx, hxo⟩, he⟩

/-- Every point of the frontier of the disk chart's image has a preimage on its circle. -/
theorem frontier_subset_image_unitCircle_sphere {G : SphereMap} {U : Region}
    (hG : Extended G disc U) : frontier U ⊆ G '' unitCircle := by
  have himg : G '' closure disc = closure U := by
    rw [image_closure_eq isClosed_closure.isCompact hG.2, hG.1.2.2.1.image_eq]
  intro p hp
  obtain ⟨q, hq, he⟩ := himg.symm ▸ frontier_subset_closure hp
  have hn : q ∉ disc := fun h =>
    hp.2 (hG.1.2.1.1.interior_eq.symm ▸ (he ▸ hG.1.2.2.1.mapsTo h))
  obtain ⟨z, hz, rfl⟩ := SphereRiemann.closure_disc_subset hq
  refine ⟨pt z, ⟨z, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩, he⟩
  have hle := mem_closedBall_zero_iff.mp hz
  have hge : 1 ≤ ‖z‖ := le_of_not_gt fun h => hn (mem_image_of_mem pt (mem_ball_zero_iff.mpr h))
  exact hle.antisymm hge

/-- The finite-plane target specialization. -/
theorem frontier_subset_image_unitCircle {G : SphereMap} {K : Set ℂ}
    (hG : Extended G disc (pt '' K)) : frontier (pt '' K) ⊆ G '' unitCircle :=
  frontier_subset_image_unitCircle_sphere hG

/-- If the cut collar has finite fibers in its disk parameter, its boundary fibers are finite
in the original chart parameter. Surjectivity onto the collar frontier suffices. -/
theorem finite_frontier_fiber {F G : SphereMap} {K : Set ℂ}
    (hG : Extended G disc (pt '' K)) (p : Sph)
    (h : (accesses (F ∘ G) p).Finite) : (frontier (pt '' K) ∩ F ⁻¹' {p}).Finite := by
  refine (h.image G).subset ?_
  rintro x ⟨hx, hp⟩
  obtain ⟨y, hy, rfl⟩ := frontier_subset_image_unitCircle hG hx
  exact ⟨y, ⟨hy, hp⟩, rfl⟩

/-- Finitely many disk collars transfer their fiber bounds to the whole original frontier. -/
theorem finite_fiber_of_collar_cover {F : SphereMap} {O : Set ℂ} {ι : Type*} [Finite ι]
    (K : ι → Set ℂ) (G : ι → SphereMap) (hG : ∀ i, Extended (G i) disc (pt '' K i))
    (hcover : frontier (pt '' O) ⊆ ⋃ i, frontier (pt '' K i)) (p : Sph)
    (h : ∀ i, (accesses (F ∘ G i) p).Finite) : (frontier (pt '' O) ∩ F ⁻¹' {p}).Finite := by
  have hf := Set.finite_iUnion fun i => finite_frontier_fiber (hG i) p (h i)
  refine hf.subset ?_
  rintro x ⟨hx, hp⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  exact mem_iUnion.mpr ⟨i, hi, hp⟩

end IGBlueprint.Lib.N30_1CollarRestriction
