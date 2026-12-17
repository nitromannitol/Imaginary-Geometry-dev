import IGBlueprint.Lib.N30_1LocalCollar
import IGBlueprint.Lib.N30_1CollarRestriction

/-! The sector count applies to every boundary fiber of an extended finitely circular chart. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Bornology

namespace IGBlueprint.Lib.N30_1CircularFiber

open N30_1Chart (frontier_pt_image closure_pt_image)
open N30_1CollarRestriction (extended_comp_restriction frontier_image_subset finite_frontier_fiber)

private theorem mapsTo_frontier_sphere {F : SphereMap} {O A : Set ℂ}
    (hF : Extended F (pt '' O) (pt '' A)) (hO : IsOpen O) (hA : IsOpen A)
    (hK : IsCompact (closure A)) : MapsTo (F ∘ pt) (frontier O) (pt '' frontier A) := by
  have hFc := hF.1.2.2.1.mapsTo.closure_of_continuousOn hF.2
  rw [closure_pt_image hK] at hFc
  intro x hx
  obtain ⟨y, hy, he⟩ := hFc (image_closure_subset_closure_image OnePoint.continuous_coe
    ⟨x, frontier_subset_closure hx, rfl⟩)
  have hcoord : localCoord F x = y := congrArg value he.symm
  exact ⟨y, hcoord ▸ N30_1Chart.mapsTo_frontier hF hO hA hK hx, he⟩

private theorem finite_fiber_on_collar {F G : SphereMap} {O A K : Set ℂ} {L : Region}
    (hF : Extended F (pt '' O) (pt '' A)) (hO : IsOpen O) (hA : IsOpen A)
    (hAc : IsCompact (closure A)) (hG : Extended G disc (pt '' K))
    (hKO : K ⊆ O) (hKc : IsCompact (closure K)) (hL : IsClosed L)
    (hLfr : pt '' frontier A ⊆ L) (hLdis : Disjoint (pt '' A) L)
    {w : ℝ → ℂ} (hwfr : frontier K ⊆ frontier O ∪ w '' Icc 0 1)
    (hwb : w '' Icc 0 1 ⊆ frontier K) (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwO : MapsTo w (Ioo 0 1) O)
    {ι : Type*} [Finite ι] (p : Sph) (E : ι → Set Sph)
    (hE : ∀ i, IsPreconnected (E i)) (hcover : L \ {p} = ⋃ i, E i) :
    (frontier K ∩ (F ∘ pt) ⁻¹' {p}).Finite := by
  have hK : IsOpen K := OnePoint.isOpen_image_coe.mp hG.1.2.1.1
  let W := F ∘ pt ∘ w
  have hwcl : MapsTo (pt ∘ w) (Icc 0 1) (closure (pt '' O)) := fun t ht =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨w t, closure_mono hKO (frontier_subset_closure (hwb (mem_image_of_mem w ht))), rfl⟩
  have hWc : ContinuousOn W (Icc 0 1) := hF.2.comp
    (OnePoint.continuous_coe.comp_continuousOn hwc) hwcl
  have hWi : InjOn W (Ioo 0 1) := by
    intro t ht s hs he
    exact hwi (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
      (OnePoint.coe_injective (hF.1.2.2.1.injOn (mem_image_of_mem pt (hwO ht))
        (mem_image_of_mem pt (hwO hs)) he))
  have hfrF := mapsTo_frontier_sphere hF hO hA hAc
  let U := F '' (pt '' K)
  have hUA : U ⊆ pt '' A := fun _ ⟨x, hx, he⟩ =>
    he ▸ hF.1.2.2.1.mapsTo (image_mono hKO hx)
  have hdis : Disjoint U (L ∪ W '' Icc 0 1) := by
    rw [disjoint_left]
    rintro _ hU (hbad | ⟨t, ht, rfl⟩)
    · exact disjoint_left.mp hLdis (hUA hU) hbad
    · have hwK := hwb (mem_image_of_mem w ht)
      have hwK' : w t ∉ K := (hK.frontier_eq ▸ hwK).2
      by_cases hw : w t ∈ O
      · obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hU
        have hxw := hF.1.2.2.1.injOn (mem_image_of_mem pt (hKO hx)) (mem_image_of_mem pt hw) he
        exact hwK' (OnePoint.coe_injective hxw ▸ hx)
      · have hwfr' : w t ∈ frontier O := hO.frontier_eq.symm ▸
          ⟨closure_mono hKO (frontier_subset_closure hwK), hw⟩
        exact disjoint_left.mp hLdis (hUA hU) (hLfr (hfrF hwfr'))
  have hfr : frontier U ⊆ L ∪ W '' Icc 0 1 := by
    intro y hy
    have hin := frontier_image_subset hF hAc hG hK hKO hy
    rw [frontier_pt_image hK hKc] at hin
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hin
    rcases hwfr hz with ho | ⟨t, ht, rfl⟩
    · exact Or.inl (hLfr (hfrF ho))
    · exact Or.inr ⟨t, ht, rfl⟩
  have hExt := extended_comp_restriction hF hAc hG hK hKO
  have hfin := finite_frontier_fiber hG p
    (N30_1CollarFiber.finite_accesses_of_collar_cut hExt hL hWc hWi hdis hfr p E hE hcover)
  refine Set.Finite.of_injOn ?_ OnePoint.coe_injective.injOn hfin
  rintro x ⟨hx, hp⟩
  rw [frontier_pt_image hK hKc]
  exact ⟨mem_image_of_mem pt hx, hp⟩

/-- If the punctured target boundary is covered by finitely many preconnected sets, each
corresponding boundary fiber of a finite circular uniformization is finite. -/
theorem finite_fiber_of_circular_chart {l : ℕ} (a : Fin l → ℂ) (r : Fin l → ℝ)
    (hpos : ∀ i, 0 < r i ∧ closedBall (a i) (r i) ⊆ D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j)))
    {F : SphereMap} {A : Set ℂ} {L : Region}
    (hF : Extended F (pt '' (D \ ⋃ i, closedBall (a i) (r i))) (pt '' A))
    (hA : IsOpen A) (hAc : IsCompact (closure A)) (hL : IsClosed L)
    (hLfr : pt '' frontier A ⊆ L) (hLdis : Disjoint (pt '' A) L)
    {ι : Type*} [Finite ι] (p : Sph) (E : ι → Set Sph)
    (hE : ∀ i, IsPreconnected (E i)) (hcover : L \ {p} = ⋃ i, E i) :
    (frontier (D \ ⋃ i, closedBall (a i) (r i)) ∩ (F ∘ pt) ⁻¹' {p}).Finite := by
  classical
  let O := D \ ⋃ i, closedBall (a i) (r i)
  let S := frontier O
  let B := (F ∘ pt) ⁻¹' {p}
  have hO : IsOpen O := OnePoint.isOpen_image_coe.mp hF.1.1.1
  have hOb : IsBounded O := isBounded_ball.subset sdiff_subset
  have hSc : IsCompact S := hOb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have hloc : ∀ x : S, ∃ δ > 0, ((S ∩ ball (x : ℂ) δ) ∩ B).Finite := by
    intro x
    obtain ⟨b, R, ρ, hR, hρ, hxs, hshape⟩ := N30_1Approach.circular_local_shape a r hpos hdisj x.2
    obtain ⟨K, G, w, δ, hKO, hG, hδ, hnear, hfr, hwb, hwc, hwi, hwO⟩ :=
      N30_1LocalCollar.exists_collar_of_local_shape hO hR hρ hxs hshape
    have hKc := (hOb.subset hKO).isCompact_closure
    refine ⟨δ, hδ, (finite_fiber_on_collar hF hO hA hAc hG hKO hKc hL hLfr hLdis
      hfr hwb hwc hwi hwO p E hE hcover).subset ?_⟩
    exact inter_subset_inter_left _ hnear
  choose δ hδ hf using hloc
  have hsub : S ⊆ ⋃ x : S, ball (x : ℂ) (δ x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hSc.elim_finite_subcover (fun x : S => ball (x : ℂ) (δ x))
    (fun _ => isOpen_ball) hsub
  refine (s.finite_toSet.biUnion fun x _ => hf x).subset ?_
  rintro x ⟨hx, hxB⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion₂.mpr ⟨i, hi, ⟨hx, hxi⟩, hxB⟩

end IGBlueprint.Lib.N30_1CircularFiber
