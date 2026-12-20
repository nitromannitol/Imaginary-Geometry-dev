import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.N30_1Disk

/-! A disk arc attached to the original circle has extended disk charts for all its
complementary faces, including the case of a single attachment. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1AttachedChart

open SphereRiemann (LocConn locallyConnectedSpace_of_locConn locConn_of_locallyConnectedSpace)
open SphereTopology (invertHomeo invert_pt_zero invert_pt_of_ne)

private theorem locConn_convex {S : Set ℂ} (hS : Convex ℝ S) : LocConn S := by
  intro x hx U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨S ∩ ball x r, inter_subset_inter_right _ hsub,
    (hS.inter (convex_ball _ _)).isPreconnected,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr))⟩

theorem locConn_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) : LocConn (arc w) := by
  let S := Icc (0 : ℝ) 1
  have hloc : LocConn S := by
    intro x hx U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨S ∩ ball x r, inter_subset_inter_right _ hsub,
      ((convex_Icc _ _).inter (convex_ball _ _)).isPreconnected,
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr))⟩
  let : LocallyConnectedSpace S := locallyConnectedSpace_of_locConn hloc
  let : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : S → arc w := fun t => ⟨w t, mem_image_of_mem w t.2⟩
  have hf : Continuous f := hwc.domRestrict.subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hwi x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨z, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  let e := (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hf.isClosedMap
  let : LocallyConnectedSpace (arc w) := e.isQuotientMap.isCoinducing.locallyConnectedSpace
  exact locConn_of_locallyConnectedSpace _

/-- Inversion identifies the exterior closed spherical disk with the finite closed disk. -/
private theorem image_invert_closed_disk : invertHomeo '' (pt '' closedBall (0 : ℂ) 1) = discᶜ := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change invert (pt z) ∉ disc
    by_cases hn : z = 0
    · rw [hn, invert_pt_zero]
      exact fun ⟨w, _, he⟩ => OnePoint.coe_ne_infty w he
    · rw [invert_pt_of_ne hn]
      rintro ⟨w, hw, he⟩
      have h1 := mem_ball_zero_iff.mp hw
      rw [OnePoint.coe_injective he, norm_inv] at h1
      exact h1.not_ge ((one_le_inv₀ (norm_pos_iff.mpr hn)).mpr (mem_closedBall_zero_iff.mp hz))
  · intro hx
    induction x using OnePoint.rec with
    | infty =>
      exact ⟨pt 0, mem_image_of_mem pt (mem_closedBall_self zero_le_one), invert_pt_zero⟩
    | coe z =>
      have hz : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hx
        (mem_image_of_mem pt (mem_ball_zero_iff.mpr h)))
      have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
      refine ⟨pt z⁻¹, mem_image_of_mem pt ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_inv]
        exact (inv_le_one₀ (norm_pos_iff.mpr hz0)).mpr hz
      · change invert (pt z⁻¹) = pt z
        rw [invert_pt_of_ne (inv_ne_zero hz0), inv_inv]

/-- A finite union of closed locally connected sets is locally connected. -/
private theorem locConn_finset_iUnion {ι : Type*} (I : Finset ι) (K : ι → Region)
    (hKc : ∀ i, IsClosed (K i)) (hKL : ∀ i, LocConn (K i)) :
    LocConn (⋃ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro x hx
    simp at hx
  | insert i I hi hind =>
    rw [Finset.set_biUnion_insert]
    exact HydroTrack.locConn_union (hKc i)
      (I.finite_toSet.isClosed_biUnion fun j _ => hKc j) (hKL i) hind

/-- If the recorded finite arc network together with the disk exterior is
connected, every complementary face has a genuine extended disk chart.
This gives the simply connected part of the finite-domain uniformization
required by 30.1. -/
theorem exists_extended_of_connected_arc_union {n : ℕ} (w : Fin n → ℝ → ℂ)
    (hwc : ∀ i, ContinuousOn (w i) (Icc 0 1)) (hwi : ∀ i, InjOn (w i) (Icc 0 1))
    (hconn : IsConnected (discᶜ ∪ pt '' (⋃ i, arc (w i)))) {A : Set ℂ}
    (hA : IsComp (D \ ⋃ i, arc (w i)) A) :
    ∃ G, Extended G disc (pt '' A) := by
  let K : Region := discᶜ ∪ pt '' (⋃ i, arc (w i))
  let W (i : Fin n) := pt '' arc (w i)
  have hWc : ∀ i, IsCompact (W i) := fun i =>
    (isCompact_Icc.image_of_continuousOn (hwc i)).image OnePoint.continuous_coe
  have hDc : IsCompact discᶜ := image_invert_closed_disk ▸
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).image invertHomeo.continuous
  have hDL : LocConn discᶜ := image_invert_closed_disk ▸
    (HydroTrack.locConn_pt_image (locConn_convex (convex_closedBall 0 1))).image_homeomorph invertHomeo
  have hW_eq : pt '' (⋃ i, arc (w i)) = ⋃ i, W i := image_iUnion
  have hWlc : LocConn (⋃ i, W i) := by
    have h := locConn_finset_iUnion Finset.univ W (fun i => (hWc i).isClosed)
      (fun i => HydroTrack.locConn_pt_image (locConn_arc (hwc i) (hwi i)))
    simpa using h
  have hWcompact : IsCompact (⋃ i, W i) := isCompact_iUnion hWc
  have hKc : IsCompact K := by unfold K; rw [hW_eq]; exact hDc.union hWcompact
  have hKL : LocConn K := by
    unfold K
    rw [hW_eq]
    exact HydroTrack.locConn_union hDc.isClosed hWcompact.isClosed hDL hWlc
  have hpole : pole ∈ discᶜ := fun ⟨z,_,he⟩ => OnePoint.coe_ne_infty z he
  have hp : pt (1 : ℂ) ∈ discᶜ := by
    rintro ⟨z,hz,he⟩
    have hh := mem_ball_zero_iff.1 hz
    rw [OnePoint.coe_injective he,norm_one] at hh
    exact lt_irrefl _ hh
  have hKn : K.Nontrivial := ⟨pole,Or.inl hpole,pt 1,Or.inl hp,(OnePoint.coe_ne_infty (1 : ℂ)).symm⟩
  have hEq : Kᶜ = pt '' (D \ ⋃ i, arc (w i)) := by
    change (discᶜ ∪ pt '' (⋃ i, arc (w i)))ᶜ = _
    rw [compl_union,compl_compl]
    exact (Set.image_sdiff (f := pt) OnePoint.coe_injective D _).symm
  have hAK : IsComp Kᶜ (pt '' A) := by
    obtain ⟨x,hx,rfl⟩ := hA
    rw [hEq,HydroTrack.pt_image_connectedComponentIn]
    exact ⟨pt x,mem_image_of_mem pt hx,rfl⟩
  exact SphereRiemann.exists_extended hKc hconn hKn (locallyConnectedSpace_of_locConn hKL) hAK

/-- Every disk face cut off by a continuous simple arc attached to the circle has a
Carathéodory extension of its disk uniformization. -/
theorem exists_extended_of_attached_arc {w : ℝ → ℂ} {A : Set ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hatt : (sphere (0 : ℂ) 1 ∩ arc w).Nonempty) (hA : IsComp (D \ arc w) A) :
    ∃ G, Extended G disc (pt '' A) := by
  let K : Region := discᶜ ∪ pt '' arc w
  have hDc : IsCompact discᶜ := image_invert_closed_disk ▸
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).image invertHomeo.continuous
  have hWc : IsCompact (pt '' arc w) := (isCompact_Icc.image_of_continuousOn hwc).image
    OnePoint.continuous_coe
  have hKc : IsCompact K := hDc.union hWc
  have hDL : LocConn discᶜ := image_invert_closed_disk ▸
    (HydroTrack.locConn_pt_image (locConn_convex (convex_closedBall 0 1))).image_homeomorph invertHomeo
  have hKL := HydroTrack.locConn_union hDc.isClosed hWc.isClosed hDL
    (HydroTrack.locConn_pt_image (locConn_arc hwc hwi))
  have hDb : IsConnected (closedBall (0 : ℂ) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall _ _).isPreconnected⟩
  have hDconn : IsConnected discᶜ := image_invert_closed_disk ▸
    (hDb.image pt OnePoint.continuous_coe.continuousOn).image invertHomeo invertHomeo.continuous.continuousOn
  have hWb : IsConnected (arc w) := (isConnected_Icc zero_le_one).image w hwc
  obtain ⟨p, hpS, hpW⟩ := hatt
  have hpD : pt p ∈ discᶜ := by
    rintro ⟨z, hz, he⟩
    have h := mem_ball_zero_iff.mp hz
    rw [OnePoint.coe_injective he, mem_sphere_zero_iff_norm.mp hpS] at h
    exact lt_irrefl _ h
  have hKconn : IsConnected K := IsConnected.union
    ⟨pt p, hpD, mem_image_of_mem pt hpW⟩ hDconn (hWb.image pt OnePoint.continuous_coe.continuousOn)
  have hpole : pole ∈ discᶜ := fun ⟨z, _, he⟩ => OnePoint.coe_ne_infty z he
  have hKn : K.Nontrivial := ⟨pole, Or.inl hpole, pt p, Or.inl hpD,
    (OnePoint.coe_ne_infty p).symm⟩
  have hEq : Kᶜ = pt '' (D \ arc w) := by
    change (discᶜ ∪ pt '' arc w)ᶜ = _
    rw [compl_union, compl_compl]
    exact (Set.image_sdiff (f := pt) OnePoint.coe_injective D (arc w)).symm
  have hAK : IsComp Kᶜ (pt '' A) := by
    obtain ⟨x, hx, rfl⟩ := hA
    rw [hEq, HydroTrack.pt_image_connectedComponentIn]
    exact ⟨pt x, mem_image_of_mem pt hx, rfl⟩
  exact SphereRiemann.exists_extended hKc hKconn hKn (locallyConnectedSpace_of_locConn hKL) hAK

end IGBlueprint.Lib.N30_1AttachedChart
