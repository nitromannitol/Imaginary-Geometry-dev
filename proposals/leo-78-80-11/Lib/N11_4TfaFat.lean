import IGBlueprint.Lib.N11_4TfaStr
import IGBlueprint.Lib.HydroTrack

/-! # Node 11.4, the third gate: a small closed neighbourhood in the closed half plane

`exists_fat`: a closed connected set of the closed half plane has, inside each open set round it, a closed connected and locally connected neighbourhood:
a finite union of small half discs. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

theorem loc_convex {S : Set ℂ} (hS : Convex ℝ S) : SphereRiemann.LocConn S := by
  intro x hx O hO
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hO
  exact ⟨S ∩ Metric.ball x r, inter_subset_inter_right _ h, (hS.inter (convex_ball x r)).isPreconnected,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr)⟩

/-- A small closed cell round a point of the closed half plane. -/
structure Cell (U : Set Sph) (p : Sph) (C O : Set Sph) : Prop where
  closed : IsClosed C
  conn : IsPreconnected C
  loc : SphereRiemann.LocConn C
  sub : C ⊆ closure half
  small : C ⊆ U
  op : IsOpen O
  mem : p ∈ O
  nhd : O ∩ closure half ⊆ C

theorem cell_pt {U : Set Sph} {z : ℂ} (hU : U ∈ 𝓝 (pt z)) : ∃ C O, Cell U (pt z) C O := by
  have h1 : pt ⁻¹' U ∈ 𝓝 z := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have hc : Convex ℝ (Metric.closedBall z r ∩ {w : ℂ | 0 ≤ w.im}) := (convex_closedBall z r).inter (convex_halfSpace_im_ge 0)
  have hk : IsCompact (Metric.closedBall z r ∩ {w : ℂ | 0 ≤ w.im}) :=
    (isCompact_closedBall z r).inter_right (isClosed_le continuous_const Complex.continuous_im)
  refine ⟨pt '' (Metric.closedBall z r ∩ {w : ℂ | 0 ≤ w.im}), pt '' Metric.ball z r, (hk.image OnePoint.continuous_coe).isClosed,
    hc.isPreconnected.image _ OnePoint.continuous_coe.continuousOn, HydroTrack.locConn_pt_image (loc_convex hc), ?_, ?_,
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball, ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact N6_1.pt_mem_closure_half' hw.2
  · rintro _ ⟨w, hw, rfl⟩; exact h hw.1
  · rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
    exact ⟨w, ⟨Metric.ball_subset_closedBall hw, N11_4.im_nonneg_of_mem_closure_half hw'⟩, rfl⟩

/-- The exchange as a homeomorphism. -/
def exH : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := N3_2.exchange_exchange
  right_inv := N3_2.exchange_exchange
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

theorem cell_all {U : Set Sph} {p : Sph} (hU : U ∈ 𝓝 p) : ∃ C O, Cell U p C O := by
  induction p using OnePoint.rec with
  | coe z => exact cell_pt hU
  | infty =>
    have h0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have h1 : exchange ⁻¹' U ∈ 𝓝 (pt 0) := N17_2Rev.continuous_exchange.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU)
    obtain ⟨C, O, h⟩ := cell_pt h1
    refine ⟨exH '' C, exH '' O, exH.isClosedMap _ h.closed, h.conn.image _ exH.continuous.continuousOn, h.loc.image_homeomorph exH, ?_, ?_,
      exH.isOpenMap _ h.op, ⟨pt 0, h.mem, h0⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; exact N3_2.mapsTo_exchange (h.sub hw)
    · rintro _ ⟨w, hw, rfl⟩; exact h.small hw
    · rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
      refine ⟨w, h.nhd ⟨hw, ?_⟩, rfl⟩
      have : exchange (exchange w) ∈ closure half := N3_2.mapsTo_exchange hw'
      rwa [N3_2.exchange_exchange] at this

/-- **A small closed neighbourhood.** -/
theorem exists_fat {H U : Set Sph} (hc : IsClosed H) (hs : H ⊆ closure half) (hp : IsPreconnected H) (hn : H.Nonempty) (hU : IsOpen U) (hHU : H ⊆ U) :
    ∃ N O : Set Sph, IsClosed N ∧ IsPreconnected N ∧ SphereRiemann.LocConn N ∧ N ⊆ closure half ∧ N ⊆ U ∧ H ⊆ N ∧ IsOpen O ∧ H ⊆ O ∧
      O ∩ closure half ⊆ N := by
  classical
  choose C O h using fun p : H => cell_all (hU.mem_nhds (hHU p.2))
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover O (fun p => (h p).op) fun p hp' => mem_iUnion.2 ⟨⟨p, hp'⟩, (h ⟨p, hp'⟩).mem⟩
  have hO : (⋃ i ∈ t, O i) ∩ closure half ⊆ ⋃ i ∈ t, C i := by
    rintro q ⟨hq, hq'⟩
    obtain ⟨i, hi, hq⟩ := mem_iUnion₂.1 hq
    exact mem_biUnion hi ((h i).nhd ⟨hq, hq'⟩)
  have hHN : H ⊆ ⋃ i ∈ t, C i := fun p hp' => hO ⟨ht hp', hs hp'⟩
  refine ⟨⋃ i ∈ t, C i, ⋃ i ∈ t, O i, t.finite_toSet.isClosed_biUnion fun i _ => (h i).closed, ?_, ?_, iUnion₂_subset fun i _ => (h i).sub,
    iUnion₂_subset fun i _ => (h i).small, hHN, isOpen_biUnion fun i _ => (h i).op, ht, hO⟩
  · obtain ⟨b, hb⟩ := hn
    have e : ⋃ i ∈ t, C i = ⋃ i : {i // i ∈ t}, (H ∪ C i.1) := by
      refine Subset.antisymm (iUnion₂_subset fun i hi => subset_union_right.trans (subset_iUnion (fun i : {i // i ∈ t} => H ∪ C i.1) ⟨i, hi⟩))
        (iUnion_subset fun i => union_subset hHN (subset_biUnion_of_mem (u := C) i.2))
    rw [e]
    refine isPreconnected_iUnion ⟨b, mem_iInter.2 fun i => Or.inl hb⟩ fun i => ?_
    have hi : (i.1 : Sph) ∈ C i.1 := (h i.1).nhd ⟨(h i.1).mem, hs i.1.2⟩
    exact hp.union _ i.1.2 hi (h i.1).conn
  · clear hHN hO ht
    induction t using Finset.induction_on with
    | empty => intro x hx; simp at hx
    | insert a t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact HydroTrack.locConn_union (h a).closed (t.finite_toSet.isClosed_biUnion fun i _ => (h i).closed) (h a).loc ih

end IGBlueprint.Lib.N11_4Tfa
