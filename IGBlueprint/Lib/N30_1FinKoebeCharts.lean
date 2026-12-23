import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.N30_1WindowConnectivity
import IGBlueprint.Lib.HydroTrack

/-! # Node 30.1: charts of the filled faces (`GoalCharts`)

A complementary component `C` of a bounded face contains every boundary curve and every arc which it
meets, and these finitely many pieces cover its frontier. So `C` itself is a locally connected
continuum (`locConn_of_frontier`), and `SphereRiemann.exists_extended` applies to `F = C`, `U = Cᶜ`.
Compared with the docstring of `GoalCharts` this needs neither the connectedness of the frontier of `C`
nor the components of the union of the curves. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint
open SphereRiemann (LocConn locallyConnectedSpace_of_locConn locConn_of_locallyConnectedSpace)

section General

variable {X : Type} [TopologicalSpace X]

/-- A set in a locally connected space is locally connected if a closed locally connected part of it
contains its frontier. -/
theorem locConn_of_frontier [LocallyConnectedSpace X] {C Q : Set X} (hQ : IsClosed Q)
    (hQL : LocConn Q) (hQC : Q ⊆ C) (hfr : frontier C ⊆ Q) : LocConn C := by
  intro x hx O hO
  have hxO : x ∈ interior O := mem_interior_iff_mem_nhds.mpr hO
  by_cases hxQ : x ∈ Q
  · obtain ⟨V, hVs, hVc, hVn⟩ := hQL x hxQ O hO
    obtain ⟨u, huo, hxu, huV⟩ := mem_nhdsWithin.mp hVn
    have hxV : x ∈ V := huV ⟨hxu, hxQ⟩
    let B := connectedComponentIn (interior O ∩ u) x
    have hBo : IsOpen B := (isOpen_interior.inter huo).connectedComponentIn
    have hxB : x ∈ B := mem_connectedComponentIn ⟨hxO, hxu⟩
    have hBc : IsPreconnected B := isPreconnected_connectedComponentIn
    have hBs : B ⊆ interior O ∩ u := connectedComponentIn_subset _ _
    refine ⟨V ∪ B ∩ C, ?_, ?_, ?_⟩
    · rintro y (hy | hy)
      · exact ⟨hQC (hVs hy).1, (hVs hy).2⟩
      · exact ⟨hy.2, interior_subset (hBs hy.1).1⟩
    · refine isPreconnected_of_forall x fun y hy => ?_
      by_cases hyV : y ∈ V
      · exact ⟨V, subset_union_left, hxV, hyV, hVc⟩
      have hyB : y ∈ B ∩ C := hy.resolve_left hyV
      have hyQ : y ∉ Q := fun h => hyV (huV ⟨(hBs hyB.1).2, h⟩)
      let W := connectedComponentIn (B \ Q) y
      have hWo : IsOpen W := (hBo.sdiff hQ).connectedComponentIn
      have hWs : W ⊆ B \ Q := connectedComponentIn_subset _ _
      have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
      have hyW : y ∈ W := mem_connectedComponentIn ⟨hyB.1, hyQ⟩
      have hWC : W ⊆ C := by
        intro v hv
        by_contra hvC
        have hcov : W ⊆ interior C ∪ (closure C)ᶜ := by
          intro p hp
          by_contra hn
          rw [mem_union, not_or, notMem_compl_iff] at hn
          exact (hWs hp).2 (hfr ⟨hn.2, hn.1⟩)
        have h1 : (W ∩ interior C).Nonempty :=
          ⟨y, hyW, (hcov hyW).resolve_right fun h => h (subset_closure hyB.2)⟩
        have h2 : (W ∩ (closure C)ᶜ).Nonempty :=
          ⟨v, hv, (hcov hv).resolve_left fun h => hvC (interior_subset h)⟩
        obtain ⟨p, _, hp1, hp2⟩ :=
          hWc _ _ isOpen_interior isClosed_closure.isOpen_compl hcov h1 h2
        exact hp2 (subset_closure (interior_subset hp1))
      obtain ⟨z, hzW, hzB, hzQ⟩ : ∃ z ∈ closure W, z ∈ B ∧ z ∈ Q := by
        by_contra! hne
        have hsub : closure W ∩ B ⊆ W :=
          (hWc.subset_closure (subset_inter subset_closure fun p hp => (hWs hp).1)
            inter_subset_left).subset_connectedComponentIn ⟨subset_closure hyW, hyB.1⟩
            fun p hp => ⟨hp.2, hne p hp.1 hp.2⟩
        have hcov : B ⊆ W ∪ (closure W)ᶜ := fun p hp => by
          by_cases h : p ∈ closure W
          · exact Or.inl (hsub ⟨h, hp⟩)
          · exact Or.inr h
        obtain ⟨p, _, hp1, hp2⟩ := hBc _ _ hWo isClosed_closure.isOpen_compl hcov
          ⟨y, hyB.1, hyW⟩ ⟨x, hxB, (hcov hxB).resolve_left fun h => (hWs h).2 hxQ⟩
        exact hp2 (subset_closure hp1)
      have hzV : z ∈ V := huV ⟨(hBs hzB).2, hzQ⟩
      refine ⟨V ∪ insert z W, ?_, Or.inl hxV, Or.inr (mem_insert_of_mem _ hyW), ?_⟩
      · exact union_subset subset_union_left (insert_subset (Or.inl hzV)
          fun p hp => Or.inr ⟨(hWs hp).1, hWC hp⟩)
      · exact hVc.union z hzV (mem_insert _ _)
          (hWc.subset_closure (subset_insert _ _) (insert_subset hzW subset_closure))
    · exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (hBo.mem_nhds hxB))
        self_mem_nhdsWithin) subset_union_right
  · have hxi : x ∈ interior C := by
      by_contra h
      exact hxQ (hfr ⟨subset_closure hx, h⟩)
    have hs := connectedComponentIn_subset (interior O ∩ interior C) x
    exact ⟨connectedComponentIn (interior O ∩ interior C) x,
      fun p hp => ⟨interior_subset (hs hp).2, interior_subset (hs hp).1⟩,
      isPreconnected_connectedComponentIn,
      mem_nhdsWithin_of_mem_nhds ((isOpen_interior.inter isOpen_interior).connectedComponentIn.mem_nhds
        (mem_connectedComponentIn ⟨hxO, hxi⟩))⟩

/-- The complement of a component of the complement of a region is connected. -/
theorem isConnected_compl_of_isComp_compl [LocallyConnectedSpace X] [ConnectedSpace X] {S C : Set X}
    (hS : IsRegion S) (hC : IsComp Sᶜ C) : IsConnected Cᶜ := by
  obtain ⟨s, hs⟩ := hS.2.nonempty
  have hSC : S ⊆ Cᶜ := fun x hx hxC => SphereTopology.isComp_subset hC hxC hx
  refine ⟨⟨s, hSC hs⟩, isPreconnected_of_forall s fun y hy => ?_⟩
  by_cases hyS : y ∈ S
  · exact ⟨S, hSC, hs, hyS, hS.2.isPreconnected⟩
  let E := connectedComponentIn Sᶜ y
  have hyE : y ∈ E := mem_connectedComponentIn hyS
  have hEC : E ⊆ Cᶜ := by
    intro x hxE hxC
    rw [SphereRiemann.isComp_eq_of_mem hC hxC, ← connectedComponentIn_eq hxE] at hy
    exact hy hyE
  obtain ⟨d, hdE, hdS⟩ : (E ∩ closure S).Nonempty := by
    by_cases hyc : y ∈ closure S
    · exact ⟨y, hyE, hyc⟩
    obtain ⟨d, hd, hdS⟩ := SphereTopology.closure_inter_nonempty isClosed_closure
      ⟨s, subset_closure hs⟩ hyc
    have hsub : closure (connectedComponentIn (closure S)ᶜ y) ⊆ Sᶜ :=
      closure_minimal ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.mpr subset_closure)) hS.1.isClosed_compl
    exact ⟨d, isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hyc)) hsub hd, hdS⟩
  refine ⟨insert d S ∪ E, union_subset (insert_subset (hEC hdE) hSC) hEC,
    Or.inl (mem_insert_of_mem _ hs), Or.inr hyE, ?_⟩
  exact (hS.2.isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset hdS subset_closure)).union d (mem_insert _ _) hdE
      isPreconnected_connectedComponentIn

/-- A finite union of closed locally connected sets is locally connected. -/
theorem locConn_biUnion {ι : Type} [Finite ι] (I : Set ι) (K : ι → Set X)
    (hKc : ∀ i, IsClosed (K i)) (hKL : ∀ i, LocConn (K i)) : LocConn (⋃ i ∈ I, K i) := by
  induction I, I.toFinite using Set.Finite.induction_on with
  | empty => intro x hx; simp at hx
  | insert _ hf hind =>
    rw [biUnion_insert]
    exact HydroTrack.locConn_union (hKc _) (hf.isClosed_biUnion fun j _ => hKc j) (hKL _) hind

end General

/-- A curve on the sphere is a closed, connected and locally connected set. -/
theorem curve_piece {f : ℝ → ℂ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsClosed (pt '' (f '' Icc a b)) ∧ IsPreconnected (pt '' (f '' Icc a b)) ∧
      LocConn (pt '' (f '' Icc a b)) := by
  refine ⟨((isCompact_Icc.image_of_continuousOn hf).image OnePoint.continuous_coe).isClosed,
    (isPreconnected_Icc.image f hf).image pt OnePoint.continuous_coe.continuousOn,
    HydroTrack.locConn_pt_image ?_⟩
  have hloc : LocConn (Icc a b) := by
    intro x hx U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨Icc a b ∩ ball x r, inter_subset_inter_right _ hsub,
      ((convex_Icc _ _).inter (convex_ball _ _)).isPreconnected,
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr))⟩
  let : LocallyConnectedSpace (Icc a b) := locallyConnectedSpace_of_locConn hloc
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : Icc a b → f '' Icc a b := fun t => ⟨f t, mem_image_of_mem f t.2⟩
  have hF : Continuous F := hf.domRestrict.subtype_mk _
  have hs : Function.Surjective F := by
    rintro ⟨z, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  let : LocallyConnectedSpace (f '' Icc a b) :=
    (hF.isClosedMap.isQuotientMap hF hs).isCoinducing.locallyConnectedSpace
  exact locConn_of_locallyConnectedSpace _

/-- **Charts of the filled faces.** -/
theorem goalCharts : GoalCharts := by
  intro V hV m w hwc hwi A hA hAc C hC
  obtain ⟨hCc, hCconn, hCn⟩ :=
    (N30_1WindowConnectivity.finite_complementary_components_of_window_arcs hV w hwc hwi hA hAc).2 C hC
  obtain ⟨l, g, hVeq, _, hg⟩ := hV
  let P : Fin l ⊕ Fin m → Region := Sum.elim (fun i => pt '' (g i '' Icc 0 fullTurn))
    (fun j => pt '' (w j '' Icc 0 1))
  have hP : ∀ i, IsClosed (P i) ∧ IsPreconnected (P i) ∧ LocConn (P i) := by
    rintro (i | j)
    · exact curve_piece (hg i).1.continuous.continuousOn
    · exact curve_piece (hwc j)
  have hT : 0 < fullTurn := Real.two_pi_pos
  have hK : IsClosed (⋃ i, w i '' Icc 0 1) := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn (hwc i)).isClosed
  let L := frontier (points V) ∪ ⋃ i, w i '' Icc 0 1
  have hL : IsClosed L := isClosed_frontier.union hK
  have hL' : IsComp Lᶜ A := N30_1Component.isComp_compl_frontier_union V.isOpen hK hA
  have hR := SphereTopology.isRegion_of_isComp hL.isOpen_compl hL'
  have hS : IsRegion (pt '' A) := ⟨OnePoint.isOpenMap_coe _ hR.1,
    hR.2.image pt OnePoint.continuous_coe.continuousOn⟩
  have hfr : frontier A ⊆ L := by
    simpa only [compl_compl] using SphereTopology.frontier_subset_compl_of_isComp
      hL.isOpen_compl hL'
  have hEq : pt '' L = ⋃ i, P i := by
    rw [iUnion_sumElim]
    change pt '' (frontier (points V) ∪ ⋃ i, w i '' Icc 0 1) = _
    rw [image_union, hVeq, image_iUnion, image_iUnion]
    congr 1
    refine iUnion_congr fun i => congrArg _ ?_
    rw [← (hg i).2.1.image_uIcc hT.ne' 0, zero_add, uIcc_of_le hT.le]
  have hPS : ∀ i, P i ⊆ (pt '' A)ᶜ := by
    rintro i x hx ⟨z, hz, rfl⟩
    obtain ⟨y, hy, he⟩ := hEq.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
    exact SphereTopology.isComp_subset hL' hz (OnePoint.coe_injective he ▸ hy)
  have hfrC : frontier C ⊆ ⋃ i ∈ {i | P i ⊆ C}, P i := by
    intro x hx
    have hxC : x ∈ C := hCc.isClosed.frontier_subset hx
    have hxS : x ∉ pt '' A := SphereTopology.isComp_subset hC hxC
    have hCx := SphereRiemann.isComp_eq_of_mem hC hxC
    have hxcl : x ∈ closure (pt '' A) := by
      by_contra h
      refine hx.2 (mem_interior.mpr ⟨connectedComponentIn (closure (pt '' A))ᶜ x, ?_,
        isClosed_closure.isOpen_compl.connectedComponentIn, mem_connectedComponentIn h⟩)
      rw [hCx]
      exact connectedComponentIn_mono x (compl_subset_compl.mpr subset_closure)
    have hxf : x ∈ frontier (pt '' A) := by rw [hS.1.frontier_eq]; exact ⟨hxcl, hxS⟩
    rw [N30_1Chart.frontier_pt_image hR.1 hAc] at hxf
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hEq ▸ image_mono hfr hxf)
    refine mem_biUnion (show P i ⊆ C from ?_) hi
    rw [hCx]
    exact (hP i).2.1.subset_connectedComponentIn hi (hPS i)
  have hCL : LocConn C := locConn_of_frontier
    ((toFinite {i | P i ⊆ C}).isClosed_biUnion fun i _ => (hP i).1)
    (locConn_biUnion _ P (fun i => (hP i).1) fun i => (hP i).2.2) (iUnion₂_subset fun _ h => h) hfrC
  have hU := isConnected_compl_of_isComp_compl hS hC
  obtain ⟨u, hu⟩ := hU.nonempty
  exact SphereRiemann.exists_extended hCc hCconn hCn (locallyConnectedSpace_of_locConn hCL)
    ⟨u, hu, (hU.isPreconnected.connectedComponentIn hu).symm⟩

end IGBlueprint.Lib.N30_1FinKoebe
