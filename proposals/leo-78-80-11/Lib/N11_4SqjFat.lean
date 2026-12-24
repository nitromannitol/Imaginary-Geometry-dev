import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.S2_N11_4FrDTop
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N6_5Exchange

/-! # Node 11.4, `CoverStep`: a pair lies strictly inside a larger pair

`exists_fat`: a closed connected locally connected set in the closed half plane lies strictly inside another one, in any open set around it: finitely many half discs
are added. `exists_chain`: every pair has a strictly increasing chain of larger pairs, which stays in two closed disjoint sets. -/

set_option autoImplicit false
open Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg

/-- `A` lies strictly inside `B`, seen in the closed half plane. -/
def Room (A B : Set Sph) : Prop := Disjoint A (closure (closure half \ B))

theorem Room.mono {A A' B B' : Set Sph} (h : Room A B) (h1 : A' ⊆ A) (h2 : B ⊆ B') : Room A' B' :=
  Disjoint.mono h1 (closure_mono (sdiff_subset_sdiff_right h2)) h

/-- Around a point of the plane: half discs. -/
theorem cell_plane {z : ℂ} {U : Set Sph} (hU : U ∈ 𝓝 (pt z)) :
    ∃ D O : Set Sph, IsClosed D ∧ IsPreconnected D ∧ SphereRiemann.LocConn D ∧ D ⊆ closure half ∩ U ∧ IsOpen O ∧ pt z ∈ O ∧ O ∩ closure half ⊆ D := by
  have hV : pt ⁻¹' U ∈ 𝓝 z := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 hV
  set A : Set ℂ := closedBall z r ∩ {w | 0 ≤ w.im} with hA
  have hcv : Convex ℝ A := (convex_closedBall z r).inter (convex_halfSpace_im_ge 0)
  have hc : IsCompact A := (isCompact_closedBall z r).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hg : ContinuousOn pt A := OnePoint.continuous_coe.continuousOn
  refine ⟨pt '' A, pt '' ball z r, (hc.image_of_continuousOn hg).isClosed, hcv.isPreconnected.image _ hg, N11_4FrD.locConn_convex_image hcv hc hg, ?_,
    OnePoint.isOpenMap_coe _ isOpen_ball, mem_image_of_mem _ (mem_ball_self hr), ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨N4_5.pt_mem_closure_half hw.2, h hw.1⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, k⟩
    exact ⟨w, ⟨ball_subset_closedBall hw, N6_3Fin.closure_half_coe k⟩, rfl⟩

theorem cell {p : Sph} {U : Set Sph} (hU : U ∈ 𝓝 p) :
    ∃ D O : Set Sph, IsClosed D ∧ IsPreconnected D ∧ SphereRiemann.LocConn D ∧ D ⊆ closure half ∩ U ∧ IsOpen O ∧ p ∈ O ∧ O ∩ closure half ⊆ D := by
  induction p using OnePoint.rec with
  | coe z => exact cell_plane hU
  | infty =>
    have hc : Continuous exchange := N17_2Rev.continuous_exchange
    have hee : ∀ q, exchange (exchange q) = q := N3_2.exchange_exchange
    have hV : exchange ⁻¹' U ∈ 𝓝 (pt 0) := hc.continuousAt.preimage_mem_nhds (by rw [N33_1Fin.exchange_zero]; exact hU)
    have hm : MapsTo exchange (closure half) (closure half) := N3_2.mapsTo_exchange
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hV : pt ⁻¹' (exchange ⁻¹' U) ∈ 𝓝 (0 : ℂ))
    set A : Set ℂ := closedBall 0 r ∩ {w | 0 ≤ w.im} with hA
    have hcv : Convex ℝ A := (convex_closedBall 0 r).inter (convex_halfSpace_im_ge 0)
    have hcA : IsCompact A := (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hg : ContinuousOn (fun z => exchange (pt z)) A := (hc.comp OnePoint.continuous_coe).continuousOn
    refine ⟨(fun z => exchange (pt z)) '' A, exchange ⁻¹' (pt '' ball 0 r), (hcA.image_of_continuousOn hg).isClosed, hcv.isPreconnected.image _ hg,
      N11_4FrD.locConn_convex_image hcv hcA hg, ?_, (OnePoint.isOpenMap_coe _ isOpen_ball).preimage hc, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨hm (N4_5.pt_mem_closure_half hw.2), h hw.1⟩
    · refine mem_preimage.2 ?_
      change exchange pole ∈ _
      rw [N33_1Fin.exchange_pole]; exact mem_image_of_mem _ (mem_ball_self hr)
    · rintro q ⟨⟨w, hw, e⟩, k⟩
      have hw' : exchange (pt w) = q := by rw [show pt w = exchange q from e, hee]
      refine ⟨w, ⟨ball_subset_closedBall hw, N6_3Fin.closure_half_coe ?_⟩, hw'⟩
      rw [show pt w = exchange q from e]; exact hm k

/-- **A larger set around `N`** in a given open set. -/
theorem exists_fat {N U : Set Sph} (h1 : IsClosed N) (h2 : IsPreconnected N) (h3 : SphereRiemann.LocConn N) (h4 : N ⊆ closure half) (hU : IsOpen U) (hN : N ⊆ U) :
    ∃ N' : Set Sph, IsClosed N' ∧ IsPreconnected N' ∧ SphereRiemann.LocConn N' ∧ N' ⊆ closure half ∩ U ∧ N ⊆ N' ∧ Room N N' := by
  choose! D O d1 d2 d3 d4 d5 d6 d7 using fun p (hp : p ∈ N) => cell (hU.mem_nhds (hN hp))
  obtain ⟨t, ht, hc⟩ := h1.isCompact.elim_nhds_subcover O fun p hp => (d5 p hp).mem_nhds (d6 p hp)
  have key : ∀ s : Finset Sph, (∀ p ∈ s, p ∈ N) → ∃ N' : Set Sph, IsClosed N' ∧ IsPreconnected N' ∧ SphereRiemann.LocConn N' ∧ N' ⊆ closure half ∩ U ∧ N ⊆ N' ∧
      ∀ p ∈ s, D p ⊆ N' := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨N, h1, h2, h3, fun p hp => ⟨h4 hp, hN hp⟩, Subset.rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert a s _ ih =>
      intro hs
      obtain ⟨M, m1, m2, m3, m4, m5, m6⟩ := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have ha := hs a (Finset.mem_insert_self a s)
      refine ⟨M ∪ D a, m1.union (d1 a ha), m2.union a (m5 ha) (d7 a ha ⟨d6 a ha, h4 ha⟩) (d2 a ha), HydroTrack.locConn_union m1 (d1 a ha) m3 (d3 a ha),
        union_subset m4 (d4 a ha), m5.trans subset_union_left, fun p hp => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact subset_union_right
      · exact (m6 p hp).trans subset_union_left
  obtain ⟨N', n1, n2, n3, n4, n5, n6⟩ := key t ht
  refine ⟨N', n1, n2, n3, n4, n5, ?_⟩
  have hW : IsOpen (⋃ p ∈ t, O p) := isOpen_biUnion fun p hp => d5 p (ht p hp)
  refine disjoint_left.2 fun q hq k => ?_
  refine closure_minimal (t := (⋃ p ∈ t, O p)ᶜ) (fun x hx hxW => ?_) hW.isClosed_compl k (hc hq)
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxW
  exact hx.2 (n6 p hp (d7 p (ht p hp) ⟨hxp, hx.1⟩))

/-- **A chain of pairs**, each strictly inside the next one, all in two closed disjoint sets. -/
theorem exists_chain {N C : Set Sph} (hP : Pair N C) : ∃ (A B : Set Sph) (P Q : ℕ → Set Sph), IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ P 0 = N ∧ Q 0 = C ∧
    (∀ j, Pair (P j) (Q j)) ∧ Monotone P ∧ Monotone Q ∧ (∀ j, Room (P j) (P (j + 1))) ∧ (∀ j, Room (Q j) (Q (j + 1))) ∧ (∀ j, P j ⊆ A) ∧ ∀ j, Q j ⊆ B := by
  obtain ⟨U, hU, hNU, hUc⟩ := normal_exists_closure_subset hP.nClosed hP.cClosed.isOpen_compl (disjoint_left.1 hP.disj)
  obtain ⟨V, hV, hCV, hVc⟩ := normal_exists_closure_subset hP.cClosed (isClosed_closure (s := U)).isOpen_compl fun p hp k => hUc k hp
  have hAB : Disjoint (closure U) (closure V) := disjoint_left.2 fun p h1 h2 => hVc h2 h1
  let X := {q : Set Sph × Set Sph // Pair q.1 q.2 ∧ q.1 ⊆ U ∧ q.2 ⊆ V}
  have step : ∀ x : X, ∃ y : X, x.1.1 ⊆ y.1.1 ∧ x.1.2 ⊆ y.1.2 ∧ Room x.1.1 y.1.1 ∧ Room x.1.2 y.1.2 := by
    rintro ⟨⟨M, D⟩, h, hM, hD⟩
    obtain ⟨M', m1, m2, m3, m4, m5, m6⟩ := exists_fat h.nClosed h.nConn h.nLoc h.nSub hU hM
    obtain ⟨D', d1, d2, d3, d4, d5, d6⟩ := exists_fat h.cClosed h.cConn h.cLoc h.cSub hV hD
    refine ⟨⟨(M', D'), ⟨m1, d1, m2, d2, m3, d3, fun p hp => (m4 hp).1, fun p hp => (d4 hp).1, ?_, ?_, ?_⟩, fun p hp => (m4 hp).2, fun p hp => (d4 hp).2⟩, m5, d5, m6, d6⟩
    · exact hAB.mono (fun p hp => subset_closure (m4 hp).2) fun p hp => subset_closure (d4 hp).2
    · obtain ⟨p, hp, k⟩ := h.nLine; exact ⟨p, m5 hp, k⟩
    · obtain ⟨p, hp, k⟩ := h.cLine; exact ⟨p, d5 hp, k⟩
  choose F f1 f2 f3 f4 using step
  let G : ℕ → X := fun n => Nat.rec ⟨(N, C), hP, hNU, hCV⟩ (fun _ x => F x) n
  exact ⟨closure U, closure V, fun j => (G j).1.1, fun j => (G j).1.2, isClosed_closure, isClosed_closure, hAB, rfl, rfl, fun j => (G j).2.1,
    monotone_nat_of_le_succ fun j => f1 (G j), monotone_nat_of_le_succ fun j => f2 (G j), fun j => f3 (G j), fun j => f4 (G j),
    fun j => (G j).2.2.1.trans subset_closure, fun j => (G j).2.2.2.trans subset_closure⟩

end IGBlueprint.Lib.N11_4Sqj
