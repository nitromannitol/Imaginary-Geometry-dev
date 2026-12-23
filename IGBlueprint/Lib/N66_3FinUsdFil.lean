import IGBlueprint.Lib.N64_5FinOld

/-!
# Node 66.3, used part: the filled path in the coordinates of the intrinsic cover

`fill_iff` (plane): `F` embeds the closed half-plane into the closed half-plane, the closed connected set `T` (the old path), filled, meets the image exactly in
the image of a segment `L` of the boundary. Then a point `F x` with `x` in the half-plane is in the filled union of `T` and `F '' Y` if and only if `x` is in
the filled union of `Y` and `L`. `esc`: a component which leaves an open set has a connected part inside the open set up to one boundary point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (comp_adh lower_conn jan_all south_out)
open IGBlueprint.Lib.N64_5Fin (strip_compl)

/-- **A component which leaves an open set** has a connected part inside the open set up to one boundary point. -/
theorem esc {Ω K : Set Sph} (hΩ : IsOpen Ω) (hK : IsClosed K) {x q : Sph} (hx : x ∈ Ω) (hq : q ∉ Ω) (h : x ∈ connectedComponentIn Kᶜ q) :
    ∃ P, IsPreconnected P ∧ x ∈ P ∧ Disjoint P K ∧ ∃ b ∈ P, b ∈ frontier Ω ∧ ∀ y ∈ P, y ≠ b → y ∈ Ω := by
  have hxK : x ∉ K := connectedComponentIn_subset _ _ h
  have hqK : q ∈ Kᶜ := by
    by_contra hn
    rw [connectedComponentIn_eq_empty hn] at h; exact h
  have hAo : IsOpen (Ω \ K) := hΩ.sdiff hK
  set P := connectedComponentIn (Ω \ K) x with hP
  have hxP : x ∈ P := mem_connectedComponentIn ⟨hx, hxK⟩
  have hPo : IsOpen P := N47_2Fin.isOpen_comp hAo x
  have hPs : P ⊆ Ω \ K := connectedComponentIn_subset _ _
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b ∈ closure P, b ∈ frontier Ω ∧ b ∉ K := by
    by_contra hn
    push Not at hn
    have hfr : ∀ y ∈ connectedComponentIn Kᶜ q, y ∉ frontier P := fun y hy hyf => by
      have hyK : y ∉ K := connectedComponentIn_subset _ _ hy
      rw [hPo.frontier_eq] at hyf
      by_cases hyΩ : y ∈ Ω
      · exact hyf.2 (comp_adh hyf.1 ⟨hyΩ, hyK⟩ ⟨hx, hxK⟩)
      · exact hyK (hn y hyf.1 (by rw [hΩ.frontier_eq]; exact ⟨closure_mono (hPs.trans sdiff_subset) hyf.1, hyΩ⟩))
    exact hq (hPs (N14_1.subset_of_frontier isPreconnected_connectedComponentIn hPo hfr ⟨x, h, hxP⟩ (mem_connectedComponentIn hqK))).1
  refine ⟨insert b P, ?_, Or.inr hxP, ?_, b, Or.inl rfl, hb2, fun y hy hne => (hPs (hy.resolve_left hne)).1⟩
  · exact isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hb1 subset_closure)
  · rw [disjoint_left]
    rintro y (rfl | hy) h1
    · exact hb3 h1
    · exact (hPs hy).2 h1

theorem front_lower {b : Sph} (hb : b ∈ frontier half) : b ∈ closure (closure half)ᶜ := by
  by_contra hn
  have h1 : b ∈ interior (closure half) := by rwa [closure_compl, mem_compl_iff, not_not] at hn
  have h2 := N57_2Fin.open_half isOpen_interior interior_subset h1
  rw [N1_1.isOpen_half.frontier_eq] at hb
  exact hb.2 h2

/-- A boundary point off a set of the closed half-plane is connected with the south. -/
theorem front_out {K : Set Sph} (hKh : K ⊆ closure half) {b : Sph} (hb : b ∈ frontier half) (hbK : b ∉ K) :
    b ∈ connectedComponentIn Kᶜ (north (-1)) := by
  have h1 : IsPreconnected (insert b (closure half)ᶜ) :=
    lower_conn.subset_closure (subset_insert _ _) (insert_subset (front_lower hb) subset_closure)
  exact h1.subset_connectedComponentIn (Or.inr south_out) (insert_subset hbK (compl_subset_compl.2 hKh)) (Or.inl rfl)

theorem mem_fill {A : Region} {x : Sph} : x ∉ coverFill A ↔ x ∈ connectedComponentIn Aᶜ (north (-1)) := by
  unfold coverFill; rw [mem_compl_iff, not_not]

section Plane

variable {F : SphereMap} {U T Y L : Set Sph}

/-- **The filled path in the coordinates of the chart.** -/
theorem fill_iff (hF : StripChart F U (F (pt 0)) (F pole)) (hU : U ⊆ half) (hT : IsClosed T) (hTh : T ⊆ closure half) (hY : IsClosed Y) (hYh : Y ⊆ closure half)
    (hL : IsClosed L) (hLh : L ⊆ frontier half) (hLc : IsPreconnected L) (hLp : pole ∈ L) (h1 : F '' L ⊆ T) (h2 : coverFill T ∩ F '' closure half ⊆ F '' L)
    {x : Sph} (hx : x ∈ half) : F x ∈ coverFill (T ∪ F '' Y) ↔ x ∈ coverFill (Y ∪ L) := by
  have hc : ContinuousOn F (closure half) := hF.1.1.2
  have hi : InjOn F (closure half) := hF.2
  have hLcl : L ⊆ closure half := hLh.trans frontier_subset_closure
  have hUi : F '' half = U := hF.1.1.1.2.2.1.image_eq
  have hUo : IsOpen U := hF.1.1.1.2.1.1
  have hTf : T ⊆ coverFill T := fun z hz h => connectedComponentIn_subset _ _ h hz
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hUcl : closure U = F '' closure half := by
    refine Subset.antisymm (closure_minimal (hUi ▸ image_mono subset_closure) (hK.image_of_continuousOn hc).isClosed) ?_
    rw [← hUi]; exact hc.image_closure
  have hUh : F '' closure half ⊆ closure half := hUcl ▸ closure_mono hU
  have hFY : IsClosed (F '' Y) := ((hY.isCompact).image_of_continuousOn (hc.mono hYh)).isClosed
  have hKc : IsClosed (T ∪ F '' Y) := hT.union hFY
  have hKh : T ∪ F '' Y ⊆ closure half := union_subset hTh ((image_mono hYh).trans hUh)
  have hAh : Y ∪ L ⊆ closure half := union_subset hYh hLcl
  -- a point of the closed half-plane is off `Y ∪ L` if its image is off the two sets
  have hoff : ∀ y ∈ closure half, F y ∈ T ∪ F '' Y ↔ y ∈ Y ∪ L := fun y hy => by
    constructor
    · rintro (h3 | ⟨y', h3, e⟩)
      · obtain ⟨y', h4, e⟩ := h2 ⟨hTf h3, y, hy, rfl⟩
        exact Or.inr (hi (hLcl h4) hy e ▸ h4)
      · exact Or.inl (hi (hYh h3) hy e ▸ h3)
    · rintro (h3 | h3)
      · exact Or.inr ⟨y, h3, rfl⟩
      · exact Or.inl (h1 ⟨y, h3, rfl⟩)
  have hs : north (-1) ∉ closure half := south_out
  refine not_iff_not.1 ?_
  rw [mem_fill, mem_fill]
  constructor
  · intro h
    obtain ⟨P, p1, p2, p3, b', p4, p5, p6⟩ := esc hUo hKc (hUi ▸ mem_image_of_mem F hx) (fun h3 => hs (subset_closure (hU h3))) h
    rw [(N38_1Fin.frontier_strip hF).1] at p5
    obtain ⟨b, hb, rfl⟩ := p5
    set P' : Set Sph := {y ∈ closure half | F y ∈ P} with hP'
    have e1 : F '' P' = P := by
      refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy.2) fun y hy => ?_
      by_cases e : y = F b
      · exact ⟨b, ⟨frontier_subset_closure hb, p4⟩, e.symm⟩
      · obtain ⟨y', hy', rfl⟩ : y ∈ F '' half := hUi ▸ p6 y hy e
        exact ⟨y', ⟨subset_closure hy', hy⟩, rfl⟩
    have p1' : IsPreconnected P' := by
      have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 hK
      have hemb : Topology.IsClosedEmbedding ((closure half).domRestrict F) :=
        (continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding (injOn_iff_injective.1 hi)
      have h3 : IsPreconnected ((closure half).domRestrict F '' (Subtype.val ⁻¹' P')) := by
        have : (closure half).domRestrict F '' (Subtype.val ⁻¹' P') = F '' P' := by
          ext y; constructor
          · rintro ⟨y', hy', rfl⟩; exact ⟨y', hy', rfl⟩
          · rintro ⟨y', hy', rfl⟩; exact ⟨⟨y', hy'.1⟩, hy', rfl⟩
        rw [this, e1]; exact p1
      have h4 := (hemb.isEmbedding.isInducing.isPreconnected_image.1 h3).image Subtype.val continuous_subtype_val.continuousOn
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 fun y hy => hy.1] at h4
    have p3' : P' ⊆ (Y ∪ L)ᶜ := fun y hy h3 => disjoint_left.1 p3 hy.2 ((hoff y hy.1).2 h3)
    have h5 := front_out hAh hb (p3' ⟨frontier_subset_closure hb, p4⟩)
    rw [connectedComponentIn_eq h5]
    exact p1'.subset_connectedComponentIn (x := b) ⟨frontier_subset_closure hb, p4⟩ p3' ⟨subset_closure hx, p2⟩
  · intro h
    obtain ⟨P, p1, p2, p3, b, p4, p5, p6⟩ := esc N1_1.isOpen_half (hY.union hL) hx (fun h3 => hs (subset_closure h3)) h
    have hPc : P ⊆ closure half := fun y hy => by
      by_cases e : y = b
      · rw [e]; exact frontier_subset_closure p5
      · exact subset_closure (p6 y hy e)
    have q1 : IsPreconnected (F '' P) := p1.image _ (hc.mono hPc)
    have q2 : F '' P ⊆ (T ∪ F '' Y)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ h3
      exact disjoint_left.1 p3 hy ((hoff y (hPc hy)).1 h3)
    have hbL : b ∉ L := fun h3 => disjoint_left.1 p3 p4 (Or.inr h3)
    have hbf : F b ∉ coverFill T := fun h3 => by
      obtain ⟨y', h4, e⟩ := h2 ⟨h3, b, hPc p4, rfl⟩
      exact hbL (hi (hLcl h4) (hPc p4) e ▸ h4)
    suffices key : F b ∈ connectedComponentIn (T ∪ F '' Y)ᶜ (north (-1)) by
      rw [connectedComponentIn_eq key]
      exact q1.subset_connectedComponentIn ⟨b, p4, rfl⟩ q2 ⟨x, p2, rfl⟩
    -- a point near by, outside of the image of the closed half-plane
    have hfc : IsClosed (coverFill T) := (N47_2Fin.isOpen_comp hT.isOpen_compl _).isClosed_compl
    set N : Set Sph := (T ∪ F '' Y)ᶜ ∩ (coverFill T)ᶜ with hN
    have hNo : IsOpen N := hKc.isOpen_compl.inter hfc.isOpen_compl
    have hbN : F b ∈ N := ⟨q2 ⟨b, p4, rfl⟩, hbf⟩
    have hO := N47_2Fin.isOpen_comp hNo (F b)
    have hUu : closure U ≠ univ := fun e => hs (closure_mono hU (e ▸ mem_univ _))
    obtain ⟨p, r1, r2⟩ : ∃ p ∈ connectedComponentIn N (F b), p ∉ closure U := by
      have hb' : b ≠ pole := fun e => hbL (e ▸ hLp)
      rcases N17_2Far.frontier_half_cases p5 with h3 | ⟨t, rfl⟩
      · exact absurd h3 hb'
      · obtain ⟨p, h3, h4⟩ := _root_.mem_closure_iff.1 (N47_2Fin.outside_near hF hUu t) _ hO (mem_connectedComponentIn hbN)
        exact ⟨p, h3, h4⟩
    have r3 := connectedComponentIn_subset _ _ r1
    have hpT : p ∈ connectedComponentIn Tᶜ (north (-1)) := mem_fill.1 r3.2
    have hD : IsClosed (F '' closure half) := (hK.image_of_continuousOn hc).isClosed
    have hsU : north (-1) ∉ closure U := fun h3 => hs (closure_mono hU h3)
    have hpD : p ∈ connectedComponentIn (F '' closure half)ᶜ (north (-1)) := by
      rw [← hUcl]
      exact (strip_compl hF hsU).subset_connectedComponentIn hsU Subset.rfl r2
    have hTD : T ∩ F '' closure half = F '' L := by
      refine Subset.antisymm (fun z hz => h2 ⟨hTf hz.1, hz.2⟩) fun z hz => ⟨h1 hz, image_mono hLcl hz⟩
    have hjan := jan_all hT hD (by rw [hTD]; exact hLc.image _ (hc.mono hLcl)) (x := north (-1)) (y := p)
      (fun h3 => h3.elim (fun h4 => hs (hTh h4)) fun h4 => hs (hUh h4)) (fun h3 => h3.elim (fun h4 => hs (hTh h4)) fun h4 => hs (hUh h4))
      (fun h3 => h3.elim (fun h4 => r3.1 (Or.inl h4)) fun h4 => r2 (hUcl ▸ h4)) hpT hpD
    have h6 : p ∈ connectedComponentIn (T ∪ F '' Y)ᶜ (north (-1)) :=
      connectedComponentIn_mono _ (compl_subset_compl.2 (union_subset_union_right _ (image_mono hYh))) hjan
    rw [connectedComponentIn_eq h6]
    have h7 : p ∈ connectedComponentIn (T ∪ F '' Y)ᶜ (F b) := connectedComponentIn_mono _ inter_subset_left r1
    rw [← connectedComponentIn_eq h7]
    exact mem_connectedComponentIn hbN.1

end Plane

end IGBlueprint.Lib.N66_3Fin
