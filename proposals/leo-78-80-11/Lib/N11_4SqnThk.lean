import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N15_3Access

/-! # Node 11.4, the two strands lie on one face: thick connected sets and split closed sets

`thick`: around a connected set of the closed half plane there is a connected set in the half plane, in a given neighbourhood.
`split`: a component of a closed set lies in a part of it which is open and closed in it and off a given closed set.
`joined`: let `K`, `S` be disjoint closed sets, `X` a connected set off `K` and `Y` one off `S`. Common points of `X` and `Y` are joined in the half plane
off `K ∪ S` (Janiszewski: the two cuts have the outside of the half plane in common). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

theorem ne_bot {x : Sph} (h : x ∈ closure half) : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h

theorem glue {A B : Set Sph} {x : Sph} (h : x ∈ closure half) (hA : A ∈ 𝓝[half] x) (hB : B ∈ 𝓝[half] x) (pA : IsPreconnected A) (pB : IsPreconnected B) :
    IsPreconnected (A ∪ B) := by
  have := ne_bot h
  obtain ⟨p, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem hA hB)
  exact pA.union p h1 h2 pB

/-- **A connected set of the closed half plane is thickened.** -/
theorem thick {X W : Set Sph} (hX : IsPreconnected X) (hh : X ⊆ closure half) (hW : IsOpen W) (hs : X ⊆ W) {x y : Sph} (hx : x ∈ X) (hy : y ∈ X) :
    ∃ Y, IsPreconnected Y ∧ Y ⊆ half ∩ W ∧ Y ∈ 𝓝[half] x ∧ Y ∈ 𝓝[half] y := by
  let P : Sph → Sph → Prop := fun x y => x ∈ closure half ∧ y ∈ closure half ∧ ∃ Y, IsPreconnected Y ∧ Y ⊆ half ∩ W ∧ Y ∈ 𝓝[half] x ∧ Y ∈ 𝓝[half] y
  have loc : ∀ x ∈ X, ∀ᶠ y in 𝓝[X] x, P x y := fun x hx => by
    obtain ⟨V, h1, h2, h3, h4⟩ := half_local (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hs hx)) : W ∈ 𝓝[half] x)
    have h5 : ∀ᶠ y in 𝓝 x, V ∈ 𝓝[half] y := by
      have := eventually_eventually_nhds.2 (mem_nhdsWithin_iff_eventually.1 h2)
      filter_upwards [this] with y hy using mem_nhdsWithin_iff_eventually.2 hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with y h6 h7
    exact ⟨hh hx, hh h7, V, h3, subset_inter h4 h1, h2, h6⟩
  have tr : ∀ a b c, P a b → P b c → P a c := by
    rintro a b c ⟨a1, b1, Y, y1, y2, y3, y4⟩ ⟨-, c1, Z, z1, z2, z3, z4⟩
    exact ⟨a1, c1, Y ∪ Z, glue b1 y4 z3 y1 z1, union_subset y2 z2, mem_of_superset y3 subset_union_left, mem_of_superset z4 subset_union_right⟩
  have sy : ∀ a b, P a b → P b a := by
    rintro a b ⟨a1, b1, Y, y1, y2, y3, y4⟩
    exact ⟨b1, a1, Y, y1, y2, y4, y3⟩
  exact (hX.induction₂ P loc (fun a b c _ _ _ h k => tr a b c h k) (fun a b _ _ h => sy a b h) hx hy).2.2

/-- **A component is split off.** -/
theorem split {F J : Set Sph} (hF : IsClosed F) (hJ : IsClosed J) {x : Sph} (hx : x ∈ F) (hd : Disjoint (connectedComponentIn F x) J) :
    ∃ K, IsClosed K ∧ IsClosed (F \ K) ∧ connectedComponentIn F x ⊆ K ∧ K ⊆ F ∧ Disjoint K J := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have ce : IsClosedEmbedding ((↑) : F → Sph) := hF.isClosedEmbedding_subtypeVal
  rw [connectedComponentIn_eq_image hx] at hd ⊢
  have hJ' : IsCompact ((↑) ⁻¹' J : Set F) := (hJ.preimage continuous_subtype_val).isCompact
  have : Nonempty {s : Set F // IsClopen s ∧ (⟨x, hx⟩ : F) ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨s, hs, hxs⟩, h1⟩ := hJ'.elim_directed_family_closed (fun s : {s : Set F // IsClopen s ∧ (⟨x, hx⟩ : F) ∈ s} => s.1) (fun s => s.2.1.1) (by
      rw [← connectedComponent_eq_iInter_isClopen]
      refine disjoint_left.2 fun y h1 h2 => ?_
      exact disjoint_left.1 hd ⟨y, h2, rfl⟩ h1)
    (fun a b => ⟨⟨a.1 ∩ b.1, a.2.1.inter b.2.1, a.2.2, b.2.2⟩, inter_subset_left, inter_subset_right⟩)
  refine ⟨(↑) '' s, ce.isClosedMap _ hs.1, ?_, image_mono (hs.connectedComponent_subset hxs), by rintro _ ⟨y, -, rfl⟩; exact y.2, ?_⟩
  · have e : F \ (↑) '' s = (↑) '' sᶜ := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h1⟩, fun k => h2 ⟨_, k, rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, fun ⟨w, hw, e⟩ => hz (Subtype.ext e ▸ hw)⟩
    rw [e]; exact ce.isClosedMap _ hs.compl.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ k
    exact disjoint_left.1 h1 k hy

/-- **Common points of `X` and `Y` are joined off both sets.** -/
theorem joined {K S X Y : Set Sph} (hK : IsClosed K) (hS : IsClosed S) (hd : Disjoint K S) (hX : IsPreconnected X) (hY : IsPreconnected Y)
    (Xh : X ⊆ closure half) (Yh : Y ⊆ closure half) (XK : Disjoint X K) (YS : Disjoint Y S) {x y : Sph} (x1 : x ∈ X) (x2 : x ∈ Y) (y1 : y ∈ X) (y2 : y ∈ Y) :
    ∃ Z, IsPreconnected Z ∧ Z ⊆ half \ (K ∪ S) ∧ Z ∈ 𝓝[half] x ∧ Z ∈ 𝓝[half] y := by
  have hoc : IsClosed (halfᶜ : Set Sph) := N15_3Acc.isClosed_compl_half
  obtain ⟨P, p1, p2, p3, p4⟩ := thick hX Xh hK.isOpen_compl (disjoint_left.1 XK) x1 y1
  obtain ⟨Q, q1, q2, q3, q4⟩ := thick hY Yh hS.isOpen_compl (disjoint_left.1 YS) x2 y2
  have near : ∀ z ∈ X, z ∈ Y → ∃ V ⊆ half \ (K ∪ S), V ∈ 𝓝[half] z ∧ IsPreconnected V := fun z h1 h2 => by
    have ho : (K ∪ S)ᶜ ∈ 𝓝 z := (hK.union hS).isOpen_compl.mem_nhds fun k => k.elim (disjoint_left.1 XK h1) (disjoint_left.1 YS h2)
    obtain ⟨V, v1, v2, v3, v4⟩ := half_local (mem_nhdsWithin_of_mem_nhds ho : (K ∪ S)ᶜ ∈ 𝓝[half] z)
    exact ⟨V, fun p hp => ⟨v4 hp, v1 hp⟩, v2, v3⟩
  obtain ⟨V, v1, v2, v3⟩ := near x x1 x2
  obtain ⟨W, w1, w2, w3⟩ := near y y1 y2
  have := ne_bot (Xh x1)
  have := ne_bot (Xh y1)
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem p3 q3) v2)
  obtain ⟨b, ⟨b1, b2⟩, b3⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem p4 q4) w2)
  have e : (halfᶜ ∪ K) ∩ (halfᶜ ∪ S) = halfᶜ := by rw [← union_inter_distrib_left, hd.inter_eq, union_empty]
  obtain ⟨E, e1, e2, e3, e4⟩ := N11_4Rba.jan_join (hoc.union hK) (hoc.union hS) (by rw [e]; exact N15_3Acc.isConnected_compl_half.isPreconnected) p1 q1
    (disjoint_left.2 fun p hp k => k.elim (fun k => k (p2 hp).1) (p2 hp).2) (disjoint_left.2 fun p hp k => k.elim (fun k => k (q2 hp).1) (q2 hp).2) a1 b1 a2 b2
  refine ⟨V ∪ E ∪ W, (v3.union a a3 e2 e1).union b (Or.inr e3) b3 w3, union_subset (union_subset v1 fun p hp => ?_) w1,
    mem_of_superset v2 fun p hp => Or.inl (Or.inl hp), mem_of_superset w2 subset_union_right⟩
  have h := disjoint_left.1 e4 hp
  exact ⟨by_contra fun k => h (Or.inl (Or.inl k)), fun k => h (k.elim (fun k => Or.inl (Or.inr k)) fun k => Or.inr (Or.inr k))⟩

end IGBlueprint.Lib.N11_4Sqn
