import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.S2_N11_4FrDTop

/-!
# Node 11.4, `BaseStep`: topology

`jan_join`: Janiszewski's theorem on the sphere, for closed sets and connecting sets.
`hang`: arcs which start in a set and end in it do not make a point a cut point.
`far_line`: the part of the lower side beyond a level is connected.
`exists_room`: a closed neighbourhood of one closed set, off another.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

/-- **Janiszewski's theorem on the sphere.** Two points joined off `A`, and joined off `B`, are joined off `A ∪ B` when
`A ∩ B` is connected. -/
theorem jan_join {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {P Q : Set Sph}
    (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hPA : Disjoint P A) (hQB : Disjoint Q B) {a b : Sph}
    (haP : a ∈ P) (hbP : b ∈ P) (haQ : a ∈ Q) (hbQ : b ∈ Q) :
    ∃ E : Set Sph, IsPreconnected E ∧ a ∈ E ∧ b ∈ E ∧ Disjoint E (A ∪ B) := by
  obtain ⟨h, hh⟩ := SectorSeparation.exists_homeo_pole a
  have rep : ∀ C : Set Sph, IsClosed C → a ∉ C → ∃ C' : Set ℂ, IsCompact C' ∧ pt '' C' = h '' C := by
    intro C hC haC
    have hp : pole ∉ h '' C := by
      rintro ⟨q, hq, e⟩
      exact haC (h.injective (e.trans hh.symm) ▸ hq)
    refine ⟨pt ⁻¹' (h '' C), ((OnePoint.isClosed_iff_of_notMem hp).1 (h.isClosedMap _ hC)).2, ?_⟩
    rw [image_preimage_eq_iff]
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe w => exact ⟨w, rfl⟩
  have haA : a ∉ A := disjoint_left.1 hPA haP
  have haB : a ∉ B := disjoint_left.1 hQB haQ
  obtain ⟨A', cA, eA⟩ := rep A hA haA
  obtain ⟨B', cB, eB⟩ := rep B hB haB
  have ptj : Function.Injective pt := OnePoint.coe_injective
  have hI : IsPreconnected (A' ∩ B') := by
    have e : pt '' (A' ∩ B') = h '' (A ∩ B) := by
      rw [image_inter ptj, eA, eB, image_inter h.injective]
    have h1 : IsPreconnected (pt '' (A' ∩ B')) := e ▸ hAB.image _ h.continuous.continuousOn
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 h1
  have off : ∀ {C : Set Sph} {q : Sph}, q ∉ C → h q ∉ h '' C := fun hq ⟨q', hq', e⟩ => hq (h.injective e ▸ hq')
  have join : ∀ {R C : Set Sph}, IsPreconnected R → Disjoint R C → a ∈ R → b ∈ R →
      h b ∈ connectedComponentIn (h '' C)ᶜ (h a) := fun hR hd ha hb =>
    (hR.image _ h.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ ha)
      (by rintro _ ⟨q, hq, rfl⟩; exact off (disjoint_left.1 hd hq)) (mem_image_of_mem _ hb)
  have eU : pt '' (A' ∪ B') = h '' (A ∪ B) := by rw [image_union, eA, eB, image_union]
  have h3 := N47_2Fin.jan_sph cA cB hI (x := h a) (y := h b) (eU ▸ off fun k => k.elim haA haB)
    (eU ▸ off fun k => k.elim (disjoint_left.1 hPA hbP) (disjoint_left.1 hQB hbQ)) (eA ▸ join hP hPA haP hbP)
    (eB ▸ join hQ hQB haQ hbQ)
  rw [eU] at h3
  have hab : a ∉ A ∪ B := fun k => k.elim haA haB
  refine ⟨h.symm '' connectedComponentIn (h '' (A ∪ B))ᶜ (h a),
    isPreconnected_connectedComponentIn.image _ h.symm.continuous.continuousOn,
    ⟨h a, mem_connectedComponentIn (off hab), h.symm_apply_apply a⟩, ⟨h b, h3, h.symm_apply_apply b⟩, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hk
  exact connectedComponentIn_subset _ _ hq ⟨_, hk, h.apply_symm_apply q⟩

/-- **Arcs with both ends in `B`.** If `B` without `p` is connected, so is the union with arcs which start and end in `B`. -/
theorem hang {ι : Type*} {B : Set Sph} {p : Sph} (hB : IsPreconnected (B \ {p})) (g : ι → ℝ → Sph)
    (hc : ∀ i, ContinuousOn (g i) (Icc 0 1)) (hi : ∀ i, InjOn (g i) (Icc 0 1)) (h0 : ∀ i, g i 0 ∈ B)
    (h1 : ∀ i, g i 1 ∈ B) : IsPreconnected ((B ∪ ⋃ i, g i '' Icc 0 1) \ {p}) := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- every point is joined to `B \ {p}`
  have key : ∀ q ∈ (B ∪ ⋃ i, g i '' Icc 0 1) \ {p}, ∃ T ⊆ (B ∪ ⋃ i, g i '' Icc 0 1) \ {p},
      IsPreconnected T ∧ q ∈ T ∧ (T ∩ (B \ {p})).Nonempty := by
    rintro q ⟨hq | hq, hqp⟩
    · exact ⟨{q}, singleton_subset_iff.2 ⟨Or.inl hq, hqp⟩, isPreconnected_singleton, rfl, q, rfl, hq, hqp⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq
      have sub : ∀ T ⊆ Icc (0 : ℝ) 1, (∀ u ∈ T, g i u ≠ p) → g i '' T ⊆ (B ∪ ⋃ i, g i '' Icc 0 1) \ {p} := by
        rintro T hT hne _ ⟨u, hu, rfl⟩
        exact ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hT hu)⟩), hne u hu⟩
      by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, g i t = p ∧ t < s
      · obtain ⟨t, ht, htp, hts⟩ := h
        have hne : ∀ u ∈ Icc s 1, g i u ≠ p := fun u hu e =>
          (hts.trans_le hu.1).ne' (hi i ⟨hs.1.trans hu.1, hu.2⟩ ht (e.trans htp.symm))
        have hT : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.1
        exact ⟨g i '' Icc s 1, sub _ hT hne, isPreconnected_Icc.image _ ((hc i).mono hT),
          mem_image_of_mem _ ⟨le_rfl, hs.2⟩, g i 1, mem_image_of_mem _ ⟨hs.2, le_rfl⟩, h1 i, hne 1 ⟨hs.2, le_rfl⟩⟩
      · have hne : ∀ u ∈ Icc 0 s, g i u ≠ p := fun u hu e => by
          rcases hu.2.lt_or_eq with k | k
          · exact h ⟨u, ⟨hu.1, hu.2.trans hs.2⟩, e, k⟩
          · exact hqp (by rw [← k]; exact e)
        have hT : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.2
        exact ⟨g i '' Icc 0 s, sub _ hT hne, isPreconnected_Icc.image _ ((hc i).mono hT),
          mem_image_of_mem _ ⟨hs.1, le_rfl⟩, g i 0, mem_image_of_mem _ ⟨le_rfl, hs.1⟩, h0 i, hne 0 ⟨le_rfl, hs.1⟩⟩
  refine isPreconnected_of_forall_pair fun q hq q' hq' => ?_
  obtain ⟨T, t1, t2, t3, z, z1, z2⟩ := key q hq
  obtain ⟨T', t1', t2', t3', z', z1', z2'⟩ := key q' hq'
  have hBs : B \ {p} ⊆ (B ∪ ⋃ i, g i '' Icc 0 1) \ {p} := sdiff_subset_sdiff_left subset_union_left
  exact ⟨T ∪ B \ {p} ∪ T', union_subset (union_subset t1 hBs) t1', Or.inl (Or.inl t3), Or.inr t3',
    IsPreconnected.union z' (Or.inr z2') z1' (IsPreconnected.union z z1 z2 t2 hB) t2'⟩

/-- The far side of a window, as in `N11_4FrD.far_image`, with the map. -/
theorem far_map (e : End) (D : ℝ) : (e.near (-D))ᶜ =
    (fun z : ℂ => e.turn (exchange (pt z))) '' closedBall (0 : ℂ) (Real.exp (-D)) := by
  have hR : (0 : ℝ) < Real.exp D := Real.exp_pos D
  have ex0 : exchange (pt 0) = pole := by
    show dilation (-1) (invert (pt 0)) = pole
    rw [show invert (pt 0) = pole from ite_eq_left rfl]
    rfl
  have key : (pt '' ball (0 : ℂ) (Real.exp D))ᶜ = (fun z => exchange (pt z)) '' closedBall (0 : ℂ) (Real.exp (-D)) := by
    ext p
    constructor
    · intro hp
      induction p using OnePoint.rec with
      | infty => exact ⟨0, mem_closedBall_self (Real.exp_pos _).le, ex0⟩
      | coe z =>
        have hz : Real.exp D ≤ ‖z‖ := by
          by_contra h
          exact hp ⟨z, mem_ball_zero_iff.2 (not_le.1 h), rfl⟩
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans_le hz)
        refine ⟨-z⁻¹, mem_closedBall_zero_iff.2 ?_, ?_⟩
        · rw [norm_neg, norm_inv, Real.exp_neg]
          exact inv_anti₀ hR hz
        · show exchange (pt (-z⁻¹)) = pt z
          rw [exchange_pt (neg_ne_zero.2 (inv_ne_zero hz0))]
          simp
    · rintro ⟨z, hz, rfl⟩ ⟨w, hw, e1⟩
      have hz := mem_closedBall_zero_iff.1 hz
      have hw := mem_ball_zero_iff.1 hw
      by_cases hz0 : z = 0
      · subst hz0
        exact OnePoint.coe_ne_infty w (e1.trans ex0)
      · have e2 : pt w = pt (-z⁻¹) := e1.trans (exchange_pt hz0)
        rw [OnePoint.coe_injective e2, norm_neg, norm_inv] at hw
        have := inv_anti₀ (norm_pos_iff.2 hz0) hz
        rw [← Real.exp_neg, neg_neg] at this
        exact absurd hw (not_lt.2 this)
  rw [near_eq_preimage, neg_neg, ← preimage_compl, key]
  ext p
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, ((turnHomeo e).symm_apply_eq.2 h)⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, ((turnHomeo e).symm_apply_eq.1 h)⟩

/-- The lower side beyond a level is connected. -/
theorem far_line (e : End) (D : ℝ) : IsPreconnected (halfᶜ ∩ (e.near (-D))ᶜ) := by
  have hg : Continuous fun z : ℂ => e.turn (exchange (pt z)) := (turnHomeo e).continuous.comp
    (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe)
  have hh : ∀ z : ℂ, e.turn (exchange (pt z)) ∈ half ↔ 0 < z.im := fun z => by
    rw [turn_mem_half, show exchange (pt z) = End.top.turn (pt z) from rfl, turn_mem_half, N11_4FrD.half_eq]
  have e1 : halfᶜ ∩ (e.near (-D))ᶜ =
      (fun z : ℂ => e.turn (exchange (pt z))) '' (closedBall (0 : ℂ) (Real.exp (-D)) ∩ {z | z.im ≤ 0}) := by
    rw [far_map]
    ext p
    constructor
    · rintro ⟨h, z, hz, rfl⟩
      exact ⟨z, ⟨hz, not_lt.1 fun k => h ((hh z).2 k)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨fun k => not_lt.2 h ((hh z).1 k), z, hz, rfl⟩
  rw [e1]
  exact ((convex_closedBall _ _).inter (convex_halfSpace_im_le 0)).isPreconnected.image _ hg.continuousOn

/-- A closed neighbourhood of a closed set, off another one. -/
theorem exists_room {M Q : Set Sph} (hM : IsClosed M) (hQ : IsClosed Q) (h : Disjoint M Q) :
    ∃ O : Set Sph, IsOpen O ∧ M ⊆ O ∧ Disjoint (closure O) Q := by
  obtain ⟨O, h1, h2, h3⟩ := normal_exists_closure_subset hM hQ.isOpen_compl (disjoint_left.1 h)
  exact ⟨O, h1, h2, disjoint_left.2 h3⟩

end IGBlueprint.Lib.N11_4Rba
