import IGBlueprint.Lib.N7_4FinT

/-!
# Node 7.4: two charts of the same region

`same_region`: two charts whose images miss the same closed set, whose edges inside the half-plane lie in
this set, and which reach a common real point off it, have the same image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem)
open IGBlueprint.Lib.N17_2Chart (aff)

/-- `F` is a chart of a region of the half-plane cut out by `K`. -/
structure Rgn (F : SphereMap) (K : Set Sph) : Prop where
  emb : Emb F
  off : ∀ p ∈ half, F p ∉ K
  edge : ∀ p ∈ closure half, p ∉ half → F p ∈ half → F p ∈ K

variable {F G : SphereMap} {K : Set Sph}

/-- A connected set off `K` that meets the region lies in it. -/
theorem Rgn.sub_of_meet (h : Rgn F K) {D : Set Sph} (hD : IsPreconnected D) (hDh : D ⊆ half)
    (hDK : Disjoint D K) (hm : (D ∩ F '' half).Nonempty) : D ⊆ F '' half := by
  have hcl : IsCompact (F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn h.emb.cont
  have hop : IsOpen (F '' half) := by
    have hH : IsOpen H := N1_1.isOpen_H
    have hinj : InjOn (localCoord F) H := fun z hz z' hz' e => by
      have h1 : ∀ {q : ℂ}, q ∈ H → F (pt q) = pt (localCoord F q) := fun {q} hq => by
        obtain ⟨q', -, h2⟩ := h.emb.up ⟨q, hq, rfl⟩
        show F (pt q) = pt (value (F (pt q)))
        rw [← h2]; rfl
      have h2 := h.emb.inj (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨z', hz', rfl⟩)
        (by rw [h1 hz, h1 hz', e])
      exact OnePoint.coe_injective h2
    rw [h.emb.pre.image_half]
    refine OnePoint.isOpenMap_coe _ ?_
    have hcon : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
    rcases (h.emb.diff.analyticOnNhd hH).is_constant_or_isOpen hcon with ⟨c, hc⟩ | h3
    · exfalso
      have i1 : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
      have i2 : 2 * Complex.I ∈ H := by show (0 : ℝ) < (2 * Complex.I).im; simp
      have h4 := hinj i1 i2 ((hc _ i1).trans (hc _ i2).symm)
      have h5 := congrArg Complex.im h4
      norm_num at h5
    · exact h3 H subset_rfl hH
  have hsub : D ∩ F '' closure half ⊆ F '' half := by
    rintro _ ⟨hz, p, hp, rfl⟩
    by_cases hph : p ∈ half
    · exact ⟨p, hph, rfl⟩
    · exact absurd (h.edge p hp hph (hDh hz)) (disjoint_left.1 hDK hz)
  intro z hz
  by_contra hzF
  obtain ⟨y, hy, hy1, hy2⟩ := hD (F '' half) (F '' closure half)ᶜ hop hcl.isClosed.isOpen_compl
    (fun x hx => by
      by_cases hx' : x ∈ F '' closure half
      · exact Or.inl (hsub ⟨hx, hx'⟩)
      · exact Or.inr hx') hm ⟨z, hz, fun hz' => hzF (hsub ⟨hz, hz'⟩)⟩
  exact hy2 (image_mono subset_closure hy1)

/-- Half-discs at a real point off a closed set. -/
theorem exists_disc (hK : IsClosed K) {v : ℝ} (hv : realPt v ∉ K) : ∃ D : Set Sph, IsPreconnected D ∧
    D ⊆ half ∧ Disjoint D K ∧ ∃ U ∈ 𝓝 (realPt v), U ∩ half ⊆ D := by
  have h1 : (pt ⁻¹' Kᶜ) ∈ 𝓝 (v : ℂ) :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hv)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨pt '' (Metric.ball (v : ℂ) r ∩ H), ?_, ?_, ?_, pt '' Metric.ball (v : ℂ) r, ?_, ?_⟩
  · refine (((convex_ball _ _).inter ?_).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
    exact convex_halfSpace_im_gt 0
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.2, rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzK
    exact hb hz.1 hzK
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ hr)
  · rintro _ ⟨⟨z, hz, rfl⟩, w, hw, e⟩
    exact ⟨z, ⟨hz, by rw [← OnePoint.coe_injective e]; exact hw⟩, rfl⟩

theorem Rgn.meets (h : Rgn F K) {x v : ℝ} (hx : F (realPt x) = realPt v) {U : Set Sph}
    (hU : U ∈ 𝓝 (realPt v)) : (U ∩ half ∩ F '' half).Nonempty := by
  have h1 : Tendsto F (𝓝[half] (realPt x)) (𝓝 (realPt v)) := by
    rw [← hx]
    exact (h.emb.cont _ (realPt_mem x)).mono_left (nhdsWithin_mono _ subset_closure)
  have h2 : (𝓝[half] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (realPt_mem x)
  obtain ⟨p, hp1, hp2⟩ := ((h1.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨F p, ⟨hp1, h.emb.up hp2⟩, p, hp2, rfl⟩

/-- **Two charts of the same region.** -/
theorem same_region (hF : Rgn F K) (hG : Rgn G K) (hK : IsClosed K) {x y v : ℝ} (hv : realPt v ∉ K)
    (hx : F (realPt x) = realPt v) (hy : G (realPt y) = realPt v) : F '' half = G '' half := by
  obtain ⟨D, hD, hDh, hDK, U, hU, hUD⟩ := exists_disc hK hv
  have key : ∀ {F G : SphereMap}, Rgn F K → Rgn G K → ∀ {x y : ℝ}, F (realPt x) = realPt v →
      G (realPt y) = realPt v → F '' half ⊆ G '' half := fun {F G} hF hG {x y} hx hy => by
    have hD1 : D ⊆ F '' half := hF.sub_of_meet hD hDh hDK ((hF.meets hx hU).mono fun z hz => ⟨hUD hz.1, hz.2⟩)
    have hD2 : D ⊆ G '' half := hG.sub_of_meet hD hDh hDK ((hG.meets hy hU).mono fun z hz => ⟨hUD hz.1, hz.2⟩)
    obtain ⟨z, hz, -⟩ := hF.meets hx hU
    have hzD := hUD hz
    refine hG.sub_of_meet ?_ (image_subset_iff.2 fun p hp => hF.emb.up hp) ?_ ⟨z, hD1 hzD, hD2 hzD⟩
    · refine IsPreconnected.image ?_ _ (hF.emb.cont.mono subset_closure)
      exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hF.off p hp
  exact (key hF hG hx hy).antisymm (key hG hF hy hx)

/-- Charts of the same region that agree at the root differ by a dilation. -/
theorem dil_of_region (hF : Rgn F K) (hG : Rgn G K) (hK : IsClosed K) {x y v : ℝ} (hv : realPt v ∉ K)
    (hx : F (realPt x) = realPt v) (hy : G (realPt y) = realPt v) (h0 : F (pt 0) = G (pt 0)) :
    ∃ a : ℝ, 0 < a ∧ EqOn F (G ∘ dilation a) (closure half) := by
  obtain ⟨a, b, ha, he⟩ := N7_3Fin.aff_of_range hF.emb.pre hG.emb (same_region hF hG hK hv hx hy)
  have h1 := he N17_2Chart.pt_zero_mem
  have h2 : aff a b (pt 0) = realPt b := by
    rw [N17_2Chart.aff_pt, mul_zero, zero_add]; rfl
  have h3 : pt 0 = realPt b := by
    refine hG.emb.inj N17_2Chart.pt_zero_mem (realPt_mem b) ?_
    rw [← h0, h1]
    exact congrArg G h2
  have h4 : b = 0 := N7_3Fin.realPt_inj (h3.symm.trans N7_3Fin.realPt_zero.symm)
  refine ⟨a, ha, ?_⟩
  rw [N17_2Chart.dilation_eq, ← h4]
  exact he

end IGBlueprint.Lib.N7_4Fin
