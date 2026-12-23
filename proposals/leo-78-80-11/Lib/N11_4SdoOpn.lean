import IGBlueprint.Lib.N11_4ArvFit

/-! # Node 11.4, the walk side: the fit domain is open along the line

`line_open`: with a real point the fit domain of a partition holds all real points near it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib.N11_4

variable {n N : ℕ} {B δ : ℝ} {Q : Partition n}

/-- A continuous injective map of an interval covers a neighbourhood of the image of an inner point. -/
theorem image_nhds {g : ℝ → ℝ} {a b x : ℝ} (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b)) (hx : x ∈ Ioo a b) : g '' Icc a b ∈ 𝓝 (g x) := by
  have hab : a < b := hx.1.trans hx.2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hx' := Ioo_subset_Icc_self hx
  rcases hc.strictMonoOn_of_injOn_Icc' hab.le hi with h | h
  · exact mem_of_superset (Icc_mem_nhds (h ha hx' hx.1) (h hx' hb hx.2)) (intermediate_value_Icc hab.le hc)
  · exact mem_of_superset (Icc_mem_nhds (h hx' hb hx.2) (h ha hx' hx.1)) (intermediate_value_Icc' hab.le hc)

theorem gate_open (hQ : Partition.validW Q N B δ) {i : Fin n} {z : ℂ} (hz : z ∈ withRails) {y : ℝ} (e : Q.gate i z = realPt y) :
    ∀ᶠ t : ℝ in 𝓝 y, realPt t ∈ Q.gate i '' withRails := by
  obtain ⟨g1, g2, g3, g4, -⟩ := hQ.2.2.1 i
  have hr : z ∉ rect := fun h => by
    obtain ⟨w, hw, e'⟩ := e ▸ g3 h
    obtain rfl := OnePoint.coe_injective e'
    exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
  have him : z.im = 0 ∨ z.im = 1 := by
    by_contra h
    push Not at h
    exact hr ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.2.2 h.2⟩
  have hz1 := abs_lt.1 hz.1
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε > 0, -4 < z.re - ε ∧ z.re + ε < 4 :=
    ⟨min ((z.re + 4) / 2) ((4 - z.re) / 2), lt_min (by linarith) (by linarith), by linarith [min_le_left ((z.re + 4) / 2) ((4 - z.re) / 2)],
      by linarith [min_le_right ((z.re + 4) / 2) ((4 - z.re) / 2)]⟩
  set l : ℝ → ℂ := fun τ => ⟨τ, z.im⟩ with hl
  have hlc : Continuous l := by
    have : l = fun τ : ℝ => (τ : ℂ) + (z.im : ℂ) * Complex.I := by
      funext τ; apply Complex.ext <;> simp [hl]
    rw [this]; fun_prop
  have hlm : ∀ τ ∈ Icc (z.re - ε) (z.re + ε), l τ ∈ withRails ∧ l τ ∉ rect := fun τ hτ =>
    ⟨⟨abs_lt.2 ⟨by show -4 < τ; linarith [hτ.1], by show τ < 4; linarith [hτ.2]⟩, hz.2⟩, fun h => by
      have h3 : 0 < z.im ∧ z.im < 1 := h.2
      rcases him with h4 | h4 <;> rw [h4] at h3 <;> linarith [h3.1, h3.2]⟩
  set g : ℝ → ℝ := fun τ => (value (Q.gate i (l τ))).re with hg
  have hgv : ∀ τ ∈ Icc (z.re - ε) (z.re + ε), Q.gate i (l τ) = realPt (g τ) := fun τ hτ => by
    obtain ⟨s, x, -, e', -⟩ := g4 _ ⟨(hlm τ hτ).1, (hlm τ hτ).2⟩
    have : g τ = x := by show (value (Q.gate i (l τ))).re = x; rw [e']; rfl
    rw [this, e']
  have hr' : IsInducing realPt := OnePoint.isOpenEmbedding_coe.isInducing.comp Complex.isometry_ofReal.isEmbedding.isInducing
  have hgc : ContinuousOn g (Icc (z.re - ε) (z.re + ε)) :=
    hr'.continuousOn_iff.2 ((g1.comp hlc.continuousOn fun τ hτ => (hlm τ hτ).1).congr fun τ hτ => (hgv τ hτ).symm)
  have hgi : InjOn g (Icc (z.re - ε) (z.re + ε)) := fun τ hτ σ hσ h => by
    have h3 := g2 (hlm τ hτ).1 (hlm σ hσ).1 (by rw [hgv τ hτ, hgv σ hσ, h])
    exact congrArg Complex.re h3
  have hz0 : l z.re = z := rfl
  have hy : g z.re = y := by show (value (Q.gate i (l z.re))).re = y; rw [hz0, e]; rfl
  have h3 := image_nhds hgc hgi (x := z.re) ⟨by linarith, by linarith⟩
  rw [hy] at h3
  filter_upwards [h3] with t ht
  obtain ⟨τ, hτ, rfl⟩ := ht
  exact ⟨l τ, (hlm τ hτ).1, hgv τ hτ⟩

/-- **The fit domain is open along the line.** -/
theorem line_open (hQ : Partition.validW Q N B δ) {y : ℝ} (h : realPt y ∈ fitDom Q) : ∀ᶠ t : ℝ in 𝓝 y, realPt t ∈ fitDom Q := by
  by_cases hg : ∃ i, realPt y ∈ Q.gate i '' withRails
  · obtain ⟨i, z, hz, e⟩ := hg
    exact (gate_open hQ hz e).mono fun t ht => Or.inr (mem_iUnion.2 ⟨i, ht⟩)
  have hc : realPt y ∈ closure Q.common := h.resolve_right fun h => hg (mem_iUnion.1 h)
  have hw : realPt y ∉ Q.wall := fun h => by
    obtain ⟨i, h⟩ := mem_iUnion.1 h
    exact hg ⟨i, image_mono transverse_subset_withRails h⟩
  have hwc : IsClosed Q.wall := isClosed_iUnion_of_finite fun i =>
    (isCompact_transverse.image_of_continuousOn ((hQ.2.2.1 i).1.mono transverse_subset_withRails)).isClosed
  have hpt : Continuous pt := OnePoint.continuous_coe
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (hwc.isOpen_compl.preimage hpt) (y : ℂ) hw
  set D : Set ℂ := ball (y : ℂ) ρ ∩ {z | 0 < z.im} with hD
  have hDc : IsPreconnected (pt '' D) := (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected).image _ hpt.continuousOn
  have hDs : pt '' D ⊆ half \ Q.wall := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem _ hz.2, hb hz.1⟩
  obtain ⟨z0, hz0, e⟩ := hQ.2.2.2.2.2.1
  obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 hc (pt '' ball (y : ℂ) ρ) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) (mem_image_of_mem _ (mem_ball_self hρ))
  have hpD : p ∈ pt '' D := by
    obtain ⟨z, hz, rfl⟩ := hp1
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have hsub : Q.common ⊆ half \ Q.wall := e ▸ connectedComponentIn_subset _ _
    obtain ⟨w, hw, e'⟩ := (hsub hp2).1
    exact OnePoint.coe_injective e' ▸ hw
  have hsub : pt '' D ⊆ Q.common := by
    rw [e] at hp2 ⊢
    rw [connectedComponentIn_eq hp2]
    exact hDc.subset_connectedComponentIn hpD hDs
  filter_upwards [Metric.ball_mem_nhds y hρ] with t ht
  refine Or.inl (closure_mono hsub (image_closure_subset_closure_image hpt (mem_image_of_mem pt ?_)))
  refine isOpen_ball.inter_closure ⟨?_, ?_⟩
  · rw [mem_ball, Complex.dist_of_im_eq (by simp)]
    simpa using ht
  · rw [Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ ((t : ℂ)).im
    simp

end IGBlueprint.Lib.N11_4Sdo
