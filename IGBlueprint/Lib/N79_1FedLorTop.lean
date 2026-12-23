import IGBlueprint.Lib.N79_1RulOrdStr

/-!
# `LiftOrder` of node 79.1: two proper lines which touch

`Half F f t`: near the time `t` the line `F` is in the closure of a connected set off the line `f`. Then `F` is near `t` on one closed side of `f`
(`Half.side`). `Half.swap`: this is symmetric at a common point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedLor

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {F f : ℝ → ℂ} {t v : ℝ}

/-- Near `t` the line `F` is in the closure of a connected set off the line `f`. -/
def Half (F f : ℝ → ℂ) (t : ℝ) : Prop := ∃ O : Set ℂ, IsPreconnected O ∧ (∀ z ∈ O, z ∉ range f) ∧ ∀ᶠ s in 𝓝 t, F s ∈ closure O

theorem closed_emb (hf : ProperLine f) : IsClosedEmbedding f := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hf.cont hf.inj ?_
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩).isClosedMap
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hf.tendsto_norm_atBot, by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hf.tendsto_norm_atTop⟩

/-- Away from the time `v` the line is away from the point `f v`. -/
theorem away (hf : ProperLine f) {N : Set ℝ} (hN : N ∈ 𝓝 v) : (f '' (interior N)ᶜ)ᶜ ∈ 𝓝 (f v) :=
  ((closed_emb hf).isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds fun ⟨_, hu, e⟩ => hu (hf.inj e ▸ mem_interior_iff_mem_nhds.2 hN)

theorem side_of (hf : ProperLine f) {O : Set ℂ} (hO : IsPreconnected O) (h : ∀ z ∈ O, z ∉ range f) : O ⊆ upSet f ∨ O ⊆ downSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  exact hO.subset_or_subset hU hD hdis fun z hz => hcov ▸ h z hz

theorem not_up (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (downSet f)) : z ∉ upSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  exact fun h1 => (hdis.closure_right hU).le_bot ⟨h1, h⟩

theorem not_down (hf : ProperLine f) {z : ℂ} (h : z ∈ closure (upSet f)) : z ∉ downSet f := by
  obtain ⟨hU, hD, hdis, hcov, -⟩ := hf.sides
  exact fun h1 => (hdis.closure_left hD).le_bot ⟨h, h1⟩

theorem Half.side (h : Half F f t) (hf : ProperLine f) : (∀ᶠ s in 𝓝 t, F s ∉ upSet f) ∨ ∀ᶠ s in 𝓝 t, F s ∉ downSet f := by
  obtain ⟨O, h1, h2, h3⟩ := h
  rcases side_of hf h1 h2 with h4 | h4
  · exact Or.inr (h3.mono fun s hs => not_down hf (closure_mono h4 hs))
  · exact Or.inl (h3.mono fun s hs => not_up hf (closure_mono h4 hs))

/-- A half disc at a real point. -/
theorem half_disc {x : ℂ} (hx : x.im = 0) {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) (hσ : σ ≠ 0) :
    x ∈ closure (ball x ρ ∩ {z | 0 < σ * z.im}) := by
  have h1 : x ∈ closure {z : ℂ | 0 < σ * z.im} := by
    refine mem_closure_of_tendsto (f := fun ε : ℝ => x + ((ε * σ : ℝ) : ℂ) * Complex.I) (b := 𝓝[>] (0:ℝ)) ?_ ?_
    · have h2 : Continuous fun ε : ℝ => x + ((ε * σ : ℝ) : ℂ) * Complex.I := by fun_prop
      have := h2.tendsto 0
      simp only [zero_mul, Complex.ofReal_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      show 0 < σ * (x + ((ε * σ : ℝ) : ℂ) * Complex.I).im
      have e : (x + ((ε * σ : ℝ) : ℂ) * Complex.I).im = ε * σ := by
        rw [Complex.add_im, hx, Complex.im_ofReal_mul, Complex.I_im]; ring
      rw [e]
      have := mul_pos hε (mul_self_pos.2 hσ)
      linarith
  have := isOpen_ball.inter_closure (s := ball x ρ) (t := {z : ℂ | 0 < σ * z.im}) ⟨mem_ball_self hρ, h1⟩
  exact this

/-- **Touching is symmetric.** If `f` is near `v` on one closed side of `F`, then `F` is near `t` on one closed side of `f`. -/
theorem Half.swap (h : Half f F v) (hF : ProperLine F) (hf : ProperLine f) (e : F t = f v) : Half F f t := by
  obtain ⟨G, hG⟩ := exists_global hF
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ s in 𝓝 v, ¬ 0 < σ * (G.F (f s)).im := by
    rcases h.side hF with h | h
    · exact ⟨1, one_ne_zero, h.mono fun s hs h1 => hs ((hG.up _).1 (by linarith))⟩
    · exact ⟨-1, by norm_num, h.mono fun s hs h1 => hs ((hG.down _).1 (by linarith))⟩
  have h1 := away hf hs
  have h2 : G.F.symm ⁻¹' (f '' (interior {s | ¬ 0 < σ * (G.F (f s)).im})ᶜ)ᶜ ∈ 𝓝 (G.F (F t)) :=
    G.F.symm.continuous.continuousAt.preimage_mem_nhds (by rw [G.F.symm_apply_apply, e]; exact h1)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 h2
  set B : Set ℂ := ball (G.F (F t)) ρ ∩ {z | 0 < σ * z.im} with hB
  have hBc : Convex ℝ B := (convex_ball _ _).inter (by
    have := (convex_Ioi (0:ℝ)).linear_preimage (σ • Complex.imLm)
    exact this)
  refine ⟨G.F.symm '' B, hBc.isPreconnected.image _ G.F.symm.continuous.continuousOn, ?_, ?_⟩
  · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩ ⟨s, hs'⟩
    by_cases h3 : s ∈ interior {s | ¬ 0 < σ * (G.F (f s)).im}
    · refine interior_subset h3 ?_
      rw [hs', G.F.apply_symm_apply]; exact hz2
    · exact hball hz1 ⟨s, h3, hs'⟩
  · have h4 : ∀ᶠ s in 𝓝 t, G.F (F s) ∈ ball (G.F (F t)) ρ :=
      (G.F.continuous.comp hF.cont).continuousAt.eventually_mem (ball_mem_nhds _ hρ)
    filter_upwards [h4] with s hs
    have h5 : G.F (F s) ∈ closure B := by
      obtain ⟨ρ', hρ', hb⟩ := Metric.isOpen_iff.1 isOpen_ball _ hs
      exact closure_mono (inter_subset_inter_left _ hb) (half_disc (hG.real s) hρ' σ hσ)
    have h6 := image_closure_subset_closure_image G.F.symm.continuous ⟨_, h5, rfl⟩
    rwa [G.F.symm_apply_apply] at h6

/-- **The path stays on one side.** If the line `F` is locally on one side of `f` before the time `T`, and is off `f` at a dense set of times, then it stays on one side. -/
theorem one_side (hf : ProperLine f) {T : ℝ} (h : ∀ t < T, Half F f t) (hd : ∀ a b, a < b → b ≤ T → ∃ s ∈ Ioo a b, F s ∉ range f) :
    (∀ t < T, F t ∉ upSet f) ∨ ∀ t < T, F t ∉ downSet f := by
  have ho : ∀ S : Set ℂ, IsOpen {t | ∀ᶠ s in 𝓝 t, F s ∉ S} := fun S => isOpen_iff_mem_nhds.2 fun t ht => ht.eventually_nhds
  have hdis : ∀ t < T, ¬ ((∀ᶠ s in 𝓝 t, F s ∉ upSet f) ∧ ∀ᶠ s in 𝓝 t, F s ∉ downSet f) := fun t ht ⟨h1, h2⟩ => by
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h1.and h2)
    obtain ⟨s, hs, hoff⟩ := hd t (min b T) (lt_min hab.2 ht) (min_le_right _ _)
    have h3 := hsub ⟨hab.1.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩
    obtain ⟨-, -, -, hcov, -⟩ := hf.sides
    rcases (hcov ▸ hoff : F s ∈ upSet f ∪ downSet f) with h4 | h4
    · exact h3.1 h4
    · exact h3.2 h4
  have key := isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_Iio (a := T)) _ _ (ho (upSet f)) (ho (downSet f))
    (fun t ht => (h t ht).side hf) (by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h1 => hdis t h1.1 h1.2)
  rcases key with h1 | h1
  · exact Or.inl fun t ht => (h1 ht).self_of_nhds
  · exact Or.inr fun t ht => (h1 ht).self_of_nhds

end IGBlueprint.Lib.N79_1FedLor
