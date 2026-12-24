import IGBlueprint.Lib.N37_4FinTipLen
import IGBlueprint.Lib.N27_3FinNest

/-!
# Node 37.4: a countable family of charts which exhausts every chart

`exists_fam`: countably many charts `B` of the half plane with the base `(-1, 1)`, such that for each chart `g` on a larger ball and each
compact set `Q` in the half plane with the base there is a chart of the family whose image is contained in the image of a cap by `g`, and for
which one cap contains the image of `Q` by `g`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (CapChart hat kcap closure_kcap kcap_region hat_up S0)
open IGBlueprint.Lib.N27_3Fin (edgeS image_sub exists_gap edge_sub)

variable {g k : ℂ → ℂ} {δ : ℝ}

theorem hi_S0 {z : ℂ} (hz : z ∈ Hi) : z ∈ S0 1 := by
  rcases hz with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right
    have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1)
    rw [mem_ball_zero_iff, this, Complex.norm_real]; exact h2

theorem cap_hi {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (ha1 : a < 1) : closure (kcap h a) ⊆ Hi := by
  rw [closure_kcap hh ha]
  rintro z ⟨h1, h2⟩
  rcases h1.eq_or_lt with h3 | h3
  · right
    rw [← h3] at h2
    refine ⟨h3.symm, (abs_le_of_sq_le_sq (by nlinarith) ha.le).trans_lt ha1⟩
  · exact Or.inl h3

/-- Countably many charts are dense on a cap. -/
theorem exists_dense_cap {h : ℝ} (hh : 0 < h) : ∃ 𝒞 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝒞.Countable ∧ (∀ c ∈ 𝒞, ∃ δ, 1 < δ ∧ CapChart c.1 δ c.2) ∧
    ∀ g k δ, CapChart g δ k → 1 < δ → ∀ ε > 0, ∃ c ∈ 𝒞, ∀ z ∈ closure (kcap h 1), dist (hat c.1 c.2 z) (hat g k z) < ε := by
  set K := closure (kcap h 1) with hK
  have hR := kcap_region hh one_pos
  have : CompactSpace K := isCompact_iff_compactSpace.1 hR.cpt
  let R : Set C(K, ℂ) := {f | ∃ c : (ℂ → ℂ) × (ℂ → ℂ), (∃ δ, 1 < δ ∧ CapChart c.1 δ c.2) ∧ ∀ z : K, f z = hat c.1 c.2 z}
  obtain ⟨t, htc, htd⟩ := TopologicalSpace.exists_countable_dense R
  choose ch hch using fun f : R => f.2
  refine ⟨ch '' t, htc.image ch, ?_, fun g k δ h hδ ε hε => ?_⟩
  · rintro - ⟨f, -, rfl⟩; exact (hch f).1
  · have hcont : Continuous fun z : K => hat g k z := continuousOn_iff_continuous_domRestrict.1 (h.contOn hR (by linarith) hδ)
    let f₀ : R := ⟨⟨fun z : K => hat g k z, hcont⟩, (g, k), ⟨δ, hδ, h⟩, fun z => rfl⟩
    obtain ⟨f, hf, hft⟩ := Metric.dense_iff.1 htd f₀ ε hε
    refine ⟨ch f, mem_image_of_mem _ hft, fun z hz => ?_⟩
    have h3 : dist (f : C(K, ℂ)) f₀ < ε := hf
    have h4 := (ContinuousMap.dist_lt_iff hε).1 h3 ⟨z, hz⟩
    rwa [(hch f).2 ⟨z, hz⟩] at h4

theorem lens_comp {t : ℝ} (h : CapChart g δ k) (hδ : 1 < δ) (h0 : 0 < t) (h1 : t ≤ 1) :
    CapChart (g ∘ lens t) 1 (k ∘ lens t) ∧ ∀ z ∈ Hi, hat (g ∘ lens t) (k ∘ lens t) z = hat g k (lens t z) := by
  have hm : MapsTo (lens t) (ball 0 1) (ball 0 δ) := (lens_ball h0 h1).mono_right (ball_subset_ball hδ.le)
  refine ⟨h.comp (lens_chart h0 h1) hm, fun z hz => ?_⟩
  rw [h.hat_comp (lens_chart h0 h1) hm (hi_S0 hz)]
  congr 1
  unfold hat; split_ifs <;> rfl

/-- **The countable family.** -/
theorem exists_fam : ∃ 𝓑 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝓑.Countable ∧ (∀ c ∈ 𝓑, CapChart c.1 1 c.2) ∧
    ∀ g k δ, CapChart g δ k → 1 < δ → ∀ b ∈ Ioo 1 δ, ∀ Q, IsCompact Q → Q ⊆ Hi → ∃ c ∈ 𝓑, ∃ h a : ℚ, 0 < h ∧ 0 < a ∧ a < 1 ∧
      hat g k '' Q ⊆ hat c.1 c.2 '' (closure (kcap h a) \ edgeS h a) ∧
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ z ∈ Hi, hat c.1 c.2 z ∈ hat g k '' closure (kcap h₁ b) := by
  have H : ∀ t : ℚ, ∃ 𝒞 : Set ((ℂ → ℂ) × (ℂ → ℂ)), 𝒞.Countable ∧ (1 / 2 < (t : ℝ) → (t : ℝ) < 1 →
      (∀ c ∈ 𝒞, ∃ δ, 1 < δ ∧ CapChart c.1 δ c.2) ∧
      ∀ g k δ, CapChart g δ k → 1 < δ → ∀ ε > 0, ∃ c ∈ 𝒞, ∀ z ∈ closure (kcap (lh t) 1), dist (hat c.1 c.2 z) (hat g k z) < ε) := fun t => by
    by_cases ht : 1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1
    · obtain ⟨𝒞, h1, h2⟩ := exists_dense_cap (lh_pos ht.1 ht.2)
      exact ⟨𝒞, h1, fun _ _ => h2⟩
    · exact ⟨∅, countable_empty, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose 𝒞 hc hp using H
  refine ⟨⋃ t : ℚ, ⋃ _ : 1 / 2 < (t : ℝ) ∧ (t : ℝ) < 1, (fun c => (c.1 ∘ lens t, c.2 ∘ lens t)) '' 𝒞 t,
    countable_iUnion fun t => countable_iUnion fun _ => (hc t).image _, ?_, ?_⟩
  · intro c hcm
    simp only [mem_iUnion, mem_image] at hcm
    obtain ⟨t, ht, c', hc', rfl⟩ := hcm
    obtain ⟨δ, hδ, h⟩ := (hp t ht.1 ht.2).1 c' hc'
    exact (lens_comp h hδ (by linarith [ht.1]) ht.2.le).1
  intro g k δ hg hδ b hb Q hQ hQi
  obtain ⟨t, ht1, ht2, Q', hQ', hQi', hQQ⟩ := exists_lens hQ hQi
  have ht0 : 0 < (t : ℝ) := by linarith
  obtain ⟨C₀, hC₀⟩ := lens_comp hg hδ ht0 ht2.le
  have hlh := lh_pos ht1 ht2
  -- the caps
  obtain ⟨a₀, h00, h01, ha₀⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧ ∀ z ∈ Q', z.im = 0 → |z.re| < a₀ := by
    have hK : IsCompact (Q' ∩ {z : ℂ | z.im = 0}) := hQ'.inter_right (isClosed_eq Complex.continuous_im continuous_const)
    rcases (Q' ∩ {z : ℂ | z.im = 0}).eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun z hz hz0 => absurd (show z ∈ Q' ∩ {z : ℂ | z.im = 0} from ⟨hz, hz0⟩) (by rw [he]; exact notMem_empty z)⟩
    · obtain ⟨w, hw, hm⟩ := hK.exists_isMaxOn hne (f := fun z : ℂ => |z.re|) (by fun_prop)
      have hw1 : |w.re| < 1 := by
        rcases hQi' hw.1 with h | h
        · exact absurd hw.2 h.ne'
        · exact h.2
      obtain ⟨a₀, h1, h2⟩ := exists_between (max_lt hw1 one_pos)
      exact ⟨a₀, (le_max_right _ _).trans_lt h1, h2, fun z hz hz0 => (hm ⟨hz, hz0⟩).trans_lt ((le_max_left _ _).trans_lt h1)⟩
  have hQn : ∀ z ∈ Q', 0 ≤ z.im := fun z hz => by rcases hQi' hz with h | h; exacts [h.le, h.1.ge]
  obtain ⟨h, hh, hcap⟩ := IGBlueprint.Lib.N28_2P5.exists_height hQ' hQn h00 ha₀
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨a₁, h11, h12⟩ := exists_rat_btwn h01
  have ha₁ : (0 : ℝ) < a₁ := h00.trans h11
  -- the gaps
  obtain ⟨m₁, hm₁, g₁⟩ := exists_gap hg (a := lh t) (a' := lh t) (d := 1) (d' := b) hlh one_pos le_rfl hb.1 hb.2
  obtain ⟨m₂, hm₂, g₂⟩ := exists_gap C₀ (a := (h : ℝ)) (a' := (h : ℝ)) (d := a₀) (d' := a₁) hh' h00 le_rfl h11 h12
  obtain ⟨c, hcm, hcd⟩ := (hp t ht1 ht2).2 g k δ hg hδ _ (lt_min hm₁ hm₂)
  obtain ⟨δ', hδ', hc'⟩ := (hp t ht1 ht2).1 c hcm
  obtain ⟨C₁, hC₁⟩ := lens_comp hc' hδ' ht0 ht2.le
  refine ⟨(c.1 ∘ lens t, c.2 ∘ lens t), ?_, h, a₁, hh, by exact_mod_cast ha₁, by exact_mod_cast h12, ?_, lh t, hlh, fun z hz => ?_⟩
  · simp only [mem_iUnion, mem_image]
    exact ⟨t, ⟨ht1, ht2⟩, c, hcm, rfl⟩
  · have h1 := image_sub C₀ C₁ hh' h00 h01 hh' ha₁ h12 fun z hz w hw he => by
      have hwi : w ∈ Hi := cap_hi hh' ha₁ h12 (edge_sub hh' ha₁ hw)
      have h2 := g₂ z hz w hw
      rw [he, hC₀ w hwi, hC₁ w hwi] at h2
      exact absurd ((hcd _ (lens_cap ht1 ht2 hwi)).trans_le (min_le_right _ _)) (not_lt.2 h2)
    rintro - ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hQQ hz
    rw [← hC₀ q (hQi' hq)]
    exact h1 (mem_image_of_mem _ (hcap q hq).1)
  · have h1 := image_sub hc' hg hlh one_pos hδ' hlh (one_pos.trans hb.1) hb.2 fun z hz w hw he => by
      have h2 := g₁ z hz w hw
      rw [← he, dist_comm] at h2
      exact absurd ((hcd z hz).trans_le (min_le_left _ _)) (not_lt.2 h2)
    show hat (c.1 ∘ lens t) (c.2 ∘ lens t) z ∈ _
    rw [hC₁ z hz]
    exact image_mono sdiff_subset (h1 (mem_image_of_mem _ (lens_cap ht1 ht2 hz)))

end IGBlueprint.Lib.N37_4Fin
