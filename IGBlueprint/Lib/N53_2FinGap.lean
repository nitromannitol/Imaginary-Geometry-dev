import IGBlueprint.Lib.N53_2FinEnd
import IGBlueprint.Lib.N29_5FinCross

/-!
# Node 53.2: the gap between two lines before a contact

`far_end`: at a contact of two lines (also at the common end at infinity), either there are contacts of the first line arbitrarily shortly before it,
or the gap has a cell which ends there, and then the cell gives an access to the contact, whose small connected sets have on their boundary all points
of both lines shortly before the contact.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk pk_injective unpk continuousOn_unpk lineArc lt Below Gap Cell loop)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open InteractingSLE.WangWu (jordanIn)

/-- A Jordan domain is locally connected at its boundary. -/
theorem jordan_loc {J : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve J) {q : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝[jordanIn J] q) :
    ∃ S ∈ 𝓝[jordanIn J] q, S ⊆ V ∩ jordanIn J ∧ IsPreconnected S := by
  obtain ⟨h, -, hb⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
  obtain ⟨V', h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
  have h3 : h ⁻¹' V' ∈ 𝓝 (h.symm q) := h.continuous.continuousAt.preimage_mem_nhds (by rw [h.apply_symm_apply]; exact h1)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhds_iff.1 h3
  refine ⟨h '' (ball (h.symm q) δ ∩ ball 0 1), ?_, ?_, (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ h.continuous.continuousOn)⟩
  · rw [image_inter h.injective, hb]
    refine Filter.inter_mem (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin
    have := h.isOpenMap.image_mem_nhds (ball_mem_nhds (h.symm q) hδ)
    rwa [h.apply_symm_apply] at this
  · rintro _ ⟨z, ⟨h5, h6⟩, rfl⟩
    have h7 : h z ∈ jordanIn J := hb ▸ mem_image_of_mem h h6
    exact ⟨h2 ⟨h4 h5, h7⟩, h7⟩

variable {f g : ℝ → ℂ} {σ₁ τ₁ : ℝ}

/-- The cell of the gap which ends at a contact. -/
theorem cell_before (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hσ : σ₁ ∈ Ioc (0 : ℝ) 1) (hτ : τ₁ ∈ Ioc (0 : ℝ) 1)
    (e : lineArc f σ₁ = lineArc g τ₁) (hno : ¬ ∃ᶠ σ in 𝓝[<] σ₁, lineArc f σ ∈ lineArc g '' Icc 0 1) :
    ∃ s₀ t₀, Cell f g s₀ σ₁ t₀ τ₁ := by
  rw [Filter.not_frequently] at hno
  obtain ⟨s, hs, h1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Filter.inter_mem hno (Ioo_mem_nhdsLT hσ.1))
  have hs' : s < σ₁ := hs
  have hmσ : max 0 s < σ₁ := max_lt hσ.1 hs'
  have hsσ : Icc 0 (max 0 s) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hmσ.le.trans hσ.2)
  have hK : IsCompact (Icc 0 (max 0 s) ∩ lineArc f ⁻¹' (lineArc g '' Icc 0 1)) :=
    isCompact_Icc.of_isClosed_subset (((N29_5Fin.lineArc_continuousOn hf).mono hsσ).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (N29_5Fin.lineArc_continuousOn hg)).isClosed) inter_subset_left
  have hσ' : σ₁ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  have hτ' : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  obtain ⟨s₀, ⟨h2, t₀, h3, h4⟩, h5⟩ := hK.exists_isGreatest
    ⟨0, ⟨le_rfl, le_max_left _ _⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]⟩
  have h6 : s₀ < σ₁ := h2.2.trans_lt hmσ
  refine ⟨s₀, t₀, h2.1, h6, hσ.2, h3.1, N29_5Fin.contact_lt hf hg hfg (hsσ h2) h3 hσ' hτ' h4.symm e h6, hτ.2, h4.symm, e, fun σ h7 t ht he => ?_⟩
  rcases le_or_gt σ (max 0 s) with h8 | h8
  · exact absurd (h5 ⟨⟨h2.1.trans h7.1.le, h8⟩, t, ht, he.symm⟩) (not_le.2 h7.1)
  · exact (h1 ⟨(le_max_right _ _).trans_lt h8, h7.2⟩).1 ⟨t, ht, he.symm⟩

/-- **The gap before a contact without earlier contacts nearby.** -/
theorem far_end (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) (hσ : σ₁ ∈ Ioc (0 : ℝ) 1) (hτ : τ₁ ∈ Ioc (0 : ℝ) 1)
    (e : lineArc f σ₁ = lineArc g τ₁) (hno : ¬ ∃ᶠ σ in 𝓝[<] σ₁, lineArc f σ ∈ lineArc g '' Icc 0 1) :
    ∃ (F : Filter ℂ) (C : Set ℂ), F.NeBot ∧ Tendsto pk F (𝓝 (lineArc f σ₁)) ∧ C ∈ F ∧ C ⊆ Gap f g ∧ IsPreconnected C ∧
      ∀ A ∈ F, ∃ S ∈ F, S ⊆ A ∧ IsPreconnected S ∧ (∀ᶠ σ in 𝓝[<] σ₁, f (lt σ) ∈ closure S) ∧ ∀ᶠ τ in 𝓝[<] τ₁, g (lt τ) ∈ closure S := by
  obtain ⟨s₀, t₀, c⟩ := cell_before hf hg hfg hσ hτ e hno
  set J := loop f g s₀ σ₁ t₀ τ₁ with hJd
  have hJ := c.jordan hf hg
  set q := lineArc f σ₁ with hq
  have hcl : ∀ p ∈ J, p ∈ closure (jordanIn J) := fun p hp => InteractingSLE.WangWu.mem_closure_jordanIn hJ hp
  have hqJ : q ∈ J := .inl ⟨σ₁, ⟨c.slt.le, le_rfl⟩, rfl⟩
  have hD : jordanIn J ⊆ range pk := by rw [N29_5Fin.range_pk]; exact c.inside_Diam
  have hne : (𝓝[jordanIn J] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl q hqJ)
  have hpc : ∀ {S : Set ℂ}, S ⊆ jordanIn J → IsPreconnected S → IsPreconnected (pk ⁻¹' S) := fun {S} h1 h2 => by
    have h3 : pk ⁻¹' S = unpk '' S := by
      ext z
      constructor
      · intro hz; exact ⟨pk z, hz, N29_5Fin.unpk_pk z⟩
      · rintro ⟨w, hw, rfl⟩
        show pk (unpk w) ∈ S
        rw [N29_5Fin.pk_unpk (c.inside_Diam (h1 hw))]; exact hw
    rw [h3]
    exact h2.image _ (continuousOn_unpk.mono (h1.trans c.inside_Diam))
  refine ⟨comap pk (𝓝[jordanIn J] q), pk ⁻¹' jordanIn J, ?_, ?_, ?_, ?_, hpc Subset.rfl ?_, ?_⟩
  · exact hne.comap_of_range_mem (Filter.mem_of_superset self_mem_nhdsWithin hD)
  · exact tendsto_comap.mono_right nhdsWithin_le_nhds
  · exact preimage_mem_comap self_mem_nhdsWithin
  · exact fun w hw => N29_5Fin.pk_image_iff.1 (c.inside_gap hf hg hfg hw)
  · obtain ⟨h, -, hb⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
    rw [← hb]; exact (convex_ball _ _).isPreconnected.image _ h.continuous.continuousOn
  · rintro A ⟨V, hV, hA⟩
    obtain ⟨S, h1, h2, h3⟩ := jordan_loc hJ hV
    have key : ∀ (k : ℝ → ℂ) (a x : ℝ), ProperLine k → 0 ≤ a → a < x → x ≤ 1 → lineArc k x = q → lineArc k '' Icc a x ⊆ J →
        ∀ᶠ y in 𝓝[<] x, k (lt y) ∈ closure (pk ⁻¹' S) := fun k a x hk h0 hax hx e hkJ => by
      obtain ⟨V', hV', hq', h4⟩ := mem_nhdsWithin.1 h1
      have h5 : ContinuousWithinAt (lineArc k) (Icc 0 1) x := N29_5Fin.lineArc_continuousOn hk x ⟨h0.trans hax.le, hx⟩
      have h6 : 𝓝[<] x ≤ 𝓝[Icc 0 1] x := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT (h0.trans_lt hax)]
        exact nhdsWithin_mono _ fun y hy => ⟨hy.1.le, hy.2.le.trans hx⟩
      filter_upwards [h6 (h5 (hV'.mem_nhds (by rw [e]; exact hq'))), Ioo_mem_nhdsLT hax] with y h7 h8
      have h9 : lineArc k y ∈ closure S := mem_cl_of (mem_nhdsWithin.2 ⟨V', hV', h7, h4⟩) (hcl _ (hkJ ⟨y, ⟨h8.1.le, h8.2.le⟩, rfl⟩))
      rw [N29_5Fin.lineArc_mid ⟨h0.trans_lt h8.1, h8.2.trans_le hx⟩] at h9
      exact N29_5Fin.isOpenMap_pk.preimage_closure_subset_closure_preimage h9
    refine ⟨pk ⁻¹' S, preimage_mem_comap h1, fun z hz => hA (h2 hz).1, hpc (fun z hz => (h2 hz).2) h3, ?_, ?_⟩
    · exact key f s₀ σ₁ hf c.s0 c.slt hσ.2 rfl subset_union_left
    · exact key g t₀ τ₁ hg c.t0 c.tlt hτ.2 e.symm subset_union_right

end IGBlueprint.Lib.N53_2Fin
