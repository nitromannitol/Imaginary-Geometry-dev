import IGBlueprint.Lib.N30_1ArcSphereChart

/-! 27.5 banks: the side of an arc which runs to an outer tip is outer. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N27_5

open InteractingSLE.Foundations.ThetaCurve

/-- A thin neighbourhood of the segment from `0` to `1` without the real
points of `[-1,1]` is connected: it goes around the tip `1`. -/
theorem isPreconnected_slit {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    IsPreconnected (thickening ε (Complex.ofReal '' Icc 0 1) \ Complex.ofReal '' Icc (-1) 1) := by
  set S : Set ℂ := Complex.ofReal '' Icc 0 1 with hS
  have hSc : Convex ℝ S := (convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  have hNc : Convex ℝ (thickening ε S) := hSc.thickening ε
  set U : Set ℂ := thickening ε S ∩ {z | 0 < z.im} with hU
  set L : Set ℂ := thickening ε S ∩ {z | z.im < 0} with hL
  set T : Set ℂ := thickening ε S ∩ {z | 1 < z.re} with hT
  have hUc : Convex ℝ U := hNc.inter (convex_halfSpace_im_gt 0)
  have hLc : Convex ℝ L := hNc.inter (convex_halfSpace_im_lt 0)
  have hTc : Convex ℝ T := hNc.inter (convex_halfSpace_re_gt 1)
  have h1S : ((1 : ℝ) : ℂ) ∈ S := mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩
  have htip : ∀ y : ℝ, |y| < ε / 4 → (⟨1 + ε / 2, y⟩ : ℂ) ∈ thickening ε S := by
    intro y hy
    refine mem_thickening_iff.2 ⟨_, h1S, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [show (1 + ε / 2 - 1 : ℝ) = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hUT : (U ∩ T).Nonempty := by
    refine ⟨⟨1 + ε / 2, ε / 8⟩, ⟨htip _ ?_, ?_⟩, htip _ ?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · change (0 : ℝ) < ε / 8; linarith
    · rw [abs_of_pos (by linarith)]; linarith
    · change (1 : ℝ) < 1 + ε / 2; linarith
  have hLT : (L ∩ T).Nonempty := by
    refine ⟨⟨1 + ε / 2, -(ε / 8)⟩, ⟨htip _ ?_, ?_⟩, htip _ ?_, ?_⟩
    · rw [abs_neg, abs_of_pos (by linarith)]; linarith
    · change -(ε / 8) < (0 : ℝ); linarith
    · rw [abs_neg, abs_of_pos (by linarith)]; linarith
    · change (1 : ℝ) < 1 + ε / 2; linarith
  have h : thickening ε S \ Complex.ofReal '' Icc (-1) 1 = (U ∪ T) ∪ L := by
    apply Subset.antisymm
    · rintro z ⟨hz, hzr⟩
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact Or.inr ⟨hz, h⟩
      · refine Or.inl (Or.inr ⟨hz, ?_⟩)
        have hzz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [h])
        obtain ⟨w, ⟨r, hr, rfl⟩, hd⟩ := mem_thickening_iff.1 hz
        rw [← hzz, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_lt] at hd
        by_contra hle
        exact hzr ⟨z.re, ⟨by linarith [hr.1], not_lt.1 hle⟩, hzz⟩
      · exact Or.inl (Or.inl ⟨hz, h⟩)
    · rintro z ((⟨hz, h⟩ | ⟨hz, h⟩) | ⟨hz, h⟩)
      · refine ⟨hz, ?_⟩
        rintro ⟨r, -, rfl⟩
        exact lt_irrefl (0 : ℝ) h
      · refine ⟨hz, ?_⟩
        rintro ⟨r, hr, rfl⟩
        exact absurd h (not_lt.2 hr.2)
      · refine ⟨hz, ?_⟩
        rintro ⟨r, -, rfl⟩
        exact lt_irrefl (0 : ℝ) h
  rw [h]
  have h1 : IsPreconnected (U ∪ T) := by
    obtain ⟨z, hzU, hzT⟩ := hUT
    exact IsPreconnected.union z hzU hzT hUc.isPreconnected hTc.isPreconnected
  obtain ⟨z, hzL, hzT⟩ := hLT
  exact IsPreconnected.union z (Or.inr hzT) hzL h1 hLc.isPreconnected

/-- The past is a closed set `R` together with an arc running to the tip. A
region which touches the arc at a point after which the arc avoids `R` lies in
an unbounded complementary component, if points near the tip do. -/
theorem arc_anchor_outer {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {R V : Set ℂ} (hR : IsClosed R) {z0 : ℝ}
    (hz0 : z0 ∈ Ioo (0 : ℝ) 1) (hfree : ∀ z ∈ Icc z0 1, w z ∉ R)
    (hV : IsPreconnected V) (hVK : V ⊆ (R ∪ w '' Icc 0 1)ᶜ) (hVp : w z0 ∈ closure V)
    {a : ℂ} (ha : a ∈ V)
    (htip : ∀ r > 0, ∃ z ∈ ball (w 1) r, z ∉ R ∪ w '' Icc 0 1 ∧
      ¬ Bornology.IsBounded (connectedComponentIn (R ∪ w '' Icc 0 1)ᶜ z)) :
    ¬ Bornology.IsBounded (connectedComponentIn (R ∪ w '' Icc 0 1)ᶜ a) := by
  set K : Set ℂ := R ∪ w '' Icc 0 1 with hK
  have hz0I : z0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz0
  have hpw : w z0 ∈ arcInt w := mem_image_of_mem _ hz0
  obtain ⟨F, hF0, hFarc⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi hpw
  have hclw : closure (arcInt w) = w '' Icc 0 1 := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono Ioo_subset_Icc_self)
        (isCompact_Icc.image_of_continuousOn hwc).isClosed
    · have h := ContinuousOn.image_closure (f := w) (s := Ioo (0 : ℝ) 1)
        (by rwa [closure_Ioo zero_ne_one])
      rwa [closure_Ioo zero_ne_one] at h
  have hclr : closure (Complex.ofReal '' Ioo (-1) 1) = Complex.ofReal '' Icc (-1) 1 := by
    have h := Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq (Ioo (-1 : ℝ) 1)
    rw [closure_Ioo (by norm_num)] at h
    exact h
  have hFcl : F '' (Complex.ofReal '' Icc (-1) 1) = w '' Icc 0 1 := by
    rw [← hclr, F.image_closure, hFarc, hclw]
  have h1m : w 1 ∈ w '' Icc 0 1 := mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
  rw [← hFcl] at h1m
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hFσ⟩ := h1m
  have hσ1 : σ = 1 ∨ σ = -1 := by
    rcases eq_or_lt_of_le hσ.1 with h | h
    · exact Or.inr h.symm
    rcases eq_or_lt_of_le hσ.2 with h' | h'
    · exact Or.inl h'
    have hm : w 1 ∈ arcInt w := by
      rw [← hFarc, ← hFσ]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨h, h'⟩)
    obtain ⟨z, hz, e⟩ := hm
    have := hwi (Ioo_subset_Icc_self hz) (right_mem_Icc.2 zero_le_one) e
    exact absurd this hz.2.ne
  have hσσ : (σ : ℂ) * σ = 1 := by
    rcases hσ1 with rfl | rfl <;> norm_num
  have hσ0 : (σ : ℂ) ≠ 0 := fun h => by
    rw [h, zero_mul] at hσσ
    exact zero_ne_one hσσ
  set G : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (σ : ℂ) hσ0).trans F with hG
  have hGa : ∀ z, G z = F (σ * z) := fun _ => rfl
  have hGsymm : ∀ z, G.symm z = σ * F.symm z := by
    intro z
    refine G.injective ?_
    rw [G.apply_symm_apply, hGa, ← mul_assoc, hσσ, one_mul, F.apply_symm_apply]
  have hflip : ∀ r ∈ Icc (-1 : ℝ) 1, σ * r ∈ Icc (-1 : ℝ) 1 := by
    intro r hr
    rcases hσ1 with rfl | rfl
    · rwa [one_mul]
    · exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hGcl : G '' (Complex.ofReal '' Icc (-1) 1) = w '' Icc 0 1 := by
    rw [← hFcl]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨_, mem_image_of_mem _ (hflip r hr), ?_⟩
      rw [hGa, Complex.ofReal_mul]
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨_, mem_image_of_mem _ (hflip r hr), ?_⟩
      rw [hGa, Complex.ofReal_mul, ← mul_assoc, hσσ, one_mul]
  have hG0 : G 0 = w z0 := by rw [hGa, mul_zero, hF0]
  have hG1 : G 1 = w 1 := by rw [hGa, mul_one, hFσ]
  -- the coordinate of the arc
  set g : ℝ → ℝ := fun z => (G.symm (w z)).re with hg
  have hgw : ∀ z ∈ Icc (0 : ℝ) 1, G (g z) = w z := by
    intro z hz
    have h : w z ∈ w '' Icc 0 1 := mem_image_of_mem _ hz
    rw [← hGcl] at h
    obtain ⟨_, ⟨r, -, rfl⟩, e⟩ := h
    have : g z = r := by
      simp only [hg]
      rw [← e, G.symm_apply_apply, Complex.ofReal_re]
    rw [this, e]
  have hg0 : g z0 = 0 := by
    have : G.symm (w z0) = 0 := by rw [← hG0, G.symm_apply_apply]
    simp only [hg, this, Complex.zero_re]
  have hg1 : g 1 = 1 := by
    have : G.symm (w 1) = 1 := by rw [← hG1, G.symm_apply_apply]
    simp only [hg, this, Complex.one_re]
  have hgc : ContinuousOn g (Icc z0 1) :=
    Complex.continuous_re.comp_continuousOn (G.symm.continuous.comp_continuousOn
      (hwc.mono (Icc_subset_Icc hz0.1.le le_rfl)))
  -- the neighbourhood
  set S : Set ℂ := Complex.ofReal '' Icc 0 1 with hS
  have hSc : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hSR : S ⊆ (G ⁻¹' R)ᶜ := by
    rintro _ ⟨r, hr, rfl⟩ h
    have hr' : r ∈ Icc (g z0) (g 1) := by rwa [hg0, hg1]
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc hz0.2.le hgc hr'
    have h' : G (g z) ∈ R := by rw [e]; exact h
    rw [hgw z ⟨hz0.1.le.trans hz.1, hz.2⟩] at h'
    exact hfree z hz h'
  obtain ⟨δ, hδ, hδR⟩ := hSc.exists_thickening_subset_open
    (hR.preimage G.continuous).isOpen_compl hSR
  set ε : ℝ := min δ (1 / 2) with hεdef
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set M : Set ℂ := thickening ε S \ Complex.ofReal '' Icc (-1) 1 with hM
  have hMK : G '' M ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (h | h)
    · exact hδR (thickening_mono (min_le_left _ _) S hz.1) h
    · rw [← hGcl] at h
      exact hz.2 (G.injective.mem_set_image.1 h)
  have hMc : IsPreconnected (G '' M) :=
    (isPreconnected_slit hε hε1).image _ G.continuous.continuousOn
  have hmemM : ∀ z, z ∉ K → G.symm z ∈ thickening ε S → z ∈ G '' M := by
    intro z hzK hzN
    refine ⟨G.symm z, ⟨hzN, fun h => hzK (Or.inr ?_)⟩, G.apply_symm_apply z⟩
    rw [← hGcl]
    exact ⟨_, h, G.apply_symm_apply z⟩
  have hnear : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 →
      G.symm ⁻¹' thickening ε S ∈ 𝓝 (G (r : ℂ)) := by
    intro r hr
    refine (isOpen_thickening.preimage G.symm.continuous).mem_nhds ?_
    rw [mem_preimage, G.symm_apply_apply]
    exact self_subset_thickening hε S (mem_image_of_mem _ hr)
  -- the region meets the neighbourhood
  have h0 := hnear 0 (left_mem_Icc.2 zero_le_one)
  rw [Complex.ofReal_zero, hG0] at h0
  obtain ⟨v, hvN, hvV⟩ := mem_closure_iff_nhds.1 hVp _ h0
  have hvM : v ∈ G '' M := hmemM v (hVK hvV) hvN
  -- so does a point near the tip
  have h1 := hnear 1 (right_mem_Icc.2 zero_le_one)
  rw [Complex.ofReal_one, hG1] at h1
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨z, hz, hzK, hzu⟩ := htip r hr
  have hzM : z ∈ G '' M := hmemM z hzK (hrs hz)
  have hconn : IsPreconnected (V ∪ G '' M) := IsPreconnected.union v hvV hvM hV hMc
  have hsub : V ∪ G '' M ⊆ connectedComponentIn Kᶜ a :=
    hconn.subset_connectedComponentIn (Or.inl ha) (union_subset hVK hMK)
  have heq := connectedComponentIn_eq (hsub (Or.inr hzM))
  rw [heq]
  exact hzu

end IGBlueprint.Lib.N27_5
