import IGBlueprint.Lib.N14_1FinTrcCorSep

/-!
# Node 11.4, the room lemma: a simple way out from the end of an arc

`tail`: `γ` is a simple arc from `0` to `ζ`, straight near `ζ`; `G` is an open set which contains the ray `t ζ`, `t ≥ 1`,
and contains all of `γ` after each of its visits to this ray. Then there is a simple arc in `G` from `ζ` to a point of the ray,
which meets `γ` only at `ζ` and the rest of the ray only at its end (Janiszewski).
`straighten`: the end of a simple arc may be replaced by a short segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib.N14_1FinTrcCor (JArc jarc_seg arc_join piece_not_sep)

variable {γ : ℝ → ℂ} {G : Set ℂ} {ζ : ℂ}

/-- Near the end of the arc, and on a connected set `Y` attached to the arc at `γ u₂`, the plane cut along the arc is connected
inside `G`. -/
theorem side (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hG : IsOpen G) {u₂ : ℝ} (h0 : 0 < u₂) (h1 : u₂ ≤ 1)
    (hs : ∀ v ∈ Icc u₂ 1, γ v ∈ G) {Y : Set ℂ} (hY : IsPreconnected Y) (hYG : Y ⊆ G) (hYu : γ u₂ ∈ Y)
    (hYd : ∀ u ∈ Ico 0 u₂, γ u ∉ Y) :
    ∃ r > 0, ball (γ 1) r ⊆ G ∧ ∀ p ∈ ball (γ 1) r, p ∉ γ '' Icc 0 1 → ∀ q ∈ Y, q ∉ γ '' Icc 0 1 →
      q ∈ connectedComponentIn (G \ γ '' Icc 0 1) p := by
  -- a little before `u₂`
  obtain ⟨v, hv0, hvu, hvG⟩ : ∃ v, 0 ≤ v ∧ v < u₂ ∧ ∀ u ∈ Icc v 1, γ u ∈ G := by
    have h2 := hc u₂ ⟨h0.le, h1⟩ (hG.mem_nhds (hs u₂ ⟨le_rfl, h1⟩))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
    refine ⟨max 0 (u₂ - ε / 2), le_max_left _ _, max_lt h0 (by linarith), fun u hu => ?_⟩
    rcases le_or_gt u₂ u with h3 | h3
    · exact hs u ⟨h3, hu.2⟩
    · have h4 : u₂ - ε / 2 ≤ u := (le_max_right _ _).trans hu.1
      refine hb ⟨?_, (le_max_left _ _).trans hu.1, hu.2⟩
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hv1 : v < 1 := hvu.trans_le h1
  have hKc : IsCompact (γ '' Icc 0 v) := isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl hv1.le))
  set O := G \ γ '' Icc 0 v with hO
  have hOo : IsOpen O := hG.sdiff hKc.isClosed
  have hoff : ∀ u ∈ Ioc v 1, γ u ∈ O := fun u hu => ⟨hvG u ⟨hu.1.le, hu.2⟩, by
    rintro ⟨w, hw, e⟩
    have := hi ⟨hw.1, hw.2.trans hv1.le⟩ ⟨hv0.trans hu.1.le, hu.2⟩ e
    linarith [hw.2, hu.1]⟩
  set V := connectedComponentIn O (γ u₂) with hV
  have hVo : IsOpen V := hOo.connectedComponentIn
  have hu₂O : γ u₂ ∈ O := hoff u₂ ⟨hvu, h1⟩
  have hu₂V : γ u₂ ∈ V := mem_connectedComponentIn hu₂O
  have hVO : V ⊆ O := connectedComponentIn_subset _ _
  have hrest : γ '' Ioc v 1 ⊆ V := by
    refine ((isPreconnected_Ioc).image _ (hc.mono fun u hu => ⟨hv0.trans hu.1.le, hu.2⟩)).subset_connectedComponentIn
      ⟨u₂, ⟨hvu, h1⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; exact hoff u hu
  have hYV : Y ⊆ V := hY.subset_connectedComponentIn hYu fun y hy => ⟨hYG hy, by
    rintro ⟨w, hw, rfl⟩; exact hYd w ⟨hw.1, hw.2.trans_lt hvu⟩ hy⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hVo (γ 1) (hrest ⟨1, ⟨hv1, le_rfl⟩, rfl⟩)
  refine ⟨r, hr, fun x hx => (hVO (hb hx)).1, fun p hp hpn q hq hqn => ?_⟩
  have key := Lib.N37_4Fin.sep (U := univ) (X := γ '' Icc 0 1) (Z := Vᶜ) (z := p) (w := q)
    (isCompact_Icc.image_of_continuousOn hc) (subset_univ _) (by rw [compl_univ, empty_union]; exact hVo.isClosed_compl) ?_
    (piece_not_sep hc hi le_rfl zero_lt_one le_rfl hpn hqn) ?_
  · refine connectedComponentIn_mono p ?_ key
    rintro x ⟨-, hx⟩
    rw [mem_union, not_or, notMem_compl_iff] at hx
    exact ⟨(hVO hx.2).1, hx.1⟩
  · have e : γ '' Icc 0 1 ∩ Vᶜ = γ '' Icc 0 v := by
      apply Subset.antisymm
      · rintro _ ⟨⟨u, hu, rfl⟩, h⟩
        refine ⟨u, ⟨hu.1, not_lt.1 fun k => h (hrest ⟨u, ⟨k, hu.2⟩, rfl⟩)⟩, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨⟨u, ⟨hu.1, hu.2.trans hv1.le⟩, rfl⟩, fun k => (hVO k).2 ⟨u, hu, rfl⟩⟩
    rw [e]
    exact isPreconnected_Icc.image _ (hc.mono (Icc_subset_Icc le_rfl hv1.le))
  · rw [sdiff_compl, univ_inter]
    have hp' := hb hp
    rw [(isPreconnected_connectedComponentIn : IsPreconnected V).connectedComponentIn hp']
    exact hYV hq

/-- **The way out.** -/
theorem tail (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hG : IsOpen G) (hζ : γ 1 = ζ) (hζ0 : ζ ≠ 0)
    (h0 : γ 0 = 0) (hray : ∀ t : ℝ, 1 ≤ t → t * ζ ∈ G)
    (hstay : ∀ u ∈ Icc (0:ℝ) 1, ∀ t : ℝ, 1 ≤ t → γ u = t * ζ → ∀ v ∈ Icc u 1, γ v ∈ G)
    {u₃ ρ : ℝ} {e : ℂ} (he : e ≠ 0) (hρ : 0 < ρ) (hlin : ∀ u ∈ Icc u₃ 1, γ u = ζ + ((1 - u : ℝ) : ℂ) * e)
    (hfar : ∀ u ∈ Icc (0:ℝ) 1, u < u₃ → ρ ≤ ‖γ u - ζ‖) :
    ∃ (T : ℝ) (A : Set ℂ), 1 < T ∧ JArc A ζ (T * ζ) ∧ A ⊆ G ∧ A ∩ γ '' Icc 0 1 ⊆ {ζ} ∧
      (∀ t : ℝ, T ≤ t → (t * ζ : ℂ) ∈ A → t = T) ∧ ∀ t : ℝ, T ≤ t → (t * ζ : ℂ) ∉ γ '' Icc 0 1 := by
  have hn0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hKc : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  -- the last visit to the ray
  have hS : IsCompact {t : ℝ | 1 ≤ t ∧ (t * ζ : ℂ) ∈ γ '' Icc 0 1} := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    refine (isCompact_Icc (a := (1:ℝ)) (b := R / ‖ζ‖)).of_isClosed_subset ?_ ?_
    · exact isClosed_Ici.inter (hKc.isClosed.preimage (by fun_prop))
    · rintro t ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h3 := hR h2
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
      exact (le_div_iff₀ hn0).2 h3
  obtain ⟨t₂, ⟨ht1, u₂, hu₂, hue⟩, hmax⟩ := hS.exists_isGreatest ⟨1, le_rfl, 1, ⟨zero_le_one, le_rfl⟩, by simpa using hζ⟩
  have hu0 : 0 < u₂ := lt_of_le_of_ne hu₂.1 fun h => by
    rw [← h, h0] at hue
    rcases mul_eq_zero.1 hue.symm with h | h
    · have := Complex.ofReal_eq_zero.1 h; linarith
    · exact hζ0 h
  have hinj : ∀ t t' : ℝ, (t * ζ : ℂ) = t' * ζ → t = t' := fun t t' h =>
    Complex.ofReal_injective (mul_right_cancel₀ hζ0 h)
  set Y : Set ℂ := (fun t : ℝ => (t * ζ : ℂ)) '' Ici t₂ with hYd
  obtain ⟨r, hr, hrG, hside⟩ := side hc hi hG hu0 hu₂.2 (hstay u₂ hu₂ t₂ ht1 hue) (Y := Y)
    ((convex_Ici t₂).isPreconnected.image _ (by fun_prop))
    (by rintro _ ⟨t, ht, rfl⟩; exact hray t (ht1.trans ht)) (hue ▸ ⟨t₂, mem_Ici.2 le_rfl, rfl⟩) (by
      rintro u hu ⟨t, ht, e1⟩
      have h1 : t = t₂ := le_antisymm (hmax ⟨ht1.trans ht, u, ⟨hu.1, hu.2.le.trans hu₂.2⟩, e1.symm⟩) ht
      have h2 : γ u = γ u₂ := by rw [hue, ← h1]; exact e1.symm
      exact hu.2.ne (hi ⟨hu.1, hu.2.le.trans hu₂.2⟩ hu₂ h2))
  have hrayoff : ∀ t : ℝ, t₂ < t → (t * ζ : ℂ) ∉ γ '' Icc 0 1 := fun t ht h => not_lt.2 (hmax ⟨ht1.trans ht.le, h⟩) ht
  rw [hζ] at hrG hside
  -- the short segment beyond the end of the arc
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he
  obtain ⟨s, hs, hsr, hsρ, hsζ⟩ : ∃ s : ℝ, 0 < s ∧ s * ‖e‖ < r ∧ s * ‖e‖ < ρ ∧ s * ‖e‖ < ‖ζ‖ := by
    refine ⟨min r (min ρ ‖ζ‖) / (2 * ‖e‖), by positivity, ?_, ?_, ?_⟩ <;>
    · have e1 : min r (min ρ ‖ζ‖) / (2 * ‖e‖) * ‖e‖ = min r (min ρ ‖ζ‖) / 2 := by field_simp
      have h1 : 0 < min r (min ρ ‖ζ‖) := by positivity
      rw [e1]
      first
        | exact (half_lt_self h1).trans_le (min_le_left _ _)
        | exact (half_lt_self h1).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        | exact (half_lt_self h1).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set q₀ : ℂ := ζ - (s : ℂ) * e with hq₀
  have hsegpt : ∀ x ∈ segment ℝ ζ q₀, ∃ a ∈ Icc (0:ℝ) s, x = ζ - (a : ℂ) * e := by
    intro x hx
    rw [segment_eq_image] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    refine ⟨θ * s, ⟨mul_nonneg hθ.1 hs.le, mul_le_of_le_one_left hs.le hθ.2⟩, ?_⟩
    simp only [real_smul, hq₀]; push_cast; ring
  have hsegn : ∀ a ∈ Icc (0:ℝ) s, ‖ζ - (a : ℂ) * e - ζ‖ ≤ s * ‖e‖ := fun a ha => by
    have : ζ - (a : ℂ) * e - ζ = -((a : ℂ) * e) := by ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
    exact mul_le_mul_of_nonneg_right ha.2 hen.le
  have hsegoff : ∀ a ∈ Ioc (0:ℝ) s, ζ - (a : ℂ) * e ∉ γ '' Icc 0 1 := by
    rintro a ha ⟨u, hu, hue'⟩
    rcases lt_or_ge u u₃ with h1 | h1
    · have h2 := hfar u hu h1
      rw [hue'] at h2
      linarith [hsegn a ⟨ha.1.le, ha.2⟩]
    · rw [hlin u ⟨h1, hu.2⟩] at hue'
      have h3 : (((1 - u + a : ℝ)) : ℂ) * e = 0 := by push_cast at hue' ⊢; linear_combination hue'
      rcases mul_eq_zero.1 h3 with h4 | h4
      · have := Complex.ofReal_eq_zero.1 h4; linarith [hu.2, ha.1]
      · exact he h4
  have hq₀off : q₀ ∉ γ '' Icc 0 1 := hsegoff s ⟨hs, le_rfl⟩
  have hq₀b : q₀ ∈ ball ζ r := by
    rw [mem_ball, dist_eq_norm]; exact (hsegn s ⟨hs.le, le_rfl⟩).trans_lt hsr
  have hp₃ := hside q₀ hq₀b hq₀off ((t₂ + 1 : ℝ) * ζ) ⟨t₂ + 1, by simp, rfl⟩ (hrayoff _ (by linarith))
  set D := connectedComponentIn (G \ γ '' Icc 0 1) q₀ with hD
  have hDo : IsOpen D := (hG.sdiff hKc.isClosed).connectedComponentIn
  have hDs : D ⊆ G \ γ '' Icc 0 1 := connectedComponentIn_subset _ _
  obtain ⟨A₀, hA₀, hJ₀⟩ := arc_join hDo isPreconnected_connectedComponentIn
    (mem_connectedComponentIn ⟨hrG hq₀b, hq₀off⟩) hp₃
  -- trimmed at the ray
  have hKR : IsClosed {x : ℂ | ∃ t : ℝ, t₂ + 1 ≤ t ∧ x = t * ζ} := by
    have e1 : {x : ℂ | ∃ t : ℝ, t₂ + 1 ≤ t ∧ x = t * ζ} = (fun x : ℂ => x / ζ) ⁻¹' ((fun t : ℝ => (t : ℂ)) '' Ici (t₂ + 1)) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by field_simp⟩
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by simp only at h; rw [h]; field_simp⟩
    rw [e1]
    exact (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici).preimage (by fun_prop)
  obtain ⟨z, ⟨T, hT, rfl⟩, A₁, hA₁, hJ₁, hI₁⟩ := hJ₀.first hKR ⟨t₂ + 1, le_rfl, rfl⟩
  -- trimmed at the segment
  obtain ⟨q₁, hq₁, A₂, hA₂, hJ₂, hI₂⟩ := hJ₁.symm.first (jarc_seg ζ q₀).compact.isClosed (right_mem_segment ℝ ζ q₀)
  have hA₂D : A₂ ⊆ D := hA₂.trans (hA₁.trans hA₀)
  have hsub : segment ℝ ζ q₁ ⊆ segment ℝ ζ q₀ := (convex_segment ζ q₀).segment_subset (left_mem_segment ℝ ζ q₀) hq₁
  refine ⟨T, segment ℝ ζ q₁ ∪ A₂, by linarith, (jarc_seg ζ q₁).union hJ₂.symm fun x hx => hI₂ ⟨hx.2, hsub hx.1⟩, ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨a, ha, rfl⟩ := hsegpt x (hsub hx)
      refine hrG ?_
      rw [mem_ball, dist_eq_norm]; exact (hsegn a ha).trans_lt hsr
    · exact (hDs (hA₂D hx)).1
  · rintro x ⟨hx | hx, hxγ⟩
    · obtain ⟨a, ha, rfl⟩ := hsegpt x (hsub hx)
      rcases ha.1.eq_or_lt with h | h
      · simp [← h]
      · exact absurd hxγ (hsegoff a ⟨h, ha.2⟩)
    · exact absurd hxγ (hDs (hA₂D hx)).2
  · rintro t ht (hx | hx)
    · obtain ⟨a, ha, h⟩ := hsegpt _ (hsub hx)
      have h1 := hsegn a ha
      rw [← h] at h1
      have h2 : (t * ζ : ℂ) - ζ = ((t - 1 : ℝ) : ℂ) * ζ := by push_cast; ring
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      nlinarith
    · exact hinj _ _ (hI₁ ⟨hA₂ hx, t, hT.trans ht, rfl⟩)
  · exact fun t ht => hrayoff t (by linarith)

/-- **A straight end.** After `v` and near `γ 1` the arc is replaced by a segment. -/
theorem straighten (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {v ρ₀ : ℝ} (hv0 : 0 ≤ v) (hv : v < 1) (hρ₀ : 0 < ρ₀) :
    ∃ (β : ℝ → ℂ) (u₃ ρ : ℝ) (e : ℂ), ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ v ≤ u₃ ∧ u₃ < 1 ∧ 0 < ρ ∧ e ≠ 0 ∧
      β 1 = γ 1 ∧ (∀ u ∈ Icc 0 u₃, β u = γ u) ∧ (∀ u ∈ Icc u₃ 1, β u = γ 1 + ((1 - u : ℝ) : ℂ) * e) ∧
      (∀ u ∈ Icc u₃ 1, ‖β u - γ 1‖ < ρ₀) ∧ ∀ u ∈ Icc (0:ℝ) 1, u < u₃ → ρ ≤ ‖β u - γ 1‖ := by
  have hKc : IsCompact (γ '' Icc 0 v) := isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc le_rfl hv.le))
  have hζn : γ 1 ∉ γ '' Icc 0 v := by
    rintro ⟨u, hu, h⟩
    have := hi ⟨hu.1, hu.2.trans hv.le⟩ ⟨zero_le_one, le_rfl⟩ h
    linarith [hu.2]
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl (γ 1) hζn
  set ρ := min r ρ₀ / 2 with hρd
  have hρ : 0 < ρ := by positivity
  have hρr : ρ < r := (half_lt_self (by positivity)).trans_le (min_le_left _ _)
  have hρρ : ρ < ρ₀ := (half_lt_self (by positivity)).trans_le (min_le_right _ _)
  have hd : ContinuousOn (fun u => ‖γ u - γ 1‖) (Icc 0 1) := (hc.sub continuousOn_const).norm
  have hS : IsCompact (Icc (0:ℝ) 1 ∩ (fun u => ‖γ u - γ 1‖) ⁻¹' Iic ρ) :=
    isCompact_Icc.of_isClosed_subset (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u₃, ⟨hu₃, hle⟩, hmin⟩ := hS.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hρ.le⟩
  have hbefore : ∀ u ∈ Icc (0:ℝ) 1, u < u₃ → ρ < ‖γ u - γ 1‖ := fun u hu h => not_le.1 fun k => not_lt.2 (hmin ⟨hu, k⟩) h
  have hvu : v < u₃ := by
    by_contra h
    have h2 := hb (show γ u₃ ∈ ball (γ 1) r by rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hle hρr)
    exact h2 ⟨u₃, ⟨hu₃.1, not_lt.1 h⟩, rfl⟩
  have hu30 : 0 < u₃ := hv0.trans_lt hvu
  have hge : ρ ≤ ‖γ u₃ - γ 1‖ := by
    have h1 : Tendsto (fun u => ‖γ u - γ 1‖) (𝓝[<] u₃) (𝓝 ‖γ u₃ - γ 1‖) := by
      refine (hd u₃ hu₃).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsLT hu30] with u hu using ⟨hu.1.le, hu.2.le.trans hu₃.2⟩
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hu30] with u hu using (hbefore u ⟨hu.1.le, hu.2.le.trans hu₃.2⟩ hu.2).le
  have heq : ‖γ u₃ - γ 1‖ = ρ := le_antisymm hle hge
  have hu31 : u₃ < 1 := lt_of_le_of_ne hu₃.2 fun h => by rw [h] at heq; simp at heq; linarith
  have h1u : (0:ℝ) < 1 - u₃ := by linarith
  set e : ℂ := (γ u₃ - γ 1) / ((1 - u₃ : ℝ) : ℂ) with hed
  have h1c : ((1 - u₃ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1u.ne'
  have hen : ‖e‖ = ρ / (1 - u₃) := by rw [hed, norm_div, heq, Complex.norm_real, Real.norm_of_nonneg h1u.le]
  have he : e ≠ 0 := norm_pos_iff.1 (by rw [hen]; positivity)
  set β : ℝ → ℂ := fun u => if u ≤ u₃ then γ u else γ 1 + ((1 - u : ℝ) : ℂ) * e with hβ
  have b1 : ∀ u ∈ Icc 0 u₃, β u = γ u := fun u hu => ite_eq_left hu.2
  have b2 : ∀ u ∈ Icc u₃ 1, β u = γ 1 + ((1 - u : ℝ) : ℂ) * e := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h
    · rw [b1 _ ⟨hu30.le, le_rfl⟩, hed, mul_div_cancel₀ _ h1c]; ring
    · exact ite_eq_right (not_le.2 h)
  have nrm : ∀ u ∈ Icc u₃ 1, ‖β u - γ 1‖ = (1 - u) * (ρ / (1 - u₃)) := fun u hu => by
    rw [b2 u hu, add_sub_cancel_left, norm_mul, hen, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]
  have nrmle : ∀ u ∈ Icc u₃ 1, ‖β u - γ 1‖ ≤ ρ := fun u hu => by
    rw [nrm u hu, ← mul_div_assoc, div_le_iff₀ h1u, mul_comm ρ]
    exact mul_le_mul_of_nonneg_right (by linarith [hu.1]) hρ.le
  have hU : Icc (0:ℝ) 1 = Icc 0 u₃ ∪ Icc u₃ 1 := (Icc_union_Icc_eq_Icc hu30.le hu31.le).symm
  refine ⟨β, u₃, ρ, e, ?_, ?_, hvu.le, hu31, hρ, he, ?_, b1, b2, fun u hu => (nrmle u hu).trans_lt hρρ, fun u hu h => ?_⟩
  · rw [hU]
    exact ((hc.mono (Icc_subset_Icc le_rfl hu31.le)).congr b1).union_of_isClosed
      ((by fun_prop : ContinuousOn (fun u : ℝ => γ 1 + ((1 - u : ℝ) : ℂ) * e) (Icc u₃ 1)).congr b2) isClosed_Icc isClosed_Icc
  · have cross : ∀ u ∈ Icc 0 u₃, ∀ w ∈ Icc u₃ 1, β u = β w → u = w := fun u hu w hw h => by
      by_contra hne
      have h2 := nrmle w hw
      rw [← h, b1 u hu] at h2
      rcases hu.2.eq_or_lt with h3 | h3
      · subst h3
        have h4 := nrm w hw
        rw [← h, b1 u hu, heq] at h4
        have h5 : (1 - w) * (ρ / (1 - u)) < (1 - u) * (ρ / (1 - u)) :=
          mul_lt_mul_of_pos_right (by linarith [lt_of_le_of_ne hw.1 hne]) (by positivity)
        rw [mul_div_cancel₀ _ h1u.ne'] at h5
        linarith
      · exact absurd h2 (not_le.2 (hbefore u ⟨hu.1, hu.2.trans hu31.le⟩ h3))
    intro u hu w hw h
    rw [hU] at hu hw
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · rw [b1 u hu, b1 w hw] at h
      exact hi ⟨hu.1, hu.2.trans hu31.le⟩ ⟨hw.1, hw.2.trans hu31.le⟩ h
    · exact cross u hu w hw h
    · exact (cross w hw u hu h.symm).symm
    · rw [b2 u hu, b2 w hw] at h
      have := Complex.ofReal_injective (mul_right_cancel₀ he (add_left_cancel h))
      linarith
  · rw [b2 1 ⟨hu31.le, le_rfl⟩]; simp
  · rw [b1 u ⟨hu.1, h.le⟩]; exact (hbefore u hu h).le

end IGBlueprint.R11w.Rom
