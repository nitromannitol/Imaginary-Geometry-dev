import IGBlueprint.Lib.N29_1W
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# 46.1: the order of two paths at their last exits from a vertical line

Let `l` be a proper line and `c` a path to the right end which misses `l`. For large `M`, the point where `c` leaves
the line `re = M` for the last time is above the one of `l` exactly when `c` is above `l`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N46_1

open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The last parameter, from `t0` on, at which `f` is on the line `re = M`. -/
def lastAt (f : ℝ → ℂ) (t0 M : ℝ) : ℝ := sSup {t | t0 ≤ t ∧ (f t).re = M}

theorem lastAt_spec {f : ℝ → ℂ} {t0 M : ℝ} (hf : ContinuousOn f (Ici t0))
    (htop : Tendsto (fun t => (f t).re) atTop atTop) (hM : (f t0).re ≤ M) :
    t0 ≤ lastAt f t0 M ∧ (f (lastAt f t0 M)).re = M ∧ ∀ t > lastAt f t0 M, M < (f t).re := by
  set S := {t | t0 ≤ t ∧ (f t).re = M} with hS
  have hre : ContinuousOn (fun t => (f t).re) (Ici t0) := Complex.continuous_re.comp_continuousOn hf
  have hhit : ∀ t ≥ t0, (f t).re ≤ M → ∃ t' ≥ t, t' ∈ S := by
    intro t ht hle
    obtain ⟨b, h1, h2⟩ := ((htop.eventually_gt_atTop M).and (eventually_ge_atTop t)).exists
    obtain ⟨t', h3, h4⟩ := intermediate_value_Icc h2
      (hre.mono fun x hx => ht.trans hx.1) ⟨hle, h1.le⟩
    exact ⟨t', h3.1, ht.trans h3.1, h4⟩
  have hbdd : BddAbove S := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 (htop.eventually_gt_atTop M)
    exact ⟨b, fun t ht => le_of_lt (not_le.1 fun h => absurd ht.2 (hb t h).ne')⟩
  have hclosed : IsClosed S := by
    have : S = Ici t0 ∩ (fun t => (f t).re) ⁻¹' {M} := rfl
    rw [this]
    exact hre.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hne : S.Nonempty := (hhit t0 le_rfl hM).imp fun _ h => h.2
  have hmem : lastAt f t0 M ∈ S := hclosed.csSup_mem hne hbdd
  refine ⟨hmem.1, hmem.2, fun t ht => not_le.1 fun hle => ?_⟩
  obtain ⟨t', h1, h2⟩ := hhit t (hmem.1.trans ht.le) hle
  exact absurd (le_csSup hbdd h2) (not_le.2 (ht.trans_le h1))

/-- A connected set off the line which meets the lower side lies in it. -/
theorem sub_downSet {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S)
    (hm : ∀ x ∈ S, x ∉ range f) {z : ℂ} (hz : z ∈ S) (hzd : z ∈ downSet f) : S ⊆ downSet f := by
  obtain ⟨huo, hdo, hd, hcov, -, -, -, -, -⟩ := hf.sides'
  refine hS.subset_left_of_subset_union hdo huo hd.symm (fun x hx => ?_) ⟨z, hz, hzd⟩
  rw [union_comm, hcov]
  exact hm x hx

theorem sub_upSet {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℂ} (hS : IsPreconnected S)
    (hm : ∀ x ∈ S, x ∉ range f) {z : ℂ} (hz : z ∈ S) (hzd : z ∈ upSet f) : S ⊆ upSet f := by
  obtain ⟨huo, hdo, hd, hcov, -, -, -, -, -⟩ := hf.sides'
  refine hS.subset_left_of_subset_union huo hdo hd (fun x hx => ?_) ⟨z, hz, hzd⟩
  rw [hcov]
  exact hm x hx

/-- Points far down are on the lower side. -/
theorem ev_low {f : ℝ → ℂ} (hf : ProperLine f) (x : ℝ) :
    ∀ᶠ y : ℝ in atBot, (x : ℂ) + (y : ℂ) * I ∈ downSet f := by
  obtain ⟨-, -, -, -, -, -, -, ⟨Y, hY⟩, -⟩ := hf.sides'
  obtain ⟨H, hH⟩ := hf.exists_im_bound (min x 0) (max x 0)
  filter_upwards [eventually_le_atBot Y, eventually_le_atBot (-H)] with y h1 h2
  have hseg := hf.segment_side (x := x) (h := y) (H := H) hH ((le_neg.2 h2).trans (neg_le_abs y))
  exact sub_downSet hf (convex_segment _ _).isPreconnected (fun v hv => hseg hv)
    (right_mem_segment ℝ _ _) (hY y h1) (left_mem_segment ℝ _ _)

theorem isProperMap_line {f : ℝ → ℂ} (hf : ProperLine f) : IsProperMap f := by
  refine isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, ?_⟩
  rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact]
  exact ⟨tendsto_norm_atTop_iff_cobounded.1 hf.tendsto_norm_atBot,
    tendsto_norm_atTop_iff_cobounded.1 hf.tendsto_norm_atTop⟩

/-- The set `F` in the chart `ζ ↦ ζ⁻¹ + w₀`, with the point at infinity. -/
private def inv (w₀ : ℂ) (F : Set ℂ) : Set ℂ := {ζ | ζ ≠ 0 → ζ⁻¹ + w₀ ∈ F}

private theorem compact_inv {w₀ : ℂ} {F : Set ℂ} (hF : IsClosed F) (hw : w₀ ∉ F) : IsCompact (inv w₀ F) := by
  have hc : IsClosed (inv w₀ F) := by
    rw [← isOpen_compl_iff]
    have e : (inv w₀ F)ᶜ = {0}ᶜ ∩ (fun ζ : ℂ => ζ⁻¹ + w₀) ⁻¹' Fᶜ := by
      ext ζ
      simp [inv]
    rw [e]
    exact (continuousOn_inv₀.add continuousOn_const).isOpen_inter_preimage isOpen_compl_singleton
      hF.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl w₀ hw
  refine Metric.isCompact_of_isClosed_isBounded hc (isBounded_closedBall (x := (0 : ℂ)) (r := δ⁻¹) |>.subset ?_)
  intro ζ hζ
  rw [mem_closedBall_zero_iff]
  by_contra h
  have h0 : ζ ≠ 0 := by
    rintro rfl
    exact h (by simpa using (inv_pos.2 hδ).le)
  refine hball ?_ (hζ h0)
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hδ (not_le.1 h)

theorem down_of_last {l c : ℝ → ℂ} (hl : ProperLine l) {t0 : ℝ} (hc : ContinuousOn c (Ici t0))
    (htop : Tendsto (fun t => (c t).re) atTop atTop) (hmiss : ∀ t ≥ t0, c t ∉ range l) :
    ∀ᶠ M in atTop, (c (lastAt c t0 M)).im < (l (lastAt l 0 M)).im → ∀ t ≥ t0, c t ∈ downSet l := by
  filter_upwards [eventually_ge_atTop (l 0).re, eventually_ge_atTop (c t0).re] with M h1 h2 hlt
  obtain ⟨hs0, hsre, hsaf⟩ := lastAt_spec hl.cont.continuousOn hl.hi h1
  obtain ⟨ht0, htre, htaf⟩ := lastAt_spec hc htop h2
  set s := lastAt l 0 M with hs
  set t := lastAt c t0 M with ht
  set P := l s with hP
  set Q := c t with hQ
  -- the tail of `l` from `P`, continued by a ray which goes down and left
  set G : ℝ → ℂ := fun τ => if 0 ≤ τ then l (s + τ) else P + (τ : ℂ) * (1 + I) with hGd
  have hGp : ∀ τ, 0 ≤ τ → G τ = l (s + τ) := fun τ h => if_pos h
  have hGn : ∀ τ, τ < 0 → G τ = P + (τ : ℂ) * (1 + I) := fun τ h => if_neg (not_le.2 h)
  have hrayre : ∀ τ : ℝ, (P + (τ : ℂ) * (1 + I)).re = M + τ := fun τ => by simp [hsre]
  have htail : ∀ τ, 0 < τ → M < (l (s + τ)).re := fun τ h => hsaf _ (by linarith)
  have htail' : ∀ τ, 0 ≤ τ → M ≤ (l (s + τ)).re := fun τ h => by
    rcases h.eq_or_lt with h | h
    · rw [← h, add_zero]; exact hsre.ge
    · exact (htail τ h).le
  have hG : ProperLine G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Continuous.if_le (hl.cont.comp (by fun_prop)) (by fun_prop) continuous_const continuous_id
        fun τ (h : (0 : ℝ) = τ) => by subst h; simp [hP]
    · intro a b hab
      rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · rw [hGp a ha, hGp b hb] at hab
        exact add_left_cancel (hl.inj hab)
      · rw [hGp a ha, hGn b hb] at hab
        have := congrArg Complex.re hab
        rw [hrayre] at this
        linarith [htail' a ha]
      · rw [hGn a ha, hGp b hb] at hab
        have := congrArg Complex.re hab
        rw [hrayre] at this
        linarith [htail' b hb]
      · rw [hGn a ha, hGn b hb] at hab
        have := congrArg Complex.re hab
        rw [hrayre, hrayre] at this
        linarith
    · refine (tendsto_atBot_add_const_left atBot M tendsto_id).congr' ?_
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with τ h
      simp only [Function.comp_apply, hGn τ h, hrayre, id_eq]
    · refine (hl.hi.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ h
      simp only [Function.comp_apply, hGp τ h, id_eq]
  -- `c` from `Q` on is below the new line
  have hQd : Q ∈ downSet G := by
    have hv : ∀ᶠ y : ℝ in atBot, y < Q.im ∧ (M : ℂ) + (y : ℂ) * I ∈ downSet G :=
      (eventually_lt_atBot _).and (ev_low hG M)
    obtain ⟨y, hy, hyd⟩ := hv.exists
    have hseg : ∀ v ∈ segment ℝ ((M : ℂ) + (y : ℂ) * I) Q, v ∉ range G := by
      rintro v ⟨a, b, ha, hb, hab, rfl⟩ ⟨τ, hτ⟩
      have hre : (a • ((M : ℂ) + (y : ℂ) * I) + b • Q).re = M := by
        simp [htre, ← add_mul, hab]
      have him : (a • ((M : ℂ) + (y : ℂ) * I) + b • Q).im = a * y + b * Q.im := by simp
      have hlt' : a * y + b * Q.im < P.im := by
        have : a * y + b * Q.im ≤ Q.im := by
          have e : b = 1 - a := by linarith
          have := mul_le_mul_of_nonneg_left hy.le ha
          rw [e]; linarith
        exact this.trans_lt hlt
      rcases le_or_gt 0 τ with h | h
      · rcases h.eq_or_lt with h' | h'
        · rw [hGp τ h, ← h', add_zero] at hτ
          rw [← hτ, ← hP] at him
          linarith
        · have := congrArg Complex.re hτ
          rw [hGp τ h, hre] at this
          linarith [htail τ h']
      · have := congrArg Complex.re hτ
        rw [hGn τ h, hrayre, hre] at this
        linarith
    exact sub_downSet hG (convex_segment _ _).isPreconnected hseg (left_mem_segment ℝ _ _) hyd
      (right_mem_segment ℝ _ _)
  have hcd : ∀ u ≥ t, c u ∈ downSet G := by
    have hmG : ∀ x ∈ c '' Ici t, x ∉ range G := by
      rintro x ⟨u, hu, rfl⟩ ⟨τ, hτ⟩
      rcases le_or_gt 0 τ with h | h
      · rw [hGp τ h] at hτ
        exact hmiss u (ht0.trans hu) ⟨_, hτ⟩
      · have h3 := congrArg Complex.re hτ
        rw [hGn τ h, hrayre] at h3
        rcases (mem_Ici.1 hu).eq_or_lt with h' | h'
        · rw [← h', htre] at h3; linarith
        · linarith [htaf u h']
    have hsub := sub_downSet hG (isPreconnected_Ici.image c (hc.mono (Ici_subset_Ici.2 ht0))) hmG
      (mem_image_of_mem c self_mem_Ici) hQd
    exact fun u hu => hsub (mem_image_of_mem c hu)
  -- far to the right, below the new line is below `l`
  have hKc : IsCompact {τ | τ ≤ s ∧ M ≤ (l τ).re} := by
    obtain ⟨b, hb⟩ := eventually_atBot.1 (hl.lo.eventually (eventually_lt_atBot M))
    refine (isCompact_Icc (a := b) (b := s)).of_isClosed_subset
      (isClosed_Iic.inter (isClosed_le continuous_const (Complex.continuous_re.comp hl.cont))) ?_
    intro τ hτ
    exact ⟨le_of_lt (not_le.1 fun h => absurd hτ.2 (not_le.2 (hb τ h))), hτ.1⟩
  obtain ⟨R0, hR0⟩ := hKc.bddAbove_image (Complex.continuous_re.comp hl.cont).continuousOn
  set R := max R0 (max M 0) + 1 with hR
  have hR1 : R0 < R := by rw [hR]; linarith [le_max_left R0 (max M 0)]
  have hR2 : M < R := by rw [hR]; linarith [le_max_right R0 (max M 0), le_max_left M 0]
  have hR3 : (0 : ℝ) < R := by rw [hR]; linarith [le_max_right R0 (max M 0), le_max_right M 0]
  have hhead : ∀ x : ℂ, R < x.re → x ∉ l '' Iic s := by
    rintro x hx ⟨τ, hτ, rfl⟩
    have := hR0 (mem_image_of_mem _ (show τ ∈ {τ | τ ≤ s ∧ M ≤ (l τ).re} from ⟨hτ, by linarith⟩))
    simp only [Function.comp_apply] at this
    linarith
  obtain ⟨u, hu1, hu2⟩ := ((htop.eventually_gt_atTop R).and (eventually_ge_atTop t)).exists
  set w := c u with hw
  have hwG : w ∈ downSet G := hcd u hu2
  obtain ⟨y, hyG, hyl⟩ := ((ev_low hG (R + 1)).and (ev_low hl (R + 1))).exists
  set z : ℂ := ((R + 1 : ℝ) : ℂ) + (y : ℂ) * I with hz
  have hzre : z.re = R + 1 := by simp [hz]
  obtain ⟨-, -, hdl, -, -, -, ⟨Y1, hY1⟩, -, -⟩ := hl.sides'
  obtain ⟨-, -, hdG, hcovG, -, hpcG, ⟨Y2, hY2⟩, -, -⟩ := hG.sides'
  set w₀ : ℂ := ((max Y1 Y2 : ℝ) : ℂ) * I with hw₀
  have h0l : w₀ ∈ upSet l := hY1 _ (le_max_left _ _)
  have h0G : w₀ ∈ upSet G := hY2 _ (le_max_right _ _)
  have h0re : w₀.re = 0 := by simp [hw₀]
  have hw₀l : w₀ ∉ range l := by
    obtain ⟨-, -, -, hcov, -⟩ := hl.sides'
    have : w₀ ∈ (range l)ᶜ := hcov ▸ Or.inl h0l
    exact this
  have hw₀G : w₀ ∉ range G := by
    have : w₀ ∈ (range G)ᶜ := hcovG ▸ Or.inl h0G
    exact this
  set ray : Set ℂ := {x | x.re ≤ M ∧ x.im - P.im = x.re - M} with hray
  have hraym : ∀ τ : ℝ, τ ≤ 0 → P + (τ : ℂ) * (1 + I) ∈ ray := fun τ h =>
    ⟨by rw [hrayre]; linarith, by rw [hrayre]; simp⟩
  have hrayeq : ray = (fun τ : ℝ => P + (τ : ℂ) * (1 + I)) '' Iic 0 := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · refine ⟨x.re - M, by simpa using hx.1, Complex.ext ?_ ?_⟩
      · rw [hrayre]; ring
      · have := hx.2
        simp
        linarith
    · rintro _ ⟨τ, hτ, rfl⟩
      exact hraym τ hτ
  have hrayG : ray ⊆ range G := by
    rw [hrayeq]
    rintro _ ⟨τ, hτ, rfl⟩
    rcases (mem_Iic.1 hτ).eq_or_lt with h | h
    · exact ⟨0, by rw [hGp 0 le_rfl, add_zero, h]; simp [hP]⟩
    · exact ⟨τ, hGn τ h⟩
  set B0 : Set ℂ := l '' Iic s ∪ ray with hB0
  have hrayc : IsClosed ray :=
    (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_eq (Complex.continuous_im.sub continuous_const) (Complex.continuous_re.sub continuous_const))
  have hB0c : IsClosed B0 := ((isProperMap_line hl).isClosedMap _ isClosed_Iic).union hrayc
  have hGc : IsClosed (range G) := (isProperMap_line hG).isClosedMap.isClosed_range
  have hw₀ray : w₀ ∉ ray := fun h => hw₀G (hrayG h)
  have hw₀B : w₀ ∉ B0 := by
    rintro (h | h)
    · exact hw₀l (image_subset_range _ _ h)
    · exact hw₀ray h
  set φ : ℂ → ℂ := fun x => (x - w₀)⁻¹ with hφ
  have hφc : ∀ S : Set ℂ, w₀ ∉ S → ContinuousOn φ S := fun S hS =>
    (continuousOn_id.sub continuousOn_const).inv₀ fun x hx => sub_ne_zero.2 fun h : x = w₀ => hS (h ▸ hx)
  have hφback : ∀ x : ℂ, (φ x)⁻¹ + w₀ = x := fun x => by simp [hφ]
  have hφ0 : ∀ x : ℂ, x ≠ w₀ → φ x ≠ 0 := fun x hx => inv_ne_zero (sub_ne_zero.2 hx)
  have hnotin : ∀ (F : Set ℂ) (x : ℂ), x ≠ w₀ → x ∉ F → φ x ∉ inv w₀ F := fun F x hx hxF h =>
    hxF (hφback x ▸ h (hφ0 x hx))
  have hAB : IsPreconnected (inv w₀ (range G) ∩ inv w₀ B0) := by
    have hint : range G ∩ B0 = ray := by
      refine Subset.antisymm ?_ fun x hx => ⟨hrayG hx, Or.inr hx⟩
      rintro x ⟨⟨τ, rfl⟩, h | h⟩
      · rcases le_or_gt 0 τ with h0 | h0
        · obtain ⟨v, hv, he⟩ := h
          rw [hGp τ h0] at he ⊢
          have e := hl.inj he
          have : τ = 0 := le_antisymm (by have := mem_Iic.1 hv; linarith) h0
          rw [this, add_zero, ← hP]
          simpa using hraym 0 le_rfl
        · rw [hGn τ h0]; exact hraym τ h0.le
      · exact h
    have e : inv w₀ (range G) ∩ inv w₀ B0 = insert 0 (φ '' ray) := by
      ext ζ
      constructor
      · intro h
        by_cases h0 : ζ = 0
        · exact Or.inl h0
        refine Or.inr ⟨ζ⁻¹ + w₀, hint ▸ ⟨h.1 h0, h.2 h0⟩, ?_⟩
        simp [hφ]
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
        · exact ⟨fun _ => by rw [hφback]; exact hrayG hx, fun _ => by rw [hφback]; exact Or.inr hx⟩
    rw [e]
    have hpc : IsPreconnected (φ '' ray) := by
      refine IsPreconnected.image ?_ φ (hφc _ hw₀ray)
      rw [hrayeq]
      exact isPreconnected_Iic.image _ (by fun_prop)
    refine hpc.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    have hlim : Tendsto (fun τ : ℝ => φ (P + (τ : ℂ) * (1 + I))) atBot (𝓝 0) := by
      refine tendsto_inv₀_cobounded.comp ?_
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun τ => ?_) (tendsto_atTop_add_const_right atBot (-M) tendsto_neg_atBot_atTop)
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, hrayre, h0re, sub_zero]
      exact le_trans (le_of_eq (by ring)) (neg_le_abs (M + τ))
    refine mem_closure_of_tendsto hlim ((eventually_le_atBot (0 : ℝ)).mono fun τ h => ?_)
    exact mem_image_of_mem φ (hraym τ h)
  have hwne : w ≠ w₀ := fun h => by rw [h, h0re] at hu1; linarith
  have hzne : z ≠ w₀ := fun h => by rw [h, h0re] at hzre; linarith
  have hwB : w ∉ B0 := by
    rintro (h | h)
    · exact hhead w hu1 h
    · exact absurd h.1 (by linarith)
  have hzB : z ∉ B0 := by
    rintro (h | h)
    · exact hhead z (by linarith) h
    · exact absurd h.1 (by linarith)
  have hwnG : w ∉ range G := by
    have : w ∈ (range G)ᶜ := hcovG ▸ Or.inr hwG
    exact this
  have hznG : z ∉ range G := by
    have : z ∈ (range G)ᶜ := hcovG ▸ Or.inr hyG
    exact this
  have h₁ : φ z ∈ connectedComponentIn (inv w₀ (range G))ᶜ (φ w) := by
    have h0 : w₀ ∉ downSet G := fun h => disjoint_left.1 hdG h0G h
    refine (hpcG.image φ (hφc _ h0)).subset_connectedComponentIn (mem_image_of_mem φ hwG) ?_
      (mem_image_of_mem φ hyG)
    rintro _ ⟨x, hx, rfl⟩
    refine hnotin _ x (fun h => h0 (h ▸ hx)) ?_
    have : x ∈ (range G)ᶜ := hcovG ▸ Or.inr hx
    exact this
  have h₂ : φ z ∈ connectedComponentIn (inv w₀ B0)ᶜ (φ w) := by
    have h0 : w₀ ∉ {x : ℂ | R < x.re} := fun h => by
      rw [mem_setOf_eq, h0re] at h; linarith
    have hpc : IsPreconnected {x : ℂ | R < x.re} := (convex_halfSpace_re_gt R).isPreconnected
    refine (hpc.image φ (hφc _ h0)).subset_connectedComponentIn
      (mem_image_of_mem φ (show w ∈ {x : ℂ | R < x.re} from hu1)) ?_
      (mem_image_of_mem φ (show z ∈ {x : ℂ | R < x.re} by rw [mem_setOf_eq, hzre]; linarith))
    rintro _ ⟨x, hx, rfl⟩
    refine hnotin _ x (fun h => h0 (h ▸ hx)) ?_
    rintro (h | h)
    · exact hhead x hx h
    · exact absurd h.1 (not_le.2 (hR2.trans hx))
  have hj := QuantumZipper.CA.Topo.janiszewski (compact_inv hGc hw₀G) (compact_inv hB0c hw₀B) hAB
    (not_or.2 ⟨hnotin _ w hwne hwnG, hnotin _ w hwne hwB⟩)
    (not_or.2 ⟨hnotin _ z hzne hznG, hnotin _ z hzne hzB⟩) h₁ h₂
  set C := connectedComponentIn (inv w₀ (range G) ∪ inv w₀ B0)ᶜ (φ w) with hC
  have hCsub : C ⊆ (inv w₀ (range G) ∪ inv w₀ B0)ᶜ := connectedComponentIn_subset _ _
  have hC0 : ∀ ζ ∈ C, ζ ≠ 0 := fun ζ hζ h => hCsub hζ (Or.inl fun h' => absurd h h')
  set ψ : ℂ → ℂ := fun ζ => ζ⁻¹ + w₀ with hψ
  have hψC : IsPreconnected (ψ '' C) :=
    isPreconnected_connectedComponentIn.image ψ
      ((continuousOn_inv₀.mono fun ζ hζ => hC0 ζ hζ).add continuousOn_const)
  have hmemw : φ w ∈ C := by
    refine mem_connectedComponentIn ?_
    exact not_or.2 ⟨hnotin _ w hwne hwnG, hnotin _ w hwne hwB⟩
  have hwψ : w ∈ ψ '' C := ⟨φ w, hmemw, hφback w⟩
  have hzψ : z ∈ ψ '' C := ⟨φ z, hj, hφback z⟩
  have hψm : ∀ x ∈ ψ '' C, x ∉ range l := by
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨v, hv⟩
    have hn := hCsub hζ
    rcases le_or_gt v s with h | h
    · exact hn (Or.inr fun _ => Or.inl ⟨v, h, hv⟩)
    · refine hn (Or.inl fun _ => ⟨v - s, ?_⟩)
      rw [hGp _ (by linarith), add_sub_cancel]
      exact hv
  have hwl : w ∈ downSet l := sub_downSet hl hψC hψm hzψ hyl hwψ
  have hcl := sub_downSet hl (isPreconnected_Ici.image c hc)
    (by rintro _ ⟨v, hv, rfl⟩; exact hmiss v hv) (mem_image_of_mem c (ht0.trans hu2)) hwl
  exact fun v hv => hcl (mem_image_of_mem c hv)

theorem conj_down {f : ℝ → ℂ} {z : ℂ} (h : z ∈ downSet f) : conj z ∈ upSet (fun t => conj (f t)) := by
  have h' : ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range f)ᶜ (((-y : ℝ) : ℂ) * I) :=
    tendsto_neg_atTop_atBot.eventually h
  refine h'.mono fun y hy => ?_
  have hx : (((-y : ℝ) : ℂ) * I) ∈ (range f)ᶜ := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hy
    exact hy
  set e : ℂ ≃ₜ ℂ := Complex.conjLIE.toHomeomorph with he
  have hmem : e z ∈ e '' connectedComponentIn (range f)ᶜ (((-y : ℝ) : ℂ) * I) := mem_image_of_mem e hy
  rw [e.image_connectedComponentIn hx] at hmem
  have h1 : e '' (range f)ᶜ = (range fun t => conj (f t))ᶜ := by
    rw [image_compl_eq e.bijective, ← range_comp]
    rfl
  have h2 : e (((-y : ℝ) : ℂ) * I) = (y : ℂ) * I := by
    show conj _ = _
    simp
  rw [h1, h2] at hmem
  exact hmem

theorem proper_conj {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine (fun t => conj (f t)) :=
  ⟨Complex.continuous_conj.comp hf.cont, (starRingEnd ℂ).injective.comp hf.inj,
    hf.lo.congr fun t => by simp, hf.hi.congr fun t => by simp⟩

/-- A path above the line leaves each far vertical line above it. -/
theorem im_lt_of_up {l c : ℝ → ℂ} (hl : ProperLine l) {t0 : ℝ} (hc : ContinuousOn c (Ici t0))
    (htop : Tendsto (fun t => (c t).re) atTop atTop) (hup : ∀ t ≥ t0, c t ∈ upSet l) :
    ∀ᶠ M in atTop, (l (lastAt l 0 M)).im < (c (lastAt c t0 M)).im := by
  obtain ⟨-, -, hd, hcov, -⟩ := hl.sides'
  have hmiss : ∀ t ≥ t0, c t ∉ range l := fun t ht => by
    have : c t ∈ (range l)ᶜ := hcov ▸ Or.inl (hup t ht)
    exact this
  filter_upwards [down_of_last hl hc htop hmiss, eventually_ge_atTop (l 0).re,
    eventually_ge_atTop (c t0).re] with M h h1 h2
  obtain ⟨-, hsre, -⟩ := lastAt_spec hl.cont.continuousOn hl.hi h1
  obtain ⟨ht0, htre, -⟩ := lastAt_spec hc htop h2
  rcases lt_trichotomy (l (lastAt l 0 M)).im (c (lastAt c t0 M)).im with h3 | h3 | h3
  · exact h3
  · exact absurd ⟨_, Complex.ext (hsre.trans htre.symm) h3⟩ (hmiss _ ht0)
  · exact absurd (h h3 _ ht0) (disjoint_left.1 hd (hup _ ht0))

/-- A path below the line leaves each far vertical line below it. -/
theorem im_lt_of_down {l c : ℝ → ℂ} (hl : ProperLine l) {t0 : ℝ} (hc : ContinuousOn c (Ici t0))
    (htop : Tendsto (fun t => (c t).re) atTop atTop) (hdn : ∀ t ≥ t0, c t ∈ downSet l) :
    ∀ᶠ M in atTop, (c (lastAt c t0 M)).im < (l (lastAt l 0 M)).im := by
  have h := im_lt_of_up (proper_conj hl) (c := fun t => conj (c t)) (t0 := t0)
    (Complex.continuous_conj.comp_continuousOn hc) (htop.congr fun t => by simp)
    fun t ht => conj_down (hdn t ht)
  refine h.mono fun M h => ?_
  have e : ∀ (f : ℝ → ℂ) a, lastAt (fun t => conj (f t)) a M = lastAt f a M := fun f a => by
    unfold lastAt
    simp only [Complex.conj_re]
  rw [e l, e c] at h
  simpa using h

/-- A path which in the end runs forward along the line leaves each far vertical line where the line does. -/
theorem last_of_run {l a : ℝ → ℂ} (hl : ProperLine l) (ha : ContinuousOn a (Ici 0)) {T : ℝ} {σ : ℝ → ℝ}
    (hmono : MonotoneOn σ (Ici T)) (hσ : Tendsto σ atTop atTop) (he : ∀ t ≥ T, a t = l (σ t)) :
    ∀ᶠ M in atTop, a (lastAt a 0 M) = l (lastAt l 0 M) := by
  set T' := max T 0 with hT'
  have hTT : T ≤ T' := le_max_left _ _
  have h0T : (0 : ℝ) ≤ T' := le_max_right _ _
  have htop : Tendsto (fun t => (a t).re) atTop atTop :=
    (hl.hi.comp hσ).congr' ((eventually_ge_atTop T).mono fun t ht => by
      simp only [Function.comp_apply, he t ht])
  have hσc : ContinuousOn σ (Ici T') := by
    have hemb : IsClosedEmbedding l :=
      IsClosedEmbedding.of_continuous_injective_isClosedMap hl.cont hl.inj (isProperMap_line hl).isClosedMap
    rw [hemb.isInducing.continuousOn_iff]
    exact (ha.mono (Ici_subset_Ici.2 h0T)).congr fun t ht => (he t (hTT.trans ht)).symm
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T')).bddAbove_image
    (Complex.continuous_re.comp_continuousOn (ha.mono fun x hx => hx.1))
  have hB : BddAbove ((fun s => (l s).re) '' Iic (σ T')) := by
    obtain ⟨b, hb⟩ := eventually_atBot.1 (hl.lo.eventually (eventually_le_atBot 0))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := b) (b := σ T')).bddAbove_image
      (Complex.continuous_re.comp hl.cont).continuousOn
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases le_or_gt s b with h | h
    · exact le_max_of_le_right (hb s h)
    · exact le_max_of_le_left (hB (mem_image_of_mem _ (show s ∈ Icc b (σ T') from ⟨h.le, hs⟩)))
  obtain ⟨B, hB⟩ := hB
  filter_upwards [eventually_gt_atTop A, eventually_gt_atTop B, eventually_ge_atTop (a 0).re,
    eventually_ge_atTop (l 0).re] with M h1 h2 h3 h4
  obtain ⟨hs0, hsre, hsaf⟩ := lastAt_spec hl.cont.continuousOn hl.hi h4
  obtain ⟨ht0, htre, htaf⟩ := lastAt_spec ha htop h3
  set s := lastAt l 0 M with hs
  set t := lastAt a 0 M with ht
  have hsT : σ T' < s := not_le.1 fun h => by
    have := hB (mem_image_of_mem (fun s => (l s).re) (mem_Iic.2 h))
    linarith
  have htT : T' < t := not_le.1 fun h => by
    have := hA (mem_image_of_mem _ (show t ∈ Icc 0 T' from ⟨ht0, h⟩))
    simp only [Function.comp_apply] at this
    linarith
  obtain ⟨b, hb1, hb2⟩ := ((hσ.eventually_gt_atTop s).and (eventually_ge_atTop T')).exists
  obtain ⟨t1, ht1, he1⟩ := intermediate_value_Icc hb2 (hσc.mono fun x hx => hx.1) ⟨hsT.le, hb1.le⟩
  have h5 : t1 ≤ t := not_lt.1 fun h => by
    have h6 := htaf t1 h
    rw [he t1 (hTT.trans ht1.1), he1, hsre] at h6
    exact lt_irrefl _ h6
  have h7 : s ≤ σ t := he1 ▸ hmono (hTT.trans ht1.1) (hTT.trans htT.le) h5
  have h8 : σ t ≤ s := not_lt.1 fun h => by
    have h9 := hsaf _ h
    rw [← he t (hTT.trans htT.le), htre] at h9
    exact lt_irrefl _ h9
  rw [he t (hTT.trans htT.le), le_antisymm h8 h7]

end IGBlueprint.Lib.N46_1
