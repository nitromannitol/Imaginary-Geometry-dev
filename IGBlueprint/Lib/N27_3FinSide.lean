import IGBlueprint.Lib.N27_3FinSame
import IGBlueprint.Lib.N30_1FinPairLift
import InteractingSLE.Spec.Supplement.S9BOrder

/-!
# Node 27.3: the local sides of a proper curve

`exists_flat_arc`: a simple arc is flattened, with a pair lift, on the whole of its open part.
`strip_connected`: along a properly embedded line the points just above two flattened parameters lie
in one component of the complement. `local_sides`: near an interior point of a proper curve the
upper side of a flattening lies in `leftSide` and the lower side in `rightSide`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open InteractingSLE (seedRayClosure)
open InteractingSLE.Supp9B (IsProperCurve leftSide rightSide)

/-- A simple arc is real and increasing in one coordinate with a pair lift. -/
theorem exists_flat_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1)) :
    ∃ (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ), PairLift univ F L ∧
      StrictMonoOn (fun u => (F (w u)).re) (Ioo 0 1) ∧ ∀ u ∈ Ioo (0 : ℝ) 1, (F (w u)).im = 0 := by
  obtain ⟨F, -, hF⟩ := N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi
    (p := w (1 / 2)) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have him : ∀ u ∈ Ioo (0 : ℝ) 1, (F.symm (w u)).im = 0 := by
    intro u hu
    have : w u ∈ F '' (Complex.ofReal '' Ioo (-1) 1) := hF ▸ ⟨u, hu, rfl⟩
    obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := this
    rw [← hx, F.symm_apply_apply, Complex.ofReal_im]
  have hrc : ContinuousOn (fun u => (F.symm (w u)).re) (Ioo 0 1) :=
    Complex.continuous_re.comp_continuousOn
      (F.symm.continuous.comp_continuousOn (hwc.mono Ioo_subset_Icc_self))
  have hri : InjOn (fun u => (F.symm (w u)).re) (Ioo 0 1) := by
    intro a ha b hb hab
    exact hwi (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) (F.symm.injective
      (Complex.ext hab ((him a ha).trans (him b hb).symm)))
  have key : ∃ G : ℂ ≃ₜ ℂ, StrictMonoOn (fun u => (G (w u)).re) (Ioo 0 1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (G (w u)).im = 0 := by
    rcases hrc.strictMonoOn_of_injOn_Ioo zero_lt_one hri with hm | hm
    · exact ⟨F.symm, hm, him⟩
    · refine ⟨F.symm.trans (Homeomorph.neg ℂ), fun a ha b hb hab => ?_, fun u hu => ?_⟩
      · have := hm ha hb hab
        show (-(F.symm (w a))).re < (-(F.symm (w b))).re
        rw [Complex.neg_re, Complex.neg_re]
        exact neg_lt_neg this
      · show (-(F.symm (w u))).im = 0
        rw [Complex.neg_im, him u hu, neg_zero]
  obtain ⟨G, hm, hi⟩ := key
  rcases N30_1Fin.pairLift_or_conj G with ⟨L, hL⟩ | ⟨L, hL⟩
  · exact ⟨G, L, hL, hm, hi⟩
  · refine ⟨G.trans Complex.conjCLE.toHomeomorph, L, hL, fun a ha b hb hab => ?_, fun u hu => ?_⟩
    · show ((starRingEnd ℂ) (G (w a))).re < ((starRingEnd ℂ) (G (w b))).re
      rw [Complex.conj_re, Complex.conj_re]
      exact hm ha hb hab
    · show ((starRingEnd ℂ) (G (w u))).im = 0
      rw [Complex.conj_im, hi u hu, neg_zero]

/-- **Points just above a flattened part of an embedded line are in one component.** -/
theorem strip_connected {Γ : ℝ → ℂ} (hΓ : IsClosedEmbedding Γ) {F : ℂ ≃ₜ ℂ} {A B : ℝ}
    (hm : StrictMonoOn (fun u => (F (Γ u)).re) (Ioo A B)) (hi : ∀ u ∈ Ioo A B, (F (Γ u)).im = 0)
    {u₁ u₂ : ℝ} (h₁ : u₁ ∈ Ioo A B) (h₂ : u₂ ∈ Ioo A B) (h12 : u₁ < u₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ (range Γ)ᶜ ∧ (∀ᶠ z in 𝓝 (Γ u₁), 0 < σ * (F z).im → z ∈ T) ∧
      ∀ᶠ z in 𝓝 (Γ u₂), 0 < σ * (F z).im → z ∈ T := by
  -- a slightly larger parameter interval
  obtain ⟨a, ha, ha'⟩ := exists_between h₁.1
  obtain ⟨b, hb, hb'⟩ := exists_between h₂.2
  have hab : Icc a b ⊆ Ioo A B := fun u hu => ⟨ha.trans_le hu.1, hu.2.trans_lt hb'⟩
  have haI : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hbI : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  set S := F '' (Γ '' (Ioo A B)ᶜ) with hS
  have hSc : IsClosed S := F.isClosedMap _ (hΓ.isClosedMap _ isOpen_Ioo.isClosed_compl)
  set K := F '' (Γ '' Icc a b) with hK
  have hKc : IsCompact K := (isCompact_Icc.image hΓ.continuous).image F.continuous
  have hd : Disjoint K S := by
    rw [hK, hS, disjoint_image_iff F.injective, disjoint_image_iff hΓ.injective]
    exact disjoint_compl_right.mono_left hab
  obtain ⟨δ, hδ, hδd⟩ := hd.exists_thickenings hKc hSc
  have hcont : ContinuousOn (fun u => (F (Γ u)).re) (Icc a b) :=
    (Complex.continuous_re.comp (F.continuous.comp hΓ.continuous)).continuousOn
  let R : Set ℂ := {z | z.re ∈ Ioo (F (Γ a)).re (F (Γ b)).re ∧ σ * z.im ∈ Ioo 0 δ}
  have hRconv : Convex ℝ R := by
    have e : R = Complex.reLm ⁻¹' Ioo (F (Γ a)).re (F (Γ b)).re ∩ (σ • Complex.imLm) ⁻¹' Ioo 0 δ := rfl
    rw [e]
    exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  have hσ1 : ∀ y : ℝ, |σ * y| = |y| := fun y => by rcases hσ with rfl | rfl <;> simp
  have hRK : ∀ z ∈ R, z ∈ thickening δ K := by
    intro z hz
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (haI.2) hcont ⟨hz.1.1.le, hz.1.2.le⟩
    refine mem_thickening_iff.2 ⟨F (Γ u), ⟨_, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    have e : z - F (Γ u) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simpa using sub_eq_zero.2 hue.symm
      · simp [hi u (hab hu)]
    rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      ← hσ1, abs_of_pos hz.2.1]
    exact hz.2.2
  have hRΓ : ∀ z ∈ R, F.symm z ∉ range Γ := by
    rintro z hz ⟨u, hu⟩
    have hzu : z = F (Γ u) := by rw [hu, F.apply_symm_apply]
    by_cases h : u ∈ Ioo A B
    · have := hz.2.1
      rw [hzu, hi u h, mul_zero] at this
      exact lt_irrefl _ this
    · refine Set.disjoint_left.1 hδd (hRK z hz) (self_subset_thickening hδ _ ?_)
      rw [hzu]
      exact ⟨_, ⟨u, h, rfl⟩, rfl⟩
  have hnear : ∀ u ∈ Ioo a b, ∀ᶠ z in 𝓝 (Γ u), 0 < σ * (F z).im → z ∈ F.symm '' R := by
    intro u hu
    have hu' : u ∈ Icc a b := Ioo_subset_Icc_self hu
    have h1 : (F (Γ a)).re < (F (Γ u)).re := hm (hab haI) (hab hu') hu.1
    have h2 : (F (Γ u)).re < (F (Γ b)).re := hm (hab hu') (hab hbI) hu.2
    have c1 : ContinuousAt (fun z => (F z).re) (Γ u) :=
      (Complex.continuous_re.comp F.continuous).continuousAt
    have c2 : ContinuousAt (fun z => σ * (F z).im) (Γ u) :=
      (continuous_const.mul (Complex.continuous_im.comp F.continuous)).continuousAt
    have h3 : σ * (F (Γ u)).im < δ := by rw [hi u (hab hu'), mul_zero]; exact hδ
    filter_upwards [c1.eventually (Ioo_mem_nhds h1 h2), c2.eventually (gt_mem_nhds h3)]
      with z hz1 hz2 hz3
    exact ⟨F z, ⟨hz1, hz3, hz2⟩, F.symm_apply_apply z⟩
  refine ⟨F.symm '' R, hRconv.isPreconnected.image _ F.symm.continuous.continuousOn, ?_,
    hnear u₁ ⟨ha', h12.trans hb⟩, hnear u₂ ⟨ha'.trans h12, hb⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hRΓ z hz

/-- A proper curve with its lower ray as one line. -/
def closedLine (γ : ℝ≥0 → ℂ) (u : ℝ) : ℂ :=
  if 0 ≤ u then γ u.toNNReal else γ 0 + (u : ℂ) * Complex.I

variable {γ : ℝ≥0 → ℂ}

theorem closedLine_pos {u : ℝ} (hu : 0 ≤ u) : closedLine γ u = γ u.toNNReal := ite_eq_left hu

theorem closedLine_neg {u : ℝ} (hu : u ≤ 0) : closedLine γ u = γ 0 + (u : ℂ) * Complex.I := by
  rcases hu.eq_or_lt with rfl | h
  · simp [closedLine]
  · exact ite_eq_right h.not_ge

theorem range_closedLine (h0 : (γ 0).im = 0) : range (closedLine γ) = seedRayClosure γ := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    rcases le_total 0 u with hu | hu
    · rw [closedLine_pos hu]; exact Or.inl ⟨_, rfl⟩
    · rw [closedLine_neg hu]
      refine Or.inr ⟨by simp, ?_⟩
      simp [h0, hu]
  · rintro (⟨t, rfl⟩ | ⟨h1, h2⟩)
    · exact ⟨(t : ℝ), by rw [closedLine_pos (NNReal.coe_nonneg t), Real.toNNReal_coe]⟩
    · rw [h0] at h2
      refine ⟨z.im, ?_⟩
      rw [closedLine_neg h2]
      apply Complex.ext
      · simp [h1]
      · simp [h0]

theorem closedLine_embedding (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) :
    IsClosedEmbedding (closedLine γ) := by
  obtain ⟨hc, hi, him, hp⟩ := hγ
  have hcont : Continuous (closedLine γ) := by
    refine Continuous.if_le (hc.comp continuous_real_toNNReal) (by fun_prop) continuous_const
      continuous_id fun u hu => ?_
    have : u = 0 := hu.symm
    subst this; simp
  have hinj : Function.Injective (closedLine γ) := by
    have key : ∀ u v : ℝ, u < 0 → 0 ≤ v → closedLine γ u ≠ closedLine γ v := fun u v hu hv he => by
      rw [closedLine_neg hu.le, closedLine_pos hv] at he
      have h1 := congrArg Complex.im he
      have h2 := him v.toNNReal
      simp [h0] at h1
      linarith
    intro u v he
    rcases lt_or_ge u 0 with hu | hu <;> rcases lt_or_ge v 0 with hv | hv
    · rw [closedLine_neg hu.le, closedLine_neg hv.le] at he
      have h1 := congrArg Complex.im he
      simpa using h1
    · exact absurd he (key u v hu hv)
    · exact absurd he.symm (key v u hv hu)
    · rw [closedLine_pos hu, closedLine_pos hv] at he
      exact (Real.toNNReal_eq_toNNReal_iff hu hv).1 (hi he)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj ?_
  have hprop : Tendsto (closedLine γ) (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine tendsto_cocompact_of_tendsto_dist_comp_atTop (γ 0) ?_
      refine tendsto_neg_atBot_atTop.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
      rw [closedLine_neg hu, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hu]
    · refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      refine (hp.comp Real.tendsto_toNNReal_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [closedLine_pos hu, dist_zero_right]; rfl
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨hcont, hprop⟩).isClosedMap

/-- **The local sides of a proper curve.** -/
theorem local_sides (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {u : ℝ} (hu : 0 < u) :
    ∃ (F : ℂ ≃ₜ ℂ) (L : ℂ → ℂ → ℝ) (d : ℝ), PairLift univ F L ∧ Straight F (closedLine γ) u d ∧
      ∀ᶠ z in 𝓝 (closedLine γ u),
        (0 < (F z).im → z ∈ leftSide γ) ∧ ((F z).im < 0 → z ∈ rightSide γ) := by
  have hE := closedLine_embedding hγ h0
  set Γ := closedLine γ with hΓdef
  -- one flattening of the arc from time `-2` to time `u + 1`
  let τ : ℝ → ℝ := fun x => -2 + (u + 3) * x
  have hu3 : 0 < u + 3 := by linarith
  have hτc : Continuous τ := by fun_prop
  have hτi : Function.Injective τ := fun x y h => by
    have h1 : (u + 3) * (x - y) = 0 := by
      have h' : -2 + (u + 3) * x = -2 + (u + 3) * y := h
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu3.ne')
  obtain ⟨F, L, hL, hm, hi⟩ := exists_flat_arc (w := Γ ∘ τ) (hE.continuous.comp hτc).continuousOn
    (hE.injective.comp hτi).injOn
  have hback : ∀ v ∈ Ioo (-2 : ℝ) (u + 1), (v + 2) / (u + 3) ∈ Ioo (0 : ℝ) 1 ∧
      τ ((v + 2) / (u + 3)) = v := fun v hv => by
    refine ⟨⟨div_pos (by linarith [hv.1]) hu3, (div_lt_one hu3).2 (by linarith [hv.2])⟩, ?_⟩
    show -2 + (u + 3) * ((v + 2) / (u + 3)) = v
    rw [mul_div_cancel₀ _ hu3.ne']; ring
  have hi' : ∀ v ∈ Ioo (-2 : ℝ) (u + 1), (F (Γ v)).im = 0 := fun v hv => by
    have := hi _ (hback v hv).1
    simp only [Function.comp, (hback v hv).2] at this
    exact this
  have hm' : StrictMonoOn (fun v => (F (Γ v)).re) (Ioo (-2 : ℝ) (u + 1)) := fun v hv w hw hvw => by
    have := hm (hback v hv).1 (hback w hw).1 (div_lt_div_of_pos_right (by linarith) hu3)
    simp only [Function.comp, (hback v hv).2, (hback w hw).2] at this
    exact this
  have h1I : (-1 : ℝ) ∈ Ioo (-2 : ℝ) (u + 1) := ⟨by norm_num, by linarith⟩
  have huI : u ∈ Ioo (-2 : ℝ) (u + 1) := ⟨by linarith, by linarith⟩
  -- recentre the flattening at a parameter
  have hcen : ∀ v ∈ Ioo (-2 : ℝ) (u + 1), ∀ d, 0 < d → Icc (v - d) (v + d) ⊆ Ioo (-2 : ℝ) (u + 1) →
      PairLift univ (F.trans (Homeomorph.addRight (-F (Γ v)))) L ∧
        Straight (F.trans (Homeomorph.addRight (-F (Γ v)))) Γ v d ∧
        ∀ z, ((F.trans (Homeomorph.addRight (-F (Γ v)))) z).im = (F z).im := by
    intro v hv d hd hsub
    have him : ∀ z, ((F.trans (Homeomorph.addRight (-F (Γ v)))) z).im = (F z).im := fun z => by
      show (F z + -F (Γ v)).im = _
      rw [Complex.add_im, Complex.neg_im, hi' v hv]; ring
    refine ⟨⟨hL.1, fun z hz w hw hzw => ?_⟩, ⟨hd, ?_, fun a ha b hb hab => ?_, fun a ha => ?_⟩, him⟩
    · have e : (F.trans (Homeomorph.addRight (-F (Γ v)))) w -
          (F.trans (Homeomorph.addRight (-F (Γ v)))) z = F w - F z := by
        show F w + -F (Γ v) - (F z + -F (Γ v)) = _
        ring
      rw [e]; exact hL.2 z hz w hw hzw
    · show F (Γ v) + -F (Γ v) = 0
      ring
    · show (F (Γ a) + -F (Γ v)).re < (F (Γ b) + -F (Γ v)).re
      rw [Complex.add_re, Complex.add_re]
      exact add_lt_add_left (hm' (hsub ha) (hsub hb) hab) _
    · rw [him]; exact hi' a (hsub ha)
  -- orientation along the lower ray
  have hd1 : Icc ((-1 : ℝ) - 1 / 2) (-1 + 1 / 2) ⊆ Ioo (-2 : ℝ) (u + 1) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hL₁, hS₁, him₁⟩ := hcen (-1) h1I (1 / 2) (by norm_num) hd1
  have hray : ∀ v ∈ Icc ((-1 : ℝ) - 1 / 2) (-1 + 1 / 2), Γ v = γ 0 + (v : ℂ) * Complex.I :=
    fun v hv => closedLine_neg (by linarith [hv.2])
  let g : ℂ → ℂ := fun z => -Complex.I * (z - Γ (-1))
  have hgray : ∀ v ∈ Icc ((-1 : ℝ) - 1 / 2) (-1 + 1 / 2), g (Γ v) = ((v + 1 : ℝ) : ℂ) := by
    intro v hv
    show -Complex.I * (Γ v - Γ (-1)) = _
    rw [hray v hv, hray (-1) ⟨by norm_num, by norm_num⟩]
    push_cast
    linear_combination (-(v : ℂ) - 1) * Complex.I_sq
  have hgL : PairLift univ g fun _ _ => -(π / 2) := by
    refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
    have hne : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have e : (g w - g z) / (w - z) = -Complex.I := by
      show (-Complex.I * (w - Γ (-1)) - -Complex.I * (z - Γ (-1))) / (w - z) = _
      rw [div_eq_iff hne]; ring
    rw [e, ← Complex.arg_neg_I]
    exact argOf_arg (neg_ne_zero.2 Complex.I_ne_zero)
  have hgS : Straight g Γ (-1) (1 / 2) := by
    refine ⟨by norm_num, ?_, fun a ha b hb hab => ?_, fun a ha => ?_⟩
    · rw [hgray (-1) ⟨by norm_num, by norm_num⟩]; norm_num
    · simp only [hgray a ha, hgray b hb, Complex.ofReal_re]; linarith
    · rw [hgray a ha]; exact Complex.ofReal_im _
  have hgim : ∀ z, (g z).im = (γ 0).re - z.re := fun z => by
    show (-Complex.I * (z - Γ (-1))).im = _
    rw [hray (-1) ⟨by norm_num, by norm_num⟩]
    simp
  have hsame := same_side hL₁ hgL univ_mem (by fun_prop) hS₁ hgS hE.continuous.continuousOn (by
    -- a point with real `g` near the ray is on the ray
    have h2 : ∀ᶠ z in 𝓝 (Γ (-1)), z.im ∈ Ioo (-3 / 2 : ℝ) (-1 / 2) := by
      refine Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds ?_ ?_) <;>
        · rw [hray (-1) ⟨by norm_num, by norm_num⟩]; simp [h0]; norm_num
    filter_upwards [h2] with z hz hz0
    rw [hgim] at hz0
    have hz1 : z.im ∈ Icc ((-1 : ℝ) - 1 / 2) (-1 + 1 / 2) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have e : z = Γ z.im := by
      rw [hray _ hz1]
      apply Complex.ext
      · simp; linarith
      · simp [h0]
    rw [e]; exact hS₁.real _ hz1)
  have hrange : (range Γ)ᶜ = (seedRayClosure γ)ᶜ := by rw [hΓdef, range_closedLine h0]
  -- the horizontal segments at height `-1`
  have hseg : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ ε ∈ Ioc (0 : ℝ) 1,
      γ 0 + ((s * ε : ℝ) : ℂ) - Complex.I ∈
        connectedComponentIn (seedRayClosure γ)ᶜ (γ 0 + (s : ℂ) - Complex.I) := by
    intro s hs ε hε
    let q : ℝ → ℂ := fun x => γ 0 + ((s * x : ℝ) : ℂ) - Complex.I
    have hq : Continuous q := by fun_prop
    have hqS : q '' Ioc 0 1 ⊆ (seedRayClosure γ)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ (⟨t, ht⟩ | ⟨h3, -⟩)
      · have h4 := hγ.2.2.1 t
        rw [ht] at h4
        simp [q, h0] at h4
        linarith
      · simp only [q, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, sub_zero] at h3
        have : s * x = 0 := by linarith
        rcases mul_eq_zero.1 this with h5 | h5
        · rcases hs with rfl | rfl <;> norm_num at h5
        · exact hx.1.ne' h5
    have h1 : q 1 = γ 0 + (s : ℂ) - Complex.I := by simp [q]
    have := (isPreconnected_Ioc.image q hq.continuousOn).subset_connectedComponentIn
      ⟨1, ⟨one_pos, le_rfl⟩, h1⟩ hqS
    exact this ⟨ε, hε, rfl⟩
  have hΓ1 : Γ (-1) = γ 0 - Complex.I := by
    rw [hray (-1) ⟨by norm_num, by norm_num⟩]; push_cast; ring
  -- one side at a time
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᶠ z in 𝓝 (Γ u), 0 < σ * (F z).im →
      z ∈ connectedComponentIn (seedRayClosure γ)ᶜ (γ 0 + ((-σ : ℝ) : ℂ) - Complex.I) := by
    intro σ hσ
    obtain ⟨T, hTc, hTS, hT1, hT2⟩ := strip_connected hE hm' hi' h1I huI (by linarith) hσ
    have htend : Tendsto (fun ε : ℝ => γ 0 + ((-σ * ε : ℝ) : ℂ) - Complex.I) (𝓝[>] 0) (𝓝 (Γ (-1))) := by
      have : Tendsto (fun ε : ℝ => γ 0 + ((-σ * ε : ℝ) : ℂ) - Complex.I) (𝓝 0)
          (𝓝 (γ 0 + ((-σ * 0 : ℝ) : ℂ) - Complex.I)) :=
        (Continuous.tendsto (by fun_prop) 0)
      rw [hΓ1]
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h3, h4⟩, hε⟩ := ((htend.eventually (hT1.and hsame)).and
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have h5 : (g (γ 0 + ((-σ * ε : ℝ) : ℂ) - Complex.I)).im = σ * ε := by rw [hgim]; simp
    have h6 : 0 < σ * (F (γ 0 + ((-σ * ε : ℝ) : ℂ) - Complex.I)).im := by
      rw [him₁, h5] at h4
      rcases hσ with rfl | rfl
      · rw [one_mul]; exact h4.1.2 (by linarith [hε.1])
      · have := h4.2.2 (by linarith [hε.1]); linarith
    have h7 := h3 h6
    have h8 := hseg (-σ) (by rcases hσ with rfl | rfl <;> simp) ε hε
    filter_upwards [hT2] with z hz hz0
    have h9 := hTc.subset_connectedComponentIn h7 (hrange ▸ hTS) (hz hz0)
    rwa [connectedComponentIn_eq h8]
  have hdu : Icc (u - min u 1 / 2) (u + min u 1 / 2) ⊆ Ioo (-2 : ℝ) (u + 1) := fun v hv =>
    ⟨by linarith [hv.1, min_le_left u 1], by linarith [hv.2, min_le_right u 1]⟩
  obtain ⟨hL₂, hS₂, him₂⟩ := hcen u huI (min u 1 / 2) (half_pos (lt_min hu one_pos)) hdu
  refine ⟨_, L, min u 1 / 2, hL₂, hS₂, ?_⟩
  filter_upwards [side 1 (Or.inl rfl), side (-1) (Or.inr rfl)] with z h1 h2
  rw [him₂]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h1 (by linarith)
    have e : γ 0 + ((-1 : ℝ) : ℂ) - Complex.I = γ 0 - 1 - Complex.I := by push_cast; ring
    rwa [e] at this
  · have := h2 (by linarith)
    have e : γ 0 + ((- -1 : ℝ) : ℂ) - Complex.I = γ 0 + 1 - Complex.I := by push_cast; ring
    rwa [e] at this

end IGBlueprint.Lib.N27_3Fin
