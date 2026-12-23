import IGBlueprint.S26Reflection
import IGBlueprint.Lib.N62_1FinRdg
import IGBlueprint.Lib.N43_5FinVan
import IGBlueprint.Lib.N66_1FinDefs

/-!
# Node 66.1: from a reading to a limit

`lim_of_bv`: a harmonic function of logarithmic growth which has, as a field, the boundary value zero near a real point tends to zero there (26.6 with
the bounded families of tests). `vanish_count`: a harmonic function of logarithmic growth with boundary limits zero off a countable closed set is zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (vanish remove ivt)

/-! ### A countable closed exceptional set -/

/-- A nonempty countable closed set of real numbers has an isolated point. -/
theorem exists_isolated {F : Set ℝ} (hc : IsClosed F) (hF : F.Countable) (hne : F.Nonempty) : ∃ x ∈ F, ∃ ε > 0, ∀ y ∈ F, |y - x| < ε → y = x := by
  by_contra hcon
  push Not at hcon
  have hp : Perfect F := ⟨hc, fun x hx => by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨y, hy, h2, h3⟩ := hcon x hx ε hε
    exact ⟨y, ⟨h1 (by rwa [mem_ball, Real.dist_eq]), hy⟩, h3⟩⟩
  obtain ⟨f, hf, -, hi⟩ := hp.exists_nat_bool_injection hne
  have h1 : (range f).Countable := hF.mono hf
  have h2 : Countable (ℕ → Bool) := by
    have := h1.to_subtype
    exact (Equiv.ofInjective f hi).injective.countable
  have h3 := Cardinal.mk_le_aleph0_iff.2 h2
  rw [Cardinal.mk_pi] at h3
  simp only [Cardinal.mk_fintype, Fintype.card_bool, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_nat] at h3
  exact absurd (Cardinal.cantor Cardinal.aleph0) (not_lt.2 (by exact_mod_cast h3))

/-- **No harmonic function without boundary values off a countable closed set and with logarithmic growth.** -/
theorem vanish_count {D : ℂ → ℝ} (hD : Harmonic H D) {F : Set ℝ} (hc : IsClosed F) (hF : F.Countable) (h0 : ∀ x ∉ F, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0))
    (hb : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r) (hi : ∃ r : ℝ, 0 < r ∧ chartBound (D ∘ ivt) r) :
    ∀ w ∈ H, D w = 0 := by
  let G : Set ℝ := ⋃₀ {O : Set ℝ | IsOpen O ∧ ∀ x ∈ O, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0)}
  have hG : IsOpen G := isOpen_sUnion fun O hO => hO.1
  have hGl : ∀ x ∈ G, Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := fun x ⟨O, hO, hx⟩ => hO.2 x hx
  have hGF : Gᶜ ⊆ F := fun x hx => by
    by_contra h
    exact hx ⟨Fᶜ, ⟨hc.isOpen_compl, fun y hy => h0 y hy⟩, h⟩
  have hGe : Gᶜ = ∅ := by
    by_contra hne
    obtain ⟨x, hx, ε, hε, h1⟩ := exists_isolated hG.isClosed_compl (hF.mono hGF) (nonempty_iff_ne_empty.2 hne)
    refine hx ⟨ball x ε, ⟨isOpen_ball, fun y hy => ?_⟩, mem_ball_self hε⟩
    by_cases hyx : y = x
    · subst hyx
      obtain ⟨r, hr, hb1⟩ := hb y
      -- near `y` the limits are zero except at `y`
      have hs : 0 < min r ε := lt_min hr hε
      have h2 := N26_2.removable_access (min r ε) hs (fun w => D (w + y))
        (N43_5Fin.harmonic_comp hD (N26_2.isOpen_halfDisk _) (differentiableOn_id.add_const _) fun w hw => N43_5Fin.shift_mem hw.1 y)
        (N43_5Fin.chartBound_mono hb1 (min_le_left _ _)) 0 ⟨by linarith, hs⟩ (fun t ht ht0 => by
          refine (hGl (t + y) ?_).comp (N43_5Fin.tendsto_shift y t)
          by_contra hn
          have h3 := h1 (t + y) hn (by rw [add_sub_cancel_right]; exact (abs_lt.2 ht).trans_le (min_le_right _ _))
          exact ht0 (by simpa using h3))
      have h3 := N30_4Fin.tendsto_add_real y (-y)
      rw [show ((-y + y : ℝ) : ℂ) = ((0 : ℝ) : ℂ) by simp] at h3
      refine (h2.1.comp h3).congr fun w => ?_
      show D (((-y : ℝ) : ℂ) + w + y) = D w
      congr 1; push_cast; ring
    · refine hGl y ?_
      by_contra hn
      exact hyx (h1 y hn (by rwa [mem_ball, Real.dist_eq] at hy))
  exact vanish hD (E := ∅) finite_empty (fun x _ => hGl x (by
    by_contra hn
    have : x ∈ Gᶜ := hn
    rw [hGe] at this; exact this)) hb hi

/-! ### A reading gives a limit -/

/-- The test of 26.6 as a plane test. -/
theorem exists_bank_test {ψ : ℝ → ℝ} (h1 : smoothReal ψ) (h2 : HasCompactSupport ψ) {S : Set ℝ} (h3 : tsupport ψ ⊆ S) (x : ℝ) :
    ∃ Φ : PlaneTest, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ H ∧ Complex.re '' K ⊆ (fun t => t + x) '' S ∧ tsupport Φ ⊆ K ∧
      ∀ z, Φ z = ψ (z.re - x) * bumpIn (Ioo (1/2) 1) z.im := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := N26_6.bumpIn_spec
  set β := bumpIn (Ioo (1/2) 1)
  have hsub : tsupport β ⊆ Icc (1/2) 1 := b3.trans Ioo_subset_Icc_self
  let K : Set ℂ := (fun p : ℝ × ℝ => ((p.1 + x : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) '' (tsupport ψ ×ˢ Icc (1/2) 1)
  have hK : IsCompact K := (h2.isCompact.prod isCompact_Icc).image (by fun_prop)
  let F : ℂ → ℝ := fun z => ψ (z.re - x) * β z.im
  have hFs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F :=
    (h1.comp (Complex.reCLM.contDiff.sub contDiff_const)).mul (b1.comp Complex.imCLM.contDiff)
  have hFK : Function.support F ⊆ K := fun z hz => by
    have e1 : ψ (z.re - x) ≠ 0 := left_ne_zero_of_mul hz
    have e2 : β z.im ≠ 0 := right_ne_zero_of_mul hz
    refine ⟨(z.re - x, z.im), ⟨subset_tsupport _ e1, hsub (subset_tsupport _ e2)⟩, ?_⟩
    apply Complex.ext <;> simp
  have hFt : tsupport F ⊆ K := closure_minimal hFK hK.isClosed
  refine ⟨⟨F, hFs, hK.of_isClosed_subset (isClosed_tsupport _) hFt, subset_univ _⟩, K, hK, ?_, ?_, hFt, fun z => rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h5 := hp.2.1
    show 0 < (((p.1 + x : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I).im
    simp; linarith
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p.1, h3 hp.1, by simp⟩

/-- **A reading zero of a harmonic function of logarithmic growth is a limit zero.** -/
theorem lim_of_bv {D : ℂ → ℝ} (hD : Harmonic H D) {T : HField} (hT : ∀ φ : HTest, T φ = ∫ z, D z * φ z) {J : Set ℝ} (hJ : IsOpen J) {x : ℝ} (hx : x ∈ J)
    (hb : ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r) (h : boundaryValue T J 0) : Tendsto D (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, hb⟩ := hb
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ x hx
  set s := min r ε
  have hs : 0 < s := lt_min hr hε
  set f : ℂ → ℝ := fun w => D (w + x) with hf
  have hfh : Harmonic (halfDisk s) f :=
    N43_5Fin.harmonic_comp hD (N26_2.isOpen_halfDisk _) (differentiableOn_id.add_const _) fun w hw => N43_5Fin.shift_mem hw.1 x
  have hw : weakZero s f := fun ψ p1 p2 p3 => by
    obtain ⟨Φ, K, k1, k2, k3, k4, k5⟩ := exists_bank_test p1 p2 p3 x
    have hKJ : Complex.re '' K ⊆ J := k3.trans (by
      rintro _ ⟨t, ht, rfl⟩
      refine hεJ ?_
      rw [mem_ball, Real.dist_eq, add_sub_cancel_right]
      exact (abs_lt.2 ht).trans_le (min_le_right _ _))
    have h1 := (h K k1 k2 hKJ (fun _ => Φ) (fun _ => k4) ⟨_, fun _ => le_rfl⟩).2
    simp only [zero_mul, sub_zero] at h1
    -- the support of the tests in the half disc
    obtain ⟨b1, b2, b3, b4, b5⟩ := N26_6.bumpIn_spec
    obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ < s, ∀ t ∈ tsupport ψ, |t| ≤ ρ := by
      rcases (tsupport ψ).eq_empty_or_nonempty with e | hne
      · exact ⟨0, hs, by simp [e]⟩
      · obtain ⟨t0, ht0, hm⟩ := p2.isCompact.exists_isMaxOn hne continuous_abs.continuousOn
        exact ⟨|t0|, abs_lt.2 (p3 ht0), fun t ht => hm ht⟩
    have hev : ∀ᶠ n : ℕ in atTop, ρ + ((2 : ℝ) ^ n)⁻¹ < s := by
      have : Tendsto (fun n : ℕ => ρ + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (ρ + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      rw [add_zero] at this
      exact this.eventually_lt_const hρ
    refine h1.congr' ?_
    filter_upwards [hev] with n hn
    set d := (2 : ℝ) ^ n
    have hd : 0 < d := by positivity
    let g : ℂ → ℝ := fun z => ψ z.re * d * bumpIn (Ioo (1/2) 1) (d * z.im)
    have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      ((p1.comp Complex.reCLM.contDiff).mul contDiff_const).mul (b1.comp (contDiff_const.mul Complex.imCLM.contDiff))
    let L : Set ℂ := closedBall 0 (ρ + d⁻¹) ∩ {z : ℂ | (2 * d)⁻¹ ≤ z.im}
    have hL : IsCompact L := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hgL : tsupport g ⊆ L := closure_minimal (fun z hz => by
      have e1 : ψ z.re ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
      have e2 : bumpIn (Ioo (1/2) 1) (d * z.im) ≠ 0 := right_ne_zero_of_mul hz
      have e3 := b3 (subset_tsupport _ e2)
      have e4 := hρs _ (subset_tsupport _ e1)
      have e5 : (2 * d)⁻¹ ≤ z.im := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [e3.1]
      have e6 : z.im ≤ d⁻¹ := by
        rw [← one_div, le_div_iff₀ hd]; nlinarith [e3.2]
      refine ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans ?_), e5⟩
      rw [abs_of_nonneg (le_trans (by positivity) e5)]
      linarith) hL.isClosed
    have hLs : L ⊆ halfDisk s := fun z hz => ⟨lt_of_lt_of_le (show (0:ℝ) < (2 * d)⁻¹ by positivity) hz.2, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).trans_lt hn)⟩
    have hgU : tsupport g ⊆ (hCap s : Set ℂ) := by
      show _ ⊆ interior (halfDisk s)
      rw [(N26_2.isOpen_halfDisk s).interior_eq]
      exact hgL.trans hLs
    have hspec : ∀ z, (asTest (hCap s) g : ℂ → ℝ) z = g z :=
      Classical.epsilon_spec (p := fun φ : Test (hCap s) => ∀ z, φ z = g z) ⟨⟨g, hgs, hL.of_isClosed_subset (isClosed_tsupport _) hgL, hgU⟩, fun _ => rfl⟩
    show T (asTest hWin (thinTest Φ n)) = ∫ z, f z * (asTest (hCap s) g : ℂ → ℝ) z
    rw [hT]
    have e1 : ∀ z, (asTest hWin (thinTest Φ n) : ℂ → ℝ) z = thinTest Φ n z := N59_2Fin.asTest_thin (N62_1Fin.thin_sub k1 k2 k4 n)
    rw [← integral_add_right_eq_self (fun z => D z * (asTest hWin (thinTest Φ n) : ℂ → ℝ) z) (x : ℂ)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show D (z + x) * _ = D (z + x) * _
    rw [e1, hspec]
    congr 1
    show d * Φ _ = _
    rw [k5]
    simp only [g]
    have q1 : ((((z + (x : ℂ)).re : ℝ) : ℂ) + ((d * (z + (x : ℂ)).im : ℝ) : ℂ) * Complex.I).re - x = z.re := by simp
    have q2 : ((((z + (x : ℂ)).re : ℝ) : ℂ) + ((d * (z + (x : ℂ)).im : ℝ) : ℂ) * Complex.I).im = d * z.im := by simp
    rw [q1, q2]; ring
  obtain ⟨v, v1, v2, v3⟩ := n26_6 f s hs hfh (N43_5Fin.chartBound_mono hb (min_le_left _ _)) hw
  have h0 : v 0 = 0 := by
    have := v3 0 (mem_ball_self hs)
    simp only [star_zero] at this
    linarith
  have hv : ContinuousAt v 0 := v1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hs))
  have hl : Tendsto f (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    rw [Complex.ofReal_zero]
    have h2 := hv.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rw [h0] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hs)] with w h3 h4 using v2 ⟨h3, h4⟩
  have h3 := N30_4Fin.tendsto_add_real x (-x)
  rw [show ((-x + x : ℝ) : ℂ) = ((0 : ℝ) : ℂ) by simp] at h3
  refine (hl.comp h3).congr fun w => ?_
  show D (((-x : ℝ) : ℂ) + w + x) = D w
  congr 1; push_cast; ring

end IGBlueprint.Lib.N66_1Fin
