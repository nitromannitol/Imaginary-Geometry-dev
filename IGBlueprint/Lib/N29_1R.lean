import IGBlueprint.Lib.RadialLog

/-!
# Node 29.1, step 4a: elementary estimates for the radial equation

A barrier lemma for real functions, and bounds on `radQ` and on the radial field: the field
has norm at most `2/κ` at distance `κ` from the driver; in log coordinates `ζ = e^{x + iθ}` the
angular speed is at most `π/|θ|` with the sign of `θ`, and `(1-|ζ|)|ζ| Re radQ ζ ≤ 2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Real

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-! ### A barrier lemma -/

/-- If `f f' ≤ K` whenever `0 < f < L`, then `f` grows at most like `√(f(a)₊² + 2K(r-a))`,
provided this stays below `L`. -/
theorem barrier {f f' : ℝ → ℝ} {a b K L : ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hK : ∀ r ∈ Icc a b, 0 < f r → f r < L → f r * f' r ≤ K) (hK0 : 0 ≤ K) (hL0 : 0 < L)
    (hL : max (f a) 0 ^ 2 + 2 * K * (b - a) < L ^ 2) :
    ∀ r ∈ Icc a b, f r ≤ Real.sqrt (max (f a) 0 ^ 2 + 2 * K * (r - a)) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  intro r₁ hr₁
  by_cases hpos : f r₁ ≤ 0
  · exact hpos.trans (Real.sqrt_nonneg _)
  push_neg at hpos
  -- the last time `c` before `r₁` where `f ≤ 0` (or `a`)
  obtain ⟨c, hc, hfc0, hfca, hcpos⟩ : ∃ c ∈ Icc a r₁, 0 ≤ f c ∧ f c ≤ max (f a) 0 ∧
      ∀ u ∈ Ioc c r₁, 0 < f u := by
    set Z := {u ∈ Icc a r₁ | f u ≤ 0}
    by_cases hZ : Z.Nonempty
    · have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_le hfc continuous_const)
      have hZb : BddAbove Z := ⟨r₁, fun u hu => hu.1.2⟩
      set c := sSup Z
      have hcZ : c ∈ Z := hZc.csSup_mem hZ hZb
      have hpos' : ∀ u ∈ Ioc c r₁, 0 < f u := by
        intro u hu
        by_contra hle
        push_neg at hle
        have : u ≤ c := le_csSup hZb ⟨⟨hcZ.1.1.trans hu.1.le, hu.2⟩, hle⟩
        exact absurd hu.1 (not_lt.2 this)
      have hcr : c < r₁ := lt_of_le_of_ne hcZ.1.2 (fun h => by
        have := hcZ.2
        rw [h] at this
        linarith)
      have hge : 0 ≤ f c := by
        have ht : Tendsto f (𝓝[>] c) (𝓝 (f c)) := hfc.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
        apply ge_of_tendsto ht
        filter_upwards [Ioc_mem_nhdsGT hcr] with u hu
        exact (hpos' u hu).le
      exact ⟨c, hcZ.1, hge, hcZ.2.trans (le_max_right _ _), hpos'⟩
    · have hall : ∀ u ∈ Icc a r₁, 0 < f u := by
        intro u hu
        by_contra hle
        push_neg at hle
        exact hZ ⟨u, hu, hle⟩
      have ha : a ∈ Icc a r₁ := ⟨le_rfl, hr₁.1⟩
      exact ⟨a, ha, (hall a ha).le, le_max_left _ _, fun u hu => hall u ⟨ha.1.trans hu.1.le,
        hu.2⟩⟩
  have hca : a ≤ c := hc.1
  set B := fun r : ℝ => max (f a) 0 ^ 2 + 2 * K * (r - a)
  -- on an interval after `c` where `f < L`, `f² - 2Kr` decreases
  have key : ∀ t ∈ Icc c r₁, (∀ u ∈ Ioo c t, f u < L) → f t ^ 2 ≤ B t := by
    intro t ht hlt
    have hanti : AntitoneOn (fun u => f u ^ 2 - 2 * K * u) (Icc c t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c t)
      · exact ((hfc.pow 2).sub (continuous_const.mul continuous_id)).continuousOn
      · intro u _
        exact ((((hf u).pow 2).sub ((hasDerivAt_id u).const_mul (2 * K))).congr_deriv
          (by simp) : HasDerivAt (fun u => f u ^ 2 - 2 * K * u)
            (2 * f u * f' u - 2 * K) u).hasDerivWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h1 : 0 < f u := hcpos u ⟨hu.1, hu.2.le.trans ht.2⟩
        have h2 := hK u ⟨hca.trans hu.1.le, (hu.2.le.trans ht.2).trans hr₁.2⟩ h1 (hlt u hu)
        nlinarith
    have := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only at this
    have hfa : f c ^ 2 ≤ max (f a) 0 ^ 2 := by
      apply pow_le_pow_left₀ hfc0 hfca
    show f t ^ 2 ≤ max (f a) 0 ^ 2 + 2 * K * (t - a)
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hca)]
  have hBle : ∀ t ∈ Icc c r₁, B t < L ^ 2 := by
    intro t ht
    have : B t ≤ max (f a) 0 ^ 2 + 2 * K * (b - a) := by
      show max (f a) 0 ^ 2 + 2 * K * (t - a) ≤ _
      nlinarith [mul_nonneg hK0 (sub_nonneg.2 (ht.2.trans hr₁.2))]
    linarith
  -- `f` stays below `L` after `c`
  have hbelow : ∀ u ∈ Icc c r₁, f u < L := by
    by_contra hne
    push_neg at hne
    set T' := {u ∈ Icc c r₁ | L ≤ f u}
    have hT'n : T'.Nonempty := hne
    have hT'c : IsClosed T' := isClosed_Icc.inter (isClosed_le continuous_const hfc)
    have hT'b : BddBelow T' := ⟨c, fun u hu => hu.1.1⟩
    set t₁ := sInf T'
    have ht₁ : t₁ ∈ T' := hT'c.csInf_mem hT'n hT'b
    have hlt : ∀ u ∈ Ioo c t₁, f u < L := by
      intro u hu
      by_contra hle
      push_neg at hle
      have : t₁ ≤ u := csInf_le hT'b ⟨⟨hu.1.le, hu.2.le.trans ht₁.1.2⟩, hle⟩
      exact absurd hu.2 (not_lt.2 this)
    have h1 := key t₁ ht₁.1 hlt
    have h2 := hBle t₁ ht₁.1
    have h3 : L ^ 2 ≤ f t₁ ^ 2 := pow_le_pow_left₀ hL0.le ht₁.2 2
    linarith
  have hfin := key r₁ ⟨hc.2, le_rfl⟩ (fun u hu => hbelow u ⟨hu.1.le, hu.2.le⟩)
  exact Real.le_sqrt_of_sq_le hfin

/-- The barrier lemma backwards in time. -/
theorem barrier_back {f f' : ℝ → ℝ} {a b K L : ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hK : ∀ r ∈ Icc a b, 0 < f r → f r < L → -K ≤ f r * f' r) (hK0 : 0 ≤ K) (hL0 : 0 < L)
    (hL : max (f b) 0 ^ 2 + 2 * K * (b - a) < L ^ 2) :
    ∀ r ∈ Icc a b, f r ≤ Real.sqrt (max (f b) 0 ^ 2 + 2 * K * (b - r)) := by
  set g := fun u => f (a + b - u)
  have hg : ∀ u, HasDerivAt g (-f' (a + b - u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => a + b - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (a + b)
    exact ((hf (a + b - u)).comp u h1).congr_deriv (by ring)
  have hgK : ∀ u ∈ Icc a b, 0 < g u → g u < L → g u * -f' (a + b - u) ≤ K := by
    intro u hu h1 h2
    have := hK (a + b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ h1 h2
    linarith
  have hga : g a = f b := by simp [g]
  have := barrier hg hgK hK0 hL0 (by rw [hga]; exact hL)
  intro r hr
  have h := this (a + b - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simp only [g, hga] at h
  have e : a + b - (a + b - r) = r := by ring
  rw [e] at h
  have e2 : a + b - r - a = b - r := by ring
  rwa [e2] at h

/-! ### Bounds on `radQ` -/

theorem radQ_re (ζ : ℂ) : (radQ ζ).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
  unfold radQ
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  rw [← add_div]
  congr 1
  ring

theorem radQ_im (ζ : ℂ) : (radQ ζ).im = 2 * ζ.im / ‖1 - ζ‖ ^ 2 := by
  unfold radQ
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  rw [div_sub_div_same]
  congr 1
  ring

theorem norm_one_sub_ge {ζ : ℂ} : 1 - ‖ζ‖ ≤ ‖1 - ζ‖ := by
  have := norm_sub_norm_le (1 : ℂ) ζ
  rwa [norm_one] at this

/-- `(1-|ζ|)|ζ| Re radQ ζ ≤ 2` in the disk. -/
theorem radial_bound {ζ : ℂ} (hζ : ‖ζ‖ < 1) : (1 - ‖ζ‖) * ‖ζ‖ * (radQ ζ).re ≤ 2 := by
  rw [radQ_re]
  have h0 : 0 < 1 - ‖ζ‖ := by linarith
  have h1 : (1 - ‖ζ‖) ^ 2 ≤ ‖1 - ζ‖ ^ 2 := pow_le_pow_left₀ h0.le norm_one_sub_ge 2
  have hn : 0 ≤ ‖ζ‖ := norm_nonneg _
  have h2 : 0 < ‖1 - ζ‖ ^ 2 := lt_of_lt_of_le (by positivity) h1
  rw [mul_div_assoc', div_le_iff₀ h2]
  have h3 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith
  have h4 : (1 - ‖ζ‖) * ‖ζ‖ * (1 - ‖ζ‖ ^ 2) = ‖ζ‖ * (1 + ‖ζ‖) * (1 - ‖ζ‖) ^ 2 := by ring
  rw [h4]
  have h5 : ‖ζ‖ * (1 + ‖ζ‖) ≤ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (1 - ‖ζ‖))]

/-- Angular speed in log coordinates for a positive angle. -/
theorem im_radQ_exp_pos {x θ : ℝ} (hx : x < 0) (hθ : θ ∈ Ioo 0 π) :
    0 ≤ (radQ (Complex.exp (x + θ * Complex.I))).im ∧
      (radQ (Complex.exp (x + θ * Complex.I))).im ≤ π / θ := by
  set ζ := Complex.exp (x + θ * Complex.I)
  have hρ : ‖ζ‖ = Real.exp x := by
    rw [Complex.norm_exp]
    simp
  have hρ1 : Real.exp x < 1 := Real.exp_lt_one_iff.2 hx
  have hρ0 : 0 < Real.exp x := Real.exp_pos x
  have him : ζ.im = Real.exp x * Real.sin θ := by
    rw [Complex.exp_im]
    simp
  have hre : ζ.re = Real.exp x * Real.cos θ := by
    rw [Complex.exp_re]
    simp
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hnorm : ‖1 - ζ‖ ^ 2 = 1 - 2 * Real.exp x * Real.cos θ + Real.exp x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hcos : Real.cos θ < 1 := by
    have := Real.sin_sq_add_cos_sq θ
    have : Real.cos θ ≠ 1 := fun h => by nlinarith
    exact lt_of_le_of_ne (Real.cos_le_one θ) this
  have hlow : 2 * Real.exp x * (1 - Real.cos θ) ≤ ‖1 - ζ‖ ^ 2 := by
    rw [hnorm]
    nlinarith [sq_nonneg (1 - Real.exp x)]
  have hpos : 0 < 2 * Real.exp x * (1 - Real.cos θ) := by
    have : 0 < 1 - Real.cos θ := by linarith
    positivity
  rw [radQ_im, him]
  constructor
  · positivity
  · rw [div_le_div_iff₀ (lt_of_lt_of_le hpos hlow) hθ.1]
    -- `θ sin θ ≤ π (1 - cos θ)` through the half angle
    have hu0 : 0 ≤ θ / 2 := by linarith [hθ.1]
    have hu1 : θ / 2 ≤ π / 2 := by linarith [hθ.2]
    have hj := Real.mul_le_sin hu0 hu1
    have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]
      ring_nf
    have hc2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h0 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
      rw [Real.cos_two_mul] at h0
      have h' := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    have hsu : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2])
    have hcu : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
    have hkey : θ * Real.sin θ ≤ π * (1 - Real.cos θ) := by
      rw [hs2, hc2]
      have hpi : 0 < π := Real.pi_pos
      have h1 : θ ≤ π * Real.sin (θ / 2) := by
        have := hj
        rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
        linarith
      have h2 : 0 ≤ θ := hθ.1.le
      nlinarith [mul_le_mul_of_nonneg_left hcu (mul_nonneg h2 hsu.le)]
    have h3 : 2 * (Real.exp x * Real.sin θ) * θ ≤ π * (2 * Real.exp x * (1 - Real.cos θ)) := by
      nlinarith
    calc 2 * (Real.exp x * Real.sin θ) * θ ≤ π * (2 * Real.exp x * (1 - Real.cos θ)) := h3
      _ ≤ π * ‖1 - ζ‖ ^ 2 := mul_le_mul_of_nonneg_left hlow Real.pi_pos.le

theorem radQ_conj (ζ : ℂ) : radQ (starRingEnd ℂ ζ) = starRingEnd ℂ (radQ ζ) := by
  unfold radQ
  simp [map_div₀]

/-- Angular speed in log coordinates for a negative angle. -/
theorem im_radQ_exp_neg {x θ : ℝ} (hx : x < 0) (hθ : θ ∈ Ioo (-π) 0) :
    (radQ (Complex.exp (x + θ * Complex.I))).im ≤ 0 ∧
      π / θ ≤ (radQ (Complex.exp (x + θ * Complex.I))).im := by
  have h := im_radQ_exp_pos hx (θ := -θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hc : Complex.exp (x + θ * Complex.I) =
      starRingEnd ℂ (Complex.exp (x + ((-θ : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [hc, radQ_conj, Complex.conj_im]
  constructor
  · linarith [h.1]
  · have : π / θ = -(π / -θ) := by rw [div_neg, neg_neg]
    rw [this]
    linarith [h.2]

/-- The radial field has norm at most `2/κ` at distance `κ` from the driver. -/
theorem norm_radField_le (W : Angle) (r : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 1) {κ : ℝ} (hκ : 0 < κ)
    (hd : κ ≤ ‖cis (W r.toNNReal) - ζ‖) : ‖radField W r ζ‖ ≤ 2 / κ := by
  set c := cis (W r.toNNReal)
  have hc : ‖c‖ = 1 := norm_cis _
  have hcc : cis (-W r.toNNReal) * c = 1 := by
    unfold c cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  have hq : radQ (ζ * cis (-W r.toNNReal)) = (c + ζ) / (c - ζ) := by
    unfold radQ
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      exact zero_ne_one hc
    have hcinv : cis (-W r.toNNReal) = c⁻¹ := eq_inv_of_mul_eq_one_left hcc
    rw [hcinv]
    field_simp
  unfold radField
  rw [hq, norm_mul, norm_div]
  have hcd : 0 < ‖c - ζ‖ := lt_of_lt_of_le hκ hd
  have hnum : ‖c + ζ‖ ≤ 2 := by
    calc ‖c + ζ‖ ≤ ‖c‖ + ‖ζ‖ := norm_add_le _ _
      _ ≤ 2 := by rw [hc]; linarith
  calc ‖ζ‖ * (‖c + ζ‖ / ‖c - ζ‖) ≤ 1 * (2 / κ) := by
        apply mul_le_mul hζ.le _ (by positivity) zero_le_one
        exact div_le_div₀ zero_le_two hnum hκ hd
    _ = 2 / κ := one_mul _

end IGBlueprint.Lib.N29_1
