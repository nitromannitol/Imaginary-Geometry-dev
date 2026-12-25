import IGBlueprint.Lib.PrintedHeightJumpMeet

/-! The local inverse of a conformal map of a half disk which extends across the real line. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedHeightJump.Wind
open IGBlueprint

/-- A map of a half disk whose Cayley transform extends across the real line as `exp (i G)` has a local
inverse near `0` which is real and increasing on the real line. -/
theorem extend {r1 : ℝ} (r10 : 0 < r1) {G S : ℂ → ℂ} (Gdiff : DifferentiableOn ℂ G (ball (0:ℂ) r1))
    (Gconj : ∀ z ∈ ball (0:ℂ) r1, G (conj z) = conj (G z))
    (Greal : ∀ x : ℝ, (x:ℂ) ∈ ball (0:ℂ) r1 → (G x).im = 0)
    (Gpos : 0 < (deriv G 0).re) (τ0' : Complex.exp (I * G 0) = -1)
    (Sim : ∀ u ∈ hd 0 r1, 0 < (S u).im)
    (ES : ∀ u ∈ hd 0 r1, I * (1 + Complex.exp (I * G u)) / (1 - Complex.exp (I * G u)) = S u) :
    ∃ ρ > 0, ∃ R : ℂ → ℂ, ContinuousOn R (kd 0 ρ) ∧ R 0 = 0 ∧
      (∀ z ∈ hd 0 ρ, R z ∈ hd 0 r1 ∧ S (R z) = z) ∧
      (∀ x ∈ Icc (-ρ) ρ, (R x).im = 0 ∧ |(R x).re| < r1) ∧
      StrictMonoOn (fun x : ℝ => (R x).re) (Icc (-ρ) ρ) := by
  set B : Set ℂ := ball (0:ℂ) r1 with hB
  set τ : ℂ → ℂ := fun z => Complex.exp (I * G z) with hτ
  have τd : DifferentiableOn ℂ τ B := (Gdiff.const_mul I).cexp
  have memB : ∀ x : ℝ, |x| < r1 → (x:ℂ) ∈ B := by
    intro x hx
    rw [hB, mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
    exact hx
  have τc : ∀ z ∈ B, ContinuousAt τ z := fun z hz =>
    (τd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
  have z0 : (0:ℂ) ∈ B := mem_ball_self r10
  have τ0 : τ 0 = -1 := τ0'
  -- the extension of `S`
  set E : ℂ → ℂ := fun z => I * (1 + τ z) / (1 - τ z) with hE
  have Gd : HasDerivAt G (deriv G 0) 0 := (Gdiff.differentiableAt
    (isOpen_ball.mem_nhds z0)).hasDerivAt
  have dE : HasDerivAt E (deriv G 0 / 2) 0 := by
    have dτ : HasDerivAt τ (τ 0 * (I * deriv G 0)) 0 := (Gd.const_mul I).cexp
    have num := (dτ.const_add 1).const_mul I
    have den := dτ.const_sub 1
    have q := num.div den (show (1:ℂ) - τ 0 ≠ 0 by rw [τ0]; norm_num)
    refine q.congr_deriv ?_
    rw [τ0]
    linear_combination (-(deriv G 0)/2) * I_mul_I
  have τne : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ B ∧ τ z ≠ 1 := by
    refine Filter.Eventually.and (isOpen_ball.mem_nhds z0) ?_
    exact (τc 0 z0).eventually_ne (by rw [τ0]; norm_num)
  have Ean : AnalyticAt ℂ E 0 := by
    have τa : AnalyticAt ℂ τ 0 := τd.analyticAt (isOpen_ball.mem_nhds z0)
    exact (analyticAt_const.mul (analyticAt_const.add τa)).div (analyticAt_const.sub τa)
      (by rw [τ0]; norm_num)
  have E0 : E 0 = 0 := by rw [hE]; simp [τ0]
  have dne : deriv G 0 / 2 ≠ 0 := by
    refine div_ne_zero (fun e => ?_) two_ne_zero
    rw [e, zero_re] at Gpos; exact lt_irrefl _ Gpos
  have Es : HasStrictDerivAt E (deriv G 0 / 2) 0 := by
    have := Ean.hasStrictDerivAt
    rwa [dE.deriv] at this
  set Φ := (Es.hasStrictFDerivAt_equiv dne).toOpenPartialHomeomorph E with hΦ
  have Φs : (0:ℂ) ∈ Φ.source :=
    (Es.hasStrictFDerivAt_equiv dne).mem_toOpenPartialHomeomorph_source
  have Φc : ⇑Φ = E := (Es.hasStrictFDerivAt_equiv dne).toOpenPartialHomeomorph_coe
  have Φ0 : Φ 0 = 0 := by rw [Φc, E0]
  have Φt : (0:ℂ) ∈ Φ.target := Φ0 ▸ Φ.map_source Φs
  have R0 : Φ.symm 0 = 0 := by
    have := Φ.left_inv Φs
    rwa [Φ0] at this
  -- `E` is real on the real line and increasing
  have Ereal : ∀ x : ℝ, |x| < r1 → τ x ≠ 1 → (E x).im = 0 := by
    intro x hx h1
    have n1 : ‖τ x‖ = 1 := by
      have g0 : (G x).im = 0 := Greal x (memB x hx)
      rw [hτ]; simp only
      rw [norm_exp]
      simp [g0]
    have : normSq (τ x) = 1 := by rw [normSq_eq_norm_sq, n1, one_pow]
    rw [normSq_apply] at this
    rw [hE]; simp only
    rw [div_im]
    simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
      zero_mul, one_mul, zero_sub, zero_add, sub_zero]
    rw [div_sub_div_same, div_eq_zero_iff]
    exact Or.inl (by linear_combination -this)
  have Edr : ∀ᶠ x : ℝ in 𝓝 0, 0 < (deriv E x).re := by
    have a : ContinuousAt (deriv E) 0 := Ean.deriv.continuousAt
    have b : ContinuousAt (fun x : ℝ => (deriv E x).re) 0 :=
      continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := deriv E) (f := fun x : ℝ => (x:ℂ)) (by simpa using a)
          continuous_ofReal.continuousAt)
    refine b.eventually_const_lt ?_
    show 0 < (deriv E ((0:ℝ):ℂ)).re
    rw [ofReal_zero, dE.deriv, show (deriv G 0 / 2).re = (deriv G 0).re / 2 by simp]
    linarith
  have Ean' : ∀ᶠ x : ℝ in 𝓝 0, AnalyticAt ℂ E x := by
    have := Ean.eventually_analyticAt
    exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).eventually this
  have good : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ B ∧ τ z ≠ 1 ∧ z ∈ Φ.source ∧ z ∈ ball (0:ℂ) r1 := by
    filter_upwards [τne, Φ.open_source.mem_nhds Φs, ball_mem_nhds (0:ℂ) r10] with z a b c
    exact ⟨a.1, a.2, b, c⟩
  obtain ⟨a, a0, ha⟩ : ∃ a > 0, ∀ x : ℝ, |x| ≤ a →
      (x:ℂ) ∈ Φ.source ∧ (E x).im = 0 ∧ 0 < (deriv E x).re ∧ AnalyticAt ℂ E x ∧ |x| < r1 := by
    have ev : ∀ᶠ x : ℝ in 𝓝 0, (x:ℂ) ∈ Φ.source ∧ (E x).im = 0 ∧ 0 < (deriv E x).re ∧
        AnalyticAt ℂ E x ∧ |x| < r1 := by
      have := (continuous_ofReal.tendsto' 0 0 ofReal_zero).eventually good
      filter_upwards [this, Edr, Ean'] with x g d an
      have xr : |x| < r1 := by
        have := g.2.2.2
        rwa [mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at this
      exact ⟨g.2.2.1, Ereal x xr g.2.1, d, an, xr⟩
    obtain ⟨b, b0, hb⟩ := Metric.eventually_nhds_iff.1 ev
    exact ⟨b/2, half_pos b0, fun x hx => hb (by
      rw [Real.dist_eq, sub_zero]; linarith)⟩
  set e : ℝ → ℝ := fun x => (E x).re with he'
  have ed : ∀ x : ℝ, |x| ≤ a → HasDerivAt e (deriv E x).re x := fun x hx =>
    (ha x hx).2.2.2.1.differentiableAt.hasDerivAt.real_of_complex
  have emono : StrictMonoOn e (Icc (-a) a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (ed x (abs_le.2 hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have xa : |x| ≤ a := abs_le.2 ⟨hx.1.le, hx.2.le⟩
    rw [(ed x xa).deriv]
    exact (ha x xa).2.2.1
  have e0 : e 0 = 0 := by simp [he', E0]
  have ea : e (-a) < 0 ∧ 0 < e a := by
    have m0 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, a0.le⟩
    refine ⟨?_, ?_⟩
    · have := emono (left_mem_Icc.2 (by linarith)) m0 (by linarith)
      rwa [e0] at this
    · have := emono m0 (right_mem_Icc.2 (by linarith)) a0
      rwa [e0] at this
  have realR : ∀ᶠ y : ℝ in 𝓝 0, ∃ x ∈ Icc (-a) a, e x = y ∧ Φ.symm y = x := by
    filter_upwards [Ioo_mem_nhds ea.1 ea.2] with y hy
    have cont : ContinuousOn e (Icc (-a) a) := fun x hx =>
      (ed x (abs_le.2 hx)).continuousAt.continuousWithinAt
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by linarith) cont ⟨hy.1.le, hy.2.le⟩
    have xa : |x| ≤ a := abs_le.2 hx
    have Ex : E x = y := Complex.ext hxy (ha x xa).2.1
    refine ⟨x, hx, hxy, ?_⟩
    have := Φ.left_inv (ha x xa).1
    rwa [Φc, Ex] at this
  have symc : ContinuousAt Φ.symm 0 := Φ.continuousAt_symm Φt
  have symt : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ Φ.target ∧ Φ.symm z ∈ B ∧ τ (Φ.symm z) ≠ 1 ∧
      Φ.symm z ∈ ball (0:ℂ) r1 := by
    have st : Tendsto Φ.symm (𝓝 0) (𝓝 0) := by
      have := symc.tendsto
      rwa [R0] at this
    filter_upwards [Φ.open_target.mem_nhds Φt, st.eventually good] with z a b
    exact ⟨a, b.1, b.2.1, b.2.2.2⟩
  obtain ⟨b1, b10, hb1⟩ := Metric.eventually_nhds_iff.1 symt
  obtain ⟨b2, b20, hb2⟩ := Metric.eventually_nhds_iff.1 realR
  set ρ : ℝ := min b1 b2 / 2 with hρ
  have ρ0 : 0 < ρ := by have := lt_min b10 b20; positivity
  have ρ1 : ρ < b1 := by
    have := min_le_left b1 b2; linarith
  have ρ2 : ρ < b2 := by
    have := min_le_right b1 b2; linarith
  have kb : ∀ z ∈ kd 0 ρ, dist z 0 < b1 := by
    intro z hz
    have : ‖z‖ ≤ ρ := by simpa using hz.2
    rw [dist_zero_right]; linarith
  have rr : ∀ x ∈ Icc (-ρ) ρ, ∃ y ∈ Icc (-a) a, e y = x ∧ Φ.symm x = y := by
    intro x hx
    refine hb2 ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hx).trans_lt ρ2
  refine ⟨ρ, ρ0, Φ.symm, ?_, R0, ?_, ?_, ?_⟩
  · exact fun z hz => (Φ.continuousAt_symm (hb1 (kb z hz)).1).continuousWithinAt
  · intro z hz
    obtain ⟨zt, wB, w1, wr⟩ := hb1 (kb z (hd_sub _ _ hz))
    set w := Φ.symm z with hw
    have Ew : E w = z := by
      have := Φ.right_inv zt
      rwa [Φc] at this
    have wr' : ‖w‖ < r1 := by rwa [mem_ball_zero_iff] at wr
    have mem : ∀ u : ℂ, 0 < u.im → ‖u‖ < r1 → u ∈ hd 0 r1 := fun u h1 h2 =>
      ⟨h1, by simpa using h2⟩
    have Eh : ∀ u ∈ hd 0 r1, E u = S u := ES
    have wim : 0 < w.im := by
      rcases lt_trichotomy w.im 0 with h' | h' | h'
      · exfalso
        have cm : conj w ∈ hd 0 r1 :=
          mem _ (by rw [conj_im]; linarith) (by rwa [RCLike.norm_conj])
        have c1 : conj (conj w) = w := conj_conj w
        have Gc : G w = conj (G (conj w)) := by
          have cB : conj w ∈ B := by
            rw [hB, mem_ball_zero_iff, RCLike.norm_conj]; exact wr'
          have := Gconj (conj w) cB
          rwa [c1] at this
        have τw : τ w = (conj (τ (conj w)))⁻¹ := by
          rw [hτ]; simp only
          rw [← exp_conj, ← Complex.exp_neg, map_mul, conj_I, Gc]
          congr 1; ring
        have τnz : τ (conj w) ≠ 0 := Complex.exp_ne_zero _
        have τ1 : τ (conj w) ≠ 1 := fun c => by
          rw [τw, c, map_one, inv_one] at w1; exact w1 rfl
        have Ec : E w = conj (E (conj w)) := by
          have n1 : (1:ℂ) - conj (τ (conj w)) ≠ 0 := by
            rw [sub_ne_zero]
            intro c
            exact τ1 (by rw [← conj_conj (τ (conj w)), ← c, map_one])
          have n2 : conj (τ (conj w)) ≠ 0 := (map_ne_zero _).2 τnz
          have n3 : conj (τ (conj w)) - 1 ≠ 0 := by
            rw [sub_ne_zero]; exact fun c => n1 (by rw [c, sub_self])
          rw [hE]; simp only
          rw [τw, map_div₀, map_mul, map_add, map_sub, conj_I, map_one]
          field_simp
          ring
        have := Sim _ cm
        rw [← Eh _ cm] at this
        have h2 : 0 < (E (conj w)).im := this
        have h3 : (E w).im = -(E (conj w)).im := by rw [Ec, conj_im]
        rw [Ew] at h3
        have := hz.1
        linarith
      · exfalso
        have wre : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [h'])
        have : |w.re| < r1 := (abs_re_le_norm w).trans_lt wr'
        have h1 := Ereal w.re this (by rwa [← wre])
        rw [← wre, Ew] at h1
        exact hz.1.ne' h1
      · exact h'
    have wh : w ∈ hd 0 r1 := mem w wim wr'
    exact ⟨wh, by rw [← Eh w wh, Ew]⟩
  · intro x hx
    obtain ⟨y, hy, _, e2⟩ := rr x hx
    rw [e2]
    refine ⟨ofReal_im _, ?_⟩
    rw [ofReal_re]
    exact (ha y (abs_le.2 hy)).2.2.2.2
  · intro x hx x' hx' lt
    obtain ⟨y, hy, e1, e2⟩ := rr x hx
    obtain ⟨y', hy', e1', e2'⟩ := rr x' hx'
    simp only [e2, e2', ofReal_re]
    exact (emono.lt_iff_lt hy hy').1 (by rw [e1, e1']; exact lt)

end IGBlueprint.PrintedHeightJump.Wind
