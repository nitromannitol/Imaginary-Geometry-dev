import IGBlueprint.Lib.PrintedP16CutoffK5Facts

/-!
# Components cut off by the path: the normalized chart maps tend to the identity (`K5`)

Write `h` for the normalized chart map at time `t` and `f x = h x / x`. Then `f` is bounded by `1`
and has no zero. By the quarter theorem `u = -log ‖f‖` is bounded near the circle, and it has the
boundary value `0` at good points. The Poisson formula makes `u x` small, of order `1 - ‖x‖` near
a good point; this controls the derivative of `f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

theorem k5 : K5 := by
  intro e F S t₀ hcut ht₀ Z hZ
  have hD0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  -- the circle near `Z` is good at time `t₀`
  obtain ⟨hZ1, r, hr, hrgood⟩ : ‖Z‖ ≤ 1 ∧ ∃ r > 0, ∀ Z' ∈ circle ∩ ball Z r,
      Z' ∈ good e F S t₀ := by
    rcases hZ with hZ | hZ
    · have hZ' := mem_D.1 hZ
      refine ⟨hZ'.le, 1 - ‖Z‖, sub_pos.2 hZ', fun W hW => absurd hW.2 ?_⟩
      rw [mem_ball, dist_eq_norm, not_lt]
      have h1 : ‖W‖ = 1 := mem_sphere_zero_iff_norm.1 hW.1
      have := norm_sub_norm_le W Z
      linarith
    · exact ⟨(mem_sphere_zero_iff_norm.1 hZ.1).le, good_open hcut ht₀ hZ⟩
  set ρ : ℝ := min (r / 4) (1 / 8) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρr : 4 * ρ ≤ r := by
    have := min_le_left (r / 4) (1 / 8 : ℝ)
    rw [← hρdef] at this
    linarith
  have hρ8 : ρ ≤ 1 / 8 := min_le_right _ _
  set W : Set ℂ := D ∩ ball Z ρ with hWdef
  have hWconv : Convex ℝ W := (convex_ball (0 : ℂ) 1).inter (convex_ball Z ρ)
  set x₁ : ℂ := ((1 - ρ / 2 : ℝ) : ℂ) * Z with hx₁def
  have hx₁n : ‖x₁‖ ≤ 1 - ρ / 2 := by
    rw [hx₁def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hZ1
  have hx₁D : x₁ ∈ D := mem_D.2 (lt_of_le_of_lt hx₁n (by linarith))
  have hx₁W : x₁ ∈ W := by
    refine ⟨hx₁D, ?_⟩
    have h1 : x₁ - Z = -(((ρ / 2 : ℝ) : ℂ) * Z) := by
      rw [hx₁def]
      push_cast
      ring
    rw [mem_ball, dist_eq_norm, h1, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hZ1) (by linarith)
  -- the measure of the bad set
  have hd0 : Tendsto (fun t => volume.real (badSet e F S t)) (𝓝[<] S) (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (k4_of k2 e F S hcut).2
  -- the main estimate on `f = h x / x`
  have key : ∀ ε > 0, ∀ᶠ t in 𝓝[<] S, t < S ∧ t₀ ≤ t ∧
      ∀ x ∈ W, ‖dslope (hmap e F t) 0 x - 1‖ < ε ∧ ‖deriv (dslope (hmap e F t) 0) x‖ < ε := by
    intro ε hε
    have hη : 0 < min (ε / 16) (1 : ℝ) := lt_min (by linarith) one_pos
    set η : ℝ := min (ε / 16) (1 : ℝ) with hηdef
    have hη1 : η ≤ 1 := min_le_right _ _
    have hηε : η ≤ ε / 16 := min_le_left _ _
    -- the size of `d`
    have hρ1 : 0 < ρ / 2 := by linarith
    set δ : ℝ := min (min 1 (η * ρ ^ 3 / 2)) (η * ρ / 16) with hδdef
    have hδ : 0 < δ :=
      lt_min (lt_min one_pos (by positivity)) (by positivity)
    have hev : ∀ᶠ t in 𝓝[<] S, volume.real (badSet e F S t) < δ := hd0.eventually_lt_const hδ
    filter_upwards [hev, Ioo_mem_nhdsLT ht₀, self_mem_nhdsWithin] with t htd ht0 htS
    have htS' : t < S := htS
    refine ⟨htS', ht0.1.le, ?_⟩
    obtain ⟨hhd, hhi, hh1, hh0, α, hα, hα'⟩ := hmap_facts hcut htS'
    obtain ⟨hfd, hf1, hfne, hf0, hmul, hflow⟩ := slope_facts hhd hhi hh1 hh0 hα hα'
    set h := hmap e F t with hhdef
    set f := dslope h 0 with hfdef
    set d := volume.real (badSet e F S t) with hddef
    have hdnn : 0 ≤ d := measureReal_nonneg
    have hd1 : d ≤ 1 := htd.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hdρ3 : d ≤ η * ρ ^ 3 / 2 := htd.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdρ : d ≤ η * ρ ^ 2 / 2 := by
      have : η * ρ ^ 3 ≤ η * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le (by linarith) (by norm_num)) hη.le
      linarith
    have hdρ' : d ≤ η * ρ / 16 := htd.le.trans (min_le_right _ _)
    set u : ℂ → ℝ := fun z => -Real.log ‖f z‖ with hu
    have huh : ∀ z ∈ D, HarmonicAt u z := fun z hz =>
      ((hfd.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_log_norm (hfne z hz)).neg
    have hunn : ∀ z ∈ D, 0 ≤ u z := fun z hz =>
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (hf1 z hz))
    have hα1 : α ≤ 1 := by
      have := hf1 0 hD0
      rwa [hf0, Complex.norm_real, Real.norm_of_nonneg hα.le] at this
    have hu0 : u 0 = -Real.log α := by
      simp only [hu, hf0, Complex.norm_real, Real.norm_of_nonneg hα.le]
    have hlog8 : Real.log 8 ≤ 21 / 10 := by
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      rw [h8]
      have := Real.log_two_lt_d9
      linarith
    set C : ℝ := Real.log 8 + u 0 with hCdef
    have huC : ∀ z ∈ D, 1 / 2 ≤ ‖z‖ → u z ≤ C := by
      intro z hz hz2
      have h2 := Real.log_le_log (by positivity) (hflow z hz hz2)
      rw [Real.log_div hα.ne' (by norm_num)] at h2
      simp only [hCdef, hu0]
      simp only [hu]
      linarith
    have hBm := measurableSet_badSet hcut htS'
    have hBs : badSet e F S t ⊆ Ico 0 (2 * π) := fun v hv => hv.1
    have hlim : ∀ θ ∈ Ico 0 (2 * π), θ ∉ badSet e F S t →
        Tendsto (fun r : ℝ => u ((r : ℂ) * cis θ)) (𝓝[<] 1) (𝓝 0) := by
      intro θ hθ hθb
      have hgood : cis θ ∈ good e F S t := by
        by_contra hcon
        exact hθb ⟨hθ, hcon⟩
      obtain ⟨y, hy, hty⟩ := good_lim hcut htS' hgood
      have hpath : Tendsto (fun r : ℝ => (r : ℂ) * cis θ) (𝓝[<] 1) (𝓝[D] cis θ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous fun r : ℝ => (r : ℂ) * cis θ := by fun_prop
          have := hc.tendsto 1
          rw [Complex.ofReal_one, one_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
          refine mem_D.2 ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, norm_cis_one, mul_one]
          exact hs.2
      have h1 : Tendsto (fun r : ℝ => ‖h ((r : ℂ) * cis θ)‖) (𝓝[<] 1) (𝓝 1) :=
        hy ▸ (hty.comp hpath).norm
      have h2 : Tendsto (fun r : ℝ => ‖f ((r : ℂ) * cis θ)‖) (𝓝[<] 1) (𝓝 1) := by
        have hr1 : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
        have h3 := h1.div hr1 one_ne_zero
        rw [div_one] at h3
        refine h3.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
        show ‖h ((s : ℂ) * cis θ)‖ / s = ‖f ((s : ℂ) * cis θ)‖
        rw [← hmul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
          norm_cis_one, mul_one, mul_div_cancel_left₀ _ hs.1.ne']
      have := (h2.log one_ne_zero).neg
      rwa [Real.log_one, neg_zero] at this
    -- at the origin
    have hzero : u 0 ≤ d := by
      have hP : ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ θ ∈ badSet e F S t,
          poissonKernel 0 0 ((s : ℂ) * cis θ) ≤ 1 := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs θ _
        simp only [poissonKernel_def, sub_zero, norm_zero, zero_pow two_ne_zero]
        exact div_self_le_one _
      have := two_pi_mul_le huh hunn huC hBm hBs hlim hD0 zero_le_one hP
      rw [one_mul, ← hddef, hCdef] at this
      have hpi := Real.pi_gt_three
      have h0 := hunn 0 hD0
      have h1 : u 0 * (2 * π - d) ≤ Real.log 8 * d := by nlinarith
      have h2 : u 0 * 5 ≤ u 0 * (2 * π - d) := mul_le_mul_of_nonneg_left (by linarith) h0
      have h3 : Real.log 8 * d ≤ 21 / 10 * d := mul_le_mul_of_nonneg_right hlog8 hdnn
      linarith
    have hC5 : C ≤ π := by
      have := Real.pi_gt_d2
      simp only [hCdef]
      linarith
    -- near `Z`
    have hnear : ∀ x ∈ D ∩ ball Z (2 * ρ), u x ≤ 2 / ρ ^ 2 * d * (1 - ‖x‖) := by
      intro x hx
      have hx1 := mem_D.1 hx.1
      have hxZ : ‖x - Z‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hx.2
      set M : ℝ := 2 * (1 - ‖x‖) / ρ ^ 2 with hMdef
      have hM : 0 ≤ M := div_nonneg (by linarith) (sq_nonneg _)
      have hP : ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ θ ∈ badSet e F S t,
          poissonKernel 0 x ((s : ℂ) * cis θ) ≤ M := by
        filter_upwards [Ioo_mem_nhdsLT (show max (1 - ρ) ‖x‖ < 1 from
          max_lt (by linarith) hx1)] with s hs θ hθ
        have hs1 : 1 - ρ < s := (le_max_left _ _).trans_lt hs.1
        have hsx : ‖x‖ < s := (le_max_right _ _).trans_lt hs.1
        have hs0 : 0 ≤ s := (norm_nonneg x).trans hsx.le
        have hsn : ‖(s : ℂ) * cis θ‖ = s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_cis_one, mul_one]
        have hfar : r ≤ ‖cis θ - Z‖ := by
          by_contra hcon
          have hmem : cis θ ∈ circle ∩ ball Z r :=
            ⟨cis_on_circle θ, by rw [mem_ball, dist_eq_norm]; exact not_le.1 hcon⟩
          exact hθ.2 (k3 e F S t₀ t hcut ht0.1.le htS' (hrgood _ hmem))
        have hstep : ‖cis θ - (s : ℂ) * cis θ‖ = 1 - s := by
          have : cis θ - (s : ℂ) * cis θ = ((1 - s : ℝ) : ℂ) * cis θ := by
            push_cast
            ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2]),
            norm_cis_one, mul_one]
        have hdist : ρ ≤ ‖(s : ℂ) * cis θ - x‖ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (cis θ) ((s : ℂ) * cis θ) Z
          have h2 := norm_sub_le_norm_sub_add_norm_sub ((s : ℂ) * cis θ) x Z
          rw [hstep] at h1
          linarith
        simp only [poissonKernel_def, sub_zero, hsn, hMdef]
        have hn := norm_nonneg x
        refine div_le_div₀ (by linarith) ?_ (pow_pos hρ 2) (pow_le_pow_left₀ hρ.le hdist 2)
        nlinarith [hs.2]
      have := two_pi_mul_le huh hunn huC hBm hBs hlim hx.1 hM hP
      rw [← hddef] at this
      have h1 : M * C * d ≤ M * π * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC5 hM) hdnn
      have h2 : 2 * π * u x ≤ 2 * π * (M * d / 2) := by
        refine this.trans (h1.trans_eq ?_)
        ring
      have h3 := le_of_mul_le_mul_left h2 Real.two_pi_pos
      have h4 : 0 ≤ d / ρ ^ 2 * (1 - ‖x‖) :=
        mul_nonneg (div_nonneg hdnn (sq_nonneg _)) (by linarith)
      have h5 : M * d / 2 = d / ρ ^ 2 * (1 - ‖x‖) := by
        rw [hMdef]
        ring
      have h6 : 2 / ρ ^ 2 * d * (1 - ‖x‖) = 2 * (d / ρ ^ 2 * (1 - ‖x‖)) := by ring
      linarith
    have h1f : ∀ x ∈ D, 1 - ‖f x‖ ≤ u x := by
      intro x hx
      have h2 := Real.log_le_sub_one_of_pos (norm_pos_iff.2 (hfne x hx))
      simp only [hu]
      linarith
    -- the derivative
    have hder : ∀ x ∈ W, ‖deriv f x‖ ≤ 8 * η := by
      intro x hx
      have hx1 := mem_D.1 hx.1
      set s : ℝ := min (1 - ‖x‖) ρ with hsdef
      have hs : 0 < s := lt_min (by linarith) hρ
      have hsub : ball x s ⊆ D := by
        intro w hw
        refine mem_D.2 ?_
        have h2 : ‖w - x‖ < 1 - ‖x‖ := by
          have := (mem_ball.1 hw).trans_le (min_le_left _ _)
          rwa [dist_eq_norm] at this
        have := norm_sub_norm_le w x
        linarith
      have hx2 : x ∈ D ∩ ball Z (2 * ρ) :=
        ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
      have hux : u x ≤ η * (1 - ‖x‖) := by
        refine (hnear x hx2).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ 2)]
        linarith
      have hM : 1 - ‖f x‖ < 2 * η * s := by
        have h3 : u x ≤ η * s := by
          rw [hsdef, mul_min_of_nonneg _ _ hη.le]
          refine le_min hux ((hnear x hx2).trans ?_)
          have h4 : 2 / ρ ^ 2 * d * (1 - ‖x‖) ≤ 2 / ρ ^ 2 * d := by
            refine mul_le_of_le_one_right (mul_nonneg (by positivity) hdnn) ?_
            linarith [norm_nonneg x]
          refine h4.trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hρ 2)]
          linarith
        have h6 : 0 < η * s := mul_pos hη hs
        linarith [h1f x hx.1]
      have h7 := norm_deriv_le_of_near hs (hfd.mono hsub) (fun w hw => hf1 w (hsub hw)) hM
      refine h7.trans_eq ?_
      field_simp
      ring
    -- the value
    have hval : ∀ x ∈ W, ‖f x - 1‖ < ε := by
      intro x hx
      have hα2 : 1 - α ≤ d := by
        have h2 := Real.log_le_sub_one_of_pos hα
        have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hα)
        have h4 : 1 - α ≤ -Real.log α := by linarith
        rw [← hu0] at h4
        exact h4.trans hzero
      have hx₁lt : ‖x₁‖ < 1 := mem_D.1 hx₁D
      have h5 : ‖f x₁ - α‖ ≤ 2 * (η * ρ / 8) * ‖x₁‖ / (1 - ‖x₁‖) := by
        refine norm_sub_le_of_zero hfd hf1 hf0 ?_ (by positivity) hx₁D
        have : 0 < η * ρ := mul_pos hη hρ
        linarith
      have h6 : ‖f x₁ - α‖ ≤ η / 2 := by
        refine h5.trans ?_
        rw [div_le_iff₀ (by linarith)]
        have h7 : 2 * (η * ρ / 8) * ‖x₁‖ ≤ 2 * (η * ρ / 8) :=
          mul_le_of_le_one_right (by positivity) hx₁lt.le
        have h8 : η / 2 * (ρ / 2) ≤ η / 2 * (1 - ‖x₁‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h9 : ‖f x - f x₁‖ ≤ 8 * η * ‖x - x₁‖ :=
        hWconv.norm_image_sub_le_of_norm_deriv_le
          (fun w hw => hfd.differentiableAt (isOpen_ball.mem_nhds hw.1)) hder hx₁W hx
      have h10 : ‖x - x₁‖ ≤ 1 / 4 := by
        have h11 := mem_ball.1 hx.2
        have h12 := mem_ball.1 hx₁W.2
        have h13 := dist_triangle_right x x₁ Z
        rw [← dist_eq_norm]
        linarith
      have h14 : ‖(α : ℂ) - 1‖ ≤ d := by
        rw [show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonpos (by linarith)]
        linarith
      have h15 : d ≤ η / 16 := by
        have : η * ρ / 16 ≤ η / 16 := by
          have := mul_le_of_le_one_right hη.le (show ρ ≤ 1 by linarith)
          linarith
        exact hdρ'.trans this
      have h16 : ‖f x - 1‖ ≤ ‖f x - f x₁‖ + ‖f x₁ - α‖ + ‖(α : ℂ) - 1‖ := by
        have := norm_add₃_le (a := f x - f x₁) (b := f x₁ - α) (c := (α : ℂ) - 1)
        rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this
      have h17 : 8 * η * ‖x - x₁‖ ≤ 8 * η * (1 / 4) :=
        mul_le_mul_of_nonneg_left h10 (by positivity)
      linarith
    exact fun x hx => ⟨hval x hx, lt_of_le_of_lt (hder x hx) (by linarith)⟩
  -- the three clauses
  set σ : ℝ := ρ / 4 with hσdef
  have hσ : 0 < σ := by positivity
  have hsubW : ball Z σ ∩ D ⊆ W := fun x hx =>
    ⟨hx.2, ball_subset_ball (by linarith) hx.1⟩
  have hclose : ∀ t < S, ∀ x ∈ W, hmap e F t x - x = x * (dslope (hmap e F t) 0 x - 1) := by
    intro t ht x _
    obtain ⟨hhd, hhi, hh1, hh0, α, hα, hα'⟩ := hmap_facts hcut ht
    obtain ⟨-, -, -, -, hmul, -⟩ := slope_facts hhd hhi hh1 hh0 hα hα'
    rw [mul_sub, hmul, mul_one]
  have hsmall : ∀ t < S, ∀ x ∈ W, ∀ ε : ℝ, ‖dslope (hmap e F t) 0 x - 1‖ < ε →
      ‖hmap e F t x - x‖ < ε := by
    intro t ht x hx ε h
    rw [hclose t ht x hx, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (mem_D.1 hx.1).le) h
  refine ⟨ball Z σ, ball_mem_nhds Z hσ, ?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key ε hε] with t ht x hx
    rw [dist_comm, dist_eq_norm, id]
    exact hsmall t ht.1 x (hsubW hx) ε (ht.2.2 x (hsubW hx)).1
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [key (ε / 2) (by linarith)] with t ht x hx
    have hxW := hsubW hx
    obtain ⟨hhd, hhi, hh1, hh0, α, hα, hα'⟩ := hmap_facts hcut ht.1
    obtain ⟨hfd, -, -, -, hmul, -⟩ := slope_facts hhd hhi hh1 hh0 hα hα'
    have hfx := (hfd.differentiableAt (isOpen_ball.mem_nhds hxW.1)).hasDerivAt
    have hder : deriv (hmap e F t) x
        = dslope (hmap e F t) 0 x + x * deriv (dslope (hmap e F t) 0) x := by
      have h1 := (hasDerivAt_id x).mul hfx
      have h2 : (fun w => id w * dslope (hmap e F t) 0 w) = hmap e F t := funext hmul
      rw [show (id * dslope (hmap e F t) 0) = hmap e F t from h2] at h1
      rw [h1.deriv, one_mul, id]
    rw [dist_comm, dist_eq_norm, hder]
    have h3 := (ht.2.2 x hxW).1
    have h4 := (ht.2.2 x hxW).2
    have h5 : ‖x * deriv (dslope (hmap e F t) 0) x‖ ≤ ‖deriv (dslope (hmap e F t) 0) x‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_D.1 hxW.1).le
    have h6 := norm_add_le (dslope (hmap e F t) 0 x - 1) (x * deriv (dslope (hmap e F t) 0) x)
    rw [sub_add_eq_add_sub] at h6
    linarith
  · filter_upwards [key (σ / 2) (by positivity)] with t ht
    obtain ⟨htS, ht0, hW⟩ := ht
    obtain ⟨hhd, hhi, hh1, hh0, α, hα, hα'⟩ := hmap_facts hcut htS
    set h := hmap e F t with hhdef
    have hhW : ∀ x ∈ W, ‖h x - x‖ < σ / 2 := fun x hx =>
      hsmall t htS x hx (σ / 2) (hW x hx).1
    have hgood : ∀ Z' ∈ circle ∩ ball Z ρ, Z' ∈ good e F S t := fun Z' hZ' =>
      k3 e F S t₀ t hcut ht0 htS (hrgood _ ⟨hZ'.1, ball_subset_ball (by linarith) hZ'.2⟩)
    have hWopen : IsOpen W := isOpen_ball.inter isOpen_ball
    have himopen : IsOpen (h '' W) := by
      rw [Metric.isOpen_iff]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 hWopen x hx
      have hsubD : ball x s ⊆ D := hsub.trans inter_subset_left
      have hne : deriv h x ≠ 0 :=
        QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hhd hhi hx.1
      refine ⟨s * ‖deriv h x‖ / 4, by have := norm_pos_iff.2 hne; positivity, ?_⟩
      exact (IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk hs (hhd.mono hsubD)
        (hhi.mono hsubD)).trans (image_mono hsub)
    -- limits of preimages
    have hlimit : ∀ y : ℂ, ∀ v : ℕ → ℂ, Tendsto v atTop (𝓝 y) →
        (∀ n, v n ∈ h '' W ∧ ‖v n - Z‖ < σ) →
        ∃ x : ℂ, ‖x‖ ≤ 1 ∧ ‖x - Z‖ < ρ ∧ ∃ z : ℕ → ℂ, (∀ n, z n ∈ W) ∧
          Tendsto z atTop (𝓝 x) ∧ Tendsto (fun n => h (z n)) atTop (𝓝 y) := by
      intro y v hv hvW
      choose z hzW hzv using fun n => (hvW n).1
      have hzZ : ∀ n, z n ∈ closedBall (0 : ℂ) 1 ∩ closedBall Z (2 * σ) := by
        intro n
        refine ⟨mem_closedBall_zero_iff.2 (mem_D.1 (hzW n).1).le, ?_⟩
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hhW _ (hzW n)
        rw [hzv n, norm_sub_rev] at h1
        have h2 := norm_sub_le_norm_sub_add_norm_sub (z n) (v n) Z
        linarith [(hvW n).2]
      obtain ⟨x, hx, φ, hφ, hxlim⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_right
        isClosed_closedBall).tendsto_subseq hzZ
      have hxZ : ‖x - Z‖ ≤ 2 * σ := by
        have := mem_closedBall.1 hx.2
        rwa [dist_eq_norm] at this
      refine ⟨x, mem_closedBall_zero_iff.1 hx.1, by linarith, z ∘ φ, fun n => hzW _, hxlim, ?_⟩
      exact (hv.comp hφ.tendsto_atTop).congr fun n => (hzv (φ n)).symm
    have hinside : ∀ x : ℂ, ‖x‖ < 1 → ‖x - Z‖ < ρ → x ∈ W := fun x h1 h2 =>
      ⟨mem_D.2 h1, by rwa [mem_ball, dist_eq_norm]⟩
    have hatcircle : ∀ x : ℂ, ‖x‖ = 1 → ‖x - Z‖ < ρ →
        x ∈ good e F S t ∧ ∃ y' : ℂ, ‖y'‖ = 1 ∧ Tendsto h (𝓝[D] x) (𝓝 y') := by
      intro x h1 h2
      have hxg : x ∈ good e F S t := hgood x
        ⟨mem_sphere_zero_iff_norm.2 h1, by rwa [mem_ball, dist_eq_norm]⟩
      exact ⟨hxg, good_lim hcut htS hxg⟩
    have hcover : ball Z σ ∩ D ⊆ h '' W := by
      have hpre : IsPreconnected (ball Z σ ∩ D) :=
        ((convex_ball Z σ).inter (convex_ball (0 : ℂ) 1)).isPreconnected
      refine hpre.subset_of_closure_inter_subset himopen ?_ ?_
      · set y₀ : ℂ := ((1 - σ / 4 : ℝ) : ℂ) * Z with hy₀
        have hσ1 : σ ≤ 1 / 32 := by linarith
        have hy₀n : ‖y₀‖ ≤ 1 - σ / 4 := by
          rw [hy₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact mul_le_of_le_one_right (by linarith) hZ1
        have hy₀Z : ‖y₀ - Z‖ ≤ σ / 4 := by
          have h1 : y₀ - Z = -(((σ / 4 : ℝ) : ℂ) * Z) := by
            rw [hy₀]
            push_cast
            ring
          rw [h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact mul_le_of_le_one_right (by linarith) hZ1
        have hy₀W : y₀ ∈ W := hinside y₀ (lt_of_le_of_lt hy₀n (by linarith))
          (lt_of_le_of_lt hy₀Z (by linarith))
        have hsm := hhW _ hy₀W
        refine ⟨h y₀, ⟨?_, ?_⟩, mem_image_of_mem h hy₀W⟩
        · rw [mem_ball, dist_eq_norm]
          have := norm_sub_le_norm_sub_add_norm_sub (h y₀) y₀ Z
          linarith
        · exact mem_D.2 (hh1 _ hy₀W.1)
      · rintro y ⟨hcl, hyZ, hyD⟩
        have hyZ' : ‖y - Z‖ < σ := by rwa [mem_ball, dist_eq_norm] at hyZ
        obtain ⟨v, hv, hvlim⟩ :=
          mem_closure_iff_seq_limit.1 (isOpen_ball.inter_closure ⟨hyZ, hcl⟩)
        obtain ⟨x, hx1, hxZ, z, hzW, hzlim, hzy⟩ := hlimit y v hvlim fun n =>
          ⟨(hv n).2, by rw [← dist_eq_norm]; exact mem_ball.1 (hv n).1⟩
        rcases lt_or_eq_of_le hx1 with hlt | heq
        · have hxW := hinside x hlt hxZ
          have h1 : Tendsto (fun n => h (z n)) atTop (𝓝 (h x)) :=
            (hhd.differentiableAt (isOpen_ball.mem_nhds hxW.1)).continuousAt.tendsto.comp hzlim
          exact ⟨x, hxW, tendsto_nhds_unique h1 hzy⟩
        · obtain ⟨-, y', hy', hty⟩ := hatcircle x heq hxZ
          have h1 : Tendsto z atTop (𝓝[D] x) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzlim
              (Eventually.of_forall fun n => (hzW n).1)
          have h2 := mem_D.1 hyD
          rw [tendsto_nhds_unique hzy (hty.comp h1), hy'] at h2
          exact absurd h2 (lt_irrefl _)
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · exact image_mono inter_subset_left (hcover ⟨hy.1, hy.2⟩)
    · have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy.2
      have hyZ : ‖y - Z‖ < σ := by
        have := mem_ball.1 hy.1
        rwa [dist_eq_norm] at this
      set v : ℕ → ℂ := fun n => ((1 - 1 / (n + 2) : ℝ) : ℂ) * y with hvdef
      have hvlim : Tendsto v atTop (𝓝 y) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2)) atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine this.congr fun n => ?_
          simp only [Function.comp]
          push_cast
          ring
        rw [sub_zero] at h1
        have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const y
        rwa [Complex.ofReal_one, one_mul] at h2
      have hvD : ∀ n, v n ∈ D := by
        intro n
        refine mem_D.2 ?_
        have h1 : (1 : ℝ) / (n + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [n.cast_nonneg (α := ℝ)]
        have h2 : (0 : ℝ) < 1 / (n + 2) := by positivity
        rw [hvdef]
        simp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hy1, mul_one]
        linarith
      have hvZ : ∀ᶠ n in atTop, ‖v n - Z‖ < σ :=
        (hvlim.sub_const Z).norm.eventually_lt_const hyZ
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hvZ
      have hv' : ∀ n, v (n + n₀) ∈ h '' W ∧ ‖v (n + n₀) - Z‖ < σ := fun n => by
        have h1 := hn₀ (n + n₀) (Nat.le_add_left _ _)
        exact ⟨hcover ⟨by rwa [mem_ball, dist_eq_norm], hvD _⟩, h1⟩
      obtain ⟨x, hx1, hxZ, z, hzW, hzlim, hzy⟩ :=
        hlimit y _ (hvlim.comp (tendsto_add_atTop_nat n₀)) hv'
      rcases lt_or_eq_of_le hx1 with hlt | heq
      · have hxW := hinside x hlt hxZ
        have h1 : Tendsto (fun n => h (z n)) atTop (𝓝 (h x)) :=
          (hhd.differentiableAt (isOpen_ball.mem_nhds hxW.1)).continuousAt.tendsto.comp hzlim
        have h2 := tendsto_nhds_unique hzy h1
        have h3 := hh1 x hxW.1
        rw [← h2, hy1] at h3
        exact absurd h3 (lt_irrefl _)
      · obtain ⟨hxg, y', -, hty⟩ := hatcircle x heq hxZ
        have h1 : Tendsto z atTop (𝓝[D] x) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzlim
            (Eventually.of_forall fun n => (hzW n).1)
        have h2 := tendsto_nhds_unique hzy (hty.comp h1)
        exact ⟨x, hxg, h2 ▸ hty⟩

end IGBlueprint.PrintedIV.Cutoff
