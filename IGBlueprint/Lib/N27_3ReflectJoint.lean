import IGBlueprint.Lib.N27_3JointDefs

/-! Step A4 of `indexedJoint` (27.3): the joint chart reflects into the reciprocal
disk and, inverted by the opening, gives a flat launch at the origin. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The inverse of the opening map is holomorphic off its pole. -/
private theorem differentiableAt_inv (o : Opening) {v : ℂ} (hv : v ≠ o.poleImage) :
    DifferentiableAt ℂ o.inv v := by
  have h1 : DifferentiableAt ℂ (fun v => v * star o.z - o.poleImage * o.z) v := by fun_prop
  have h2 : DifferentiableAt ℂ (fun v => v - o.poleImage) v := by fun_prop
  exact h1.div h2 (sub_ne_zero.2 hv)

private theorem hasDerivAt_inv (o : Opening) {v : ℂ} (hv : v ≠ o.poleImage) :
    HasDerivAt o.inv (o.poleImage * (o.z - star o.z) / (v - o.poleImage) ^ 2) v := by
  have h1 : HasDerivAt (fun v => v * star o.z - o.poleImage * o.z) (star o.z) v := by
    simpa using ((hasDerivAt_id v).mul_const (star o.z)).sub_const (o.poleImage * o.z)
  have h2 : HasDerivAt (fun v => v - o.poleImage) 1 v := by
    simpa using (hasDerivAt_id v).sub_const o.poleImage
  have h := h1.div h2 (sub_ne_zero.2 hv)
  have hfun : o.inv = (fun v => v * star o.z - o.poleImage * o.z) /
      fun v => v - o.poleImage := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  ring

private theorem norm_poleImage (o : Opening) (hz : 0 < o.z.im) : ‖o.poleImage‖ = 1 := by
  have h0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hn : ‖o.z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  unfold Opening.poleImage cis
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_star,
    div_self hn]

/-- The imaginary part of the inverse opening, in the variable `v / pole`. -/
private theorem im_inv (o : Opening) (hz : 0 < o.z.im) {v : ℂ} (hv : v ≠ o.poleImage) :
    (o.inv v).im = o.z.im * (1 - Complex.normSq v) /
      Complex.normSq (v - o.poleImage) := by
  have hP := norm_poleImage o hz
  have hP0 : o.poleImage ≠ 0 := fun h => by simp [h] at hP
  have hPn : Complex.normSq o.poleImage = 1 := by
    rw [Complex.normSq_eq_norm_sq, hP, one_pow]
  set u : ℂ := v / o.poleImage with hu
  have hvu : v = u * o.poleImage := by rw [hu, div_mul_cancel₀ _ hP0]
  have hu1 : u - 1 ≠ 0 := by
    intro h
    apply hv
    rw [hvu, sub_eq_zero.1 h, one_mul]
  have hinv : o.inv v = (u * star o.z - o.z) / (u - 1) := by
    have hne : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
    unfold Opening.inv
    rw [div_eq_div_iff hne hu1, hvu]
    ring
  have hnu : Complex.normSq v = Complex.normSq u := by
    rw [hvu, map_mul, hPn, mul_one]
  have hnd : Complex.normSq (v - o.poleImage) = Complex.normSq (u - 1) := by
    rw [show v - o.poleImage = (u - 1) * o.poleImage by rw [hvu]; ring, map_mul, hPn,
      mul_one]
  rw [hinv, hnu, hnd, Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem reflectJoint : FlatTransition := by
  intro b s f o hb hd hi hm hp hlim hz
  obtain ⟨r₀, hr₀, G, hG, hGe, hG1, d, hd0, hGd⟩ := N27_1.WallReflect hb hd hi hm hp
  obtain ⟨hF, hFi, -, hFm⟩ := N27_1.WallDisk hb hd hi hm
  have hHo : IsOpen (IGBlueprint.H : Set ℂ) :=
    isOpen_lt continuous_const Complex.continuous_im
  set c : ℂ := cis o.a.w with hc
  have hcn : ‖c‖ = 1 := by rw [hc]; exact Complex.norm_exp_ofReal_mul_I _
  have hc0 : c ≠ 0 := fun h => by simp [h] at hcn
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hsz : star o.z ≠ 0 := star_ne_zero.2 hz0
  have hzz : o.z - star o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [Complex.star_def] at this
    linarith
  have hPc : o.poleImage = c * star o.z / o.z := rfl
  have hPn := norm_poleImage o hz
  have hcP : c ≠ o.poleImage := by
    intro h
    rw [hPc, eq_div_iff hz0] at h
    exact hzz (sub_eq_zero.2 (mul_left_cancel₀ hc0 h))
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₀ := mem_ball_self hr₀
  have hGc0 : ContinuousAt G 0 := (hG.differentiableAt (isOpen_ball.mem_nhds h0b)).continuousAt
  have hG0 : G 0 = c := by
    have hne : (𝓝[IGBlueprint.H] (0 : ℂ)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.1
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · change 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
        simp [hε]
      · rw [dist_eq_norm, zero_sub, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
    have h1 : Tendsto G (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 (G 0)) :=
      hGc0.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto G (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 c) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0b)] with w hw hwb
      exact (hGe ⟨hwb, hw⟩).symm
    exact tendsto_nhds_unique h1 h2
  set F : ℂ → ℂ := fun w => if w ∈ IGBlueprint.H then (b.jCoord s ∘ f) w else G w with hFdef
  set q : ℂ → ℂ := o.inv ∘ F with hqdef
  have hFH : ∀ w ∈ IGBlueprint.H, F w = (b.jCoord s ∘ f) w := fun w hw => if_pos hw
  have hFG : ∀ w ∈ ball (0 : ℂ) r₀, F w = G w := by
    intro w hw
    by_cases h : w ∈ IGBlueprint.H
    · rw [hFH w h, hGe ⟨hw, h⟩]
    · exact if_neg h
  have hF0 : F 0 = c := by rw [hFG 0 h0b, hG0]
  have hFdH : ∀ w ∈ IGBlueprint.H, DifferentiableAt ℂ F w := by
    intro w hw
    refine (hF.differentiableAt (hHo.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [hHo.mem_nhds hw] with y hy using hFH y hy
  have hFdb : ∀ w ∈ ball (0 : ℂ) r₀, DifferentiableAt ℂ F w := by
    intro w hw
    refine (hG.differentiableAt (isOpen_ball.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hFG y hy
  have hFP : ∀ w ∈ IGBlueprint.H, F w ≠ o.poleImage := by
    intro w hw h
    have h1 := hFm hw
    rw [mem_ball_zero_iff, ← hFH w hw, h, hPn] at h1
    exact lt_irrefl _ h1
  have hq0 : q 0 = 0 := by
    change o.inv (F 0) = 0
    rw [hF0]
    unfold Opening.inv
    rw [hPc, div_mul_cancel₀ _ hz0, sub_self, zero_div]
  have hF0P : F 0 ≠ o.poleImage := by rw [hF0]; exact hcP
  have hqd0 : DifferentiableAt ℂ q 0 :=
    (differentiableAt_inv o hF0P).comp 0 (hFdb 0 h0b)
  have hFd0 : deriv F 0 = (d : ℂ) * Complex.I * c := by
    have : F =ᶠ[𝓝 (0 : ℂ)] G := by
      filter_upwards [isOpen_ball.mem_nhds h0b] with y hy using hFG y hy
    rw [this.deriv_eq, hGd, hG0]
  set m : ℝ := d * Complex.normSq o.z / (2 * o.z.im) with hmdef
  have hm0 : 0 < m := by
    have := Complex.normSq_pos.2 hz0
    positivity
  have hderiv0 : deriv q 0 = (m : ℂ) := by
    have h := (hasDerivAt_inv o hF0P).comp (0 : ℂ) (hFdb 0 h0b).hasDerivAt
    rw [hqdef, h.deriv, hFd0, hF0]
    have hsub : c - o.poleImage = c * (o.z - star o.z) / o.z := by
      rw [hPc]; field_simp
    have hzsub : o.z - star o.z = 2 * (o.z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    have hn : (Complex.normSq o.z : ℂ) = o.z * star o.z := by
      rw [Complex.star_def, Complex.mul_conj]
    have him : (o.z.im : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
    rw [hsub, hPc, hmdef]
    push_cast
    rw [hn, hzsub]
    field_simp
  have hqd : ∀ w ∈ ball (0 : ℂ) r₀, F w ≠ o.poleImage → DifferentiableAt ℂ q w :=
    fun w hw h => (differentiableAt_inv o h).comp w (hFdb w hw)
  -- a smaller disk on which the pole is missed and the derivative stays positive
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) r₀ ∧ F w ≠ o.poleImage := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), F w ≠ o.poleImage :=
      (hFdb 0 h0b).continuousAt.eventually_ne hF0P
    exact Filter.Eventually.and (isOpen_ball.mem_nhds h0b) h1
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.eventually_nhds_iff_ball.1 hne
  have hqhol : DifferentiableOn ℂ q (ball (0 : ℂ) r₁) := fun w hw =>
    (hqd w (hr₁b w hw).1 (hr₁b w hw).2).differentiableWithinAt
  have h0b1 : (0 : ℂ) ∈ ball (0 : ℂ) r₁ := mem_ball_self hr₁
  have hpos : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (deriv q w).re := by
    have hcont : ContinuousAt (deriv q) 0 :=
      (hqhol.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0b1)
    have : 0 < (deriv q 0).re := by rw [hderiv0]; simpa using hm0
    exact (Complex.continuous_re.continuousAt.comp hcont).eventually (lt_mem_nhds this)
  obtain ⟨r₂, hr₂, hr₂b⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  set r : ℝ := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  have hmem : ∀ t ∈ Ioo (-r) r, (t : ℂ) ∈ ball (0 : ℂ) r₁ ∧ (t : ℂ) ∈ ball (0 : ℂ) r₂ := by
    intro t ht
    have h : ‖(t : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
    exact ⟨mem_ball_zero_iff.2 (h.trans_le (min_le_left _ _)),
      mem_ball_zero_iff.2 (h.trans_le (min_le_right _ _))⟩
  have hnotH : ∀ t : ℝ, (t : ℂ) ∉ IGBlueprint.H := by
    intro t h
    change 0 < ((t : ℂ)).im at h
    simp at h
  -- the real segment goes to the real line
  have hreal : ∀ t ∈ Ioo (-r) r, (q t).im = 0 := by
    intro t ht
    have h1 := hr₁b _ (hmem t ht).1
    have hFn : ‖F t‖ = 1 := by
      rw [hFG _ h1.1]
      exact hG1 _ h1.1 (by simp)
    change (o.inv (F t)).im = 0
    rw [im_inv o hz h1.2, Complex.normSq_eq_norm_sq, hFn]
    simp
  have hdq : ∀ t ∈ Ioo (-r) r, HasDerivAt (fun x : ℝ => (q x).re) (deriv q t).re t := by
    intro t ht
    have h1 := hr₁b _ (hmem t ht).1
    exact (hqd _ h1.1 h1.2).hasDerivAt.real_of_complex
  have hdreal : ∀ t ∈ Ioo (-r) r, (deriv q t).im = 0 := by
    intro t ht
    have h1 := hr₁b _ (hmem t ht).1
    have h2 : HasDerivAt (fun x : ℝ => (q x).im) (deriv q t).im t := by
      have h3 : HasDerivAt (fun x : ℝ => q x) (deriv q t) t :=
        (hqd _ h1.1 h1.2).hasDerivAt.comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h3
    have h4 : HasDerivAt (fun x : ℝ => (q x).im) 0 t := by
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using hreal x hx
    exact h2.unique h4
  have hmono : StrictMonoOn (fun t : ℝ => (q t).re) (Ioo (-r) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hdq t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ioo] at ht
    rw [(hdq t ht).deriv]
    exact hr₂b _ (hmem t ht).2
  have hmaps : MapsTo q IGBlueprint.H IGBlueprint.H := by
    intro w hw
    change 0 < (o.inv (F w)).im
    rw [im_inv o hz (hFP w hw)]
    have h1 := hFm hw
    rw [mem_ball_zero_iff, ← hFH w hw] at h1
    have h2 : Complex.normSq (F w) < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
    have h3 : 0 < Complex.normSq (F w - o.poleImage) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (hFP w hw))
    exact div_pos (mul_pos hz (by linarith)) h3
  have hinvinj : ∀ v w : ℂ, v ≠ o.poleImage → w ≠ o.poleImage → o.inv v = o.inv w → v = w := by
    intro v w hv hw h
    unfold Opening.inv at h
    rw [div_eq_div_iff (sub_ne_zero.2 hv) (sub_ne_zero.2 hw)] at h
    have hP0 : o.poleImage ≠ 0 := fun h => by simp [h] at hPn
    have h' : o.poleImage * (o.z - star o.z) * (v - w) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' (mul_ne_zero hP0 hzz)
    · exact sub_eq_zero.1 h''
  have hinj : InjOn q (IGBlueprint.H ∪ Complex.ofReal '' Ioo (-r) r) := by
    rintro x (hx | ⟨t, ht, rfl⟩) y (hy | ⟨u, hu, rfl⟩) hxy
    · have h := hinvinj _ _ (hFP x hx) (hFP y hy) hxy
      rw [hFH x hx, hFH y hy] at h
      exact hFi hx hy h
    · have h1 := hmaps hx
      change 0 < (q x).im at h1
      rw [hxy, hreal u hu] at h1
      exact absurd h1 (lt_irrefl _)
    · have h1 := hmaps hy
      change 0 < (q y).im at h1
      rw [← hxy, hreal t ht] at h1
      exact absurd h1 (lt_irrefl _)
    · rw [hmono.injOn ht hu (congrArg Complex.re hxy)]
  refine ⟨r, hr0, q, ?_, ?_, hq0, hmaps, hinj, hmono, ?_⟩
  · rintro w (hw | hw)
    · exact ((differentiableAt_inv o (hFP w hw)).comp w (hFdH w hw)).differentiableWithinAt
    · have h1 := hr₁b w (ball_subset_ball (min_le_left _ _) hw)
      exact (hqd w h1.1 h1.2).differentiableWithinAt
  · intro w hw
    change o.inv (F w) = o.inv ((b.jCoord s ∘ f) w)
    rw [hFH w hw]
  · intro t ht
    refine ⟨hreal t ht, (deriv q t).re, hr₂b _ (hmem t ht).2, ?_⟩
    apply Complex.ext
    · simp
    · simpa using hdreal t ht

end IGBlueprint.Lib.N27_3
