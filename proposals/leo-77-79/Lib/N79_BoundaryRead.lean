import IGBlueprint.Lib.N30_1FinKoebeReflect

/-! An injective holomorphic map of a ring into the unit disc, without zeros
and of modulus tending to one at the inner circle, extends to the inner circle.
It goes once around the unit circle there, and against the direction of the
inner circle. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N79_Boundary
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- The point of the circle of radius `a` at the angle `y`. -/
def ringPt (a y : ℝ) : ℂ := (a : ℂ) * Complex.exp ((y : ℂ) * Complex.I)

lemma ringPt_eq {a y y' : ℝ} (ha : a ≠ 0) (h : ringPt a y = ringPt a y') :
    ∃ n : ℤ, y = y' + n * (2 * π) := by
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- Two angles less than one turn apart give two points. -/
lemma ringPt_inj {a y y' : ℝ} (ha : a ≠ 0) (h : ringPt a y = ringPt a y') (h1 : y < y')
    (h2 : y' < y + 2 * π) : False := by
  obtain ⟨n, hn⟩ := ringPt_eq ha h
  have hpi := Real.pi_pos
  have hn0 : (n : ℝ) < 0 := by
    by_contra h3
    have := mul_nonneg (not_lt.1 h3) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have hn1 : (-1 : ℝ) < n := by
    by_contra h3
    have := mul_le_mul_of_nonneg_right (not_lt.1 h3) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have h4 : n < 0 := by exact_mod_cast hn0
  have h5 : -1 < n := by exact_mod_cast hn1
  omega

theorem boundary_read {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ G (Ann a 1)) (hi : InjOn G (Ann a 1)) (h0 : ∀ z ∈ Ann a 1, G z ≠ 0)
    (h1 : ∀ z ∈ Ann a 1, ‖G z‖ < 1)
    (hp : ∀ ε > (0 : ℝ), ∃ t > a, ∀ z ∈ Ann a 1, ‖z‖ < t → 1 - ε < ‖G z‖) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictAnti θ ∧ (∀ y, θ (y + 2 * π) = θ y - 2 * π) ∧
      ∀ y, Tendsto G (𝓝[Ann a 1] (ringPt a y)) (𝓝 (cis (θ y))) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  set q : ℝ := a⁻¹ with hq
  have hq1 : 1 < q := (one_lt_inv₀ ha0).2 ha1
  have hq0 : 0 < q := one_pos.trans hq1
  have hnorm : ∀ ζ : ℂ, ‖(a : ℂ) * ζ‖ = a * ‖ζ‖ := fun ζ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hmaps : ∀ ζ ∈ Ann 1 q, (a : ℂ) * ζ ∈ Ann a 1 := by
    intro ζ hζ
    refine ⟨?_, ?_⟩
    · rw [hnorm]; exact lt_mul_of_one_lt_right ha0 hζ.1
    · rw [hnorm]
      have := mul_lt_mul_of_pos_left hζ.2 ha0
      rwa [hq, mul_inv_cancel₀ ha0.ne'] at this
  set u : ℂ → ℂ := fun ζ => (G ((a : ℂ) * ζ))⁻¹ with hu
  have hud : DifferentiableOn ℂ u (Ann 1 q) :=
    (hd.comp (differentiable_id.const_mul (a : ℂ)).differentiableOn hmaps).inv
      fun ζ hζ => h0 _ (hmaps ζ hζ)
  have hui : InjOn u (Ann 1 q) := fun ζ hζ ξ hξ h =>
    mul_left_cancel₀ haC (hi (hmaps ζ hζ) (hmaps ξ hξ) (inv_injective h))
  have hubig : ∀ ζ ∈ Ann 1 q, (1 : ℝ) < ‖u ζ - 0‖ := by
    intro ζ hζ
    rw [sub_zero, hu, norm_inv, one_lt_inv₀ (norm_pos_iff.2 (h0 _ (hmaps ζ hζ)))]
    exact h1 _ (hmaps ζ hζ)
  have hunear : ∀ ε > 0, ∃ s > 1, ∀ ζ ∈ Ann 1 s, ‖u ζ - 0‖ < 1 + ε := by
    intro ε hε
    have h1ε : (1 : ℝ) / (1 + ε) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    obtain ⟨t, ht, h⟩ := hp (1 - 1 / (1 + ε)) (by linarith)
    refine ⟨min (t / a) q, lt_min ((one_lt_div ha0).2 ht) hq1, fun ζ hζ => ?_⟩
    have hζq : ζ ∈ Ann 1 q := ⟨hζ.1, hζ.2.trans_le (min_le_right _ _)⟩
    have ht' : ‖(a : ℂ) * ζ‖ < t := by
      rw [hnorm]
      have := mul_lt_mul_of_pos_left (hζ.2.trans_le (min_le_left _ _)) ha0
      rwa [mul_div_cancel₀ _ ha0.ne'] at this
    have h'' : 1 / (1 + ε) < ‖G ((a : ℂ) * ζ)‖ := by linarith [h _ (hmaps ζ hζq) ht']
    have hpos : (0 : ℝ) < 1 / (1 + ε) := by positivity
    rw [sub_zero, hu, norm_inv]
    have := inv_strictAnti₀ hpos h''
    rwa [one_div, inv_inv] at this
  obtain ⟨v, hvd, hvi, hvu, hvr⟩ :=
    Lib.N30_1FinKoebe.goalReflect q u 0 1 hq1 one_pos hud hui hubig hunear
  have hAo : IsOpen (Ann q⁻¹ q) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set c : ℝ → ℂ := fun y => Complex.exp ((y : ℂ) * Complex.I) with hc
  have hcn : ∀ y, ‖c y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I y
  have hcA : ∀ y, c y ∈ Ann q⁻¹ q := fun y =>
    ⟨(hcn y).symm ▸ inv_lt_one_of_one_lt₀ hq1, (hcn y).symm ▸ hq1⟩
  have hvc : ∀ y, ContinuousAt v (c y) := fun y =>
    hvd.continuousOn.continuousAt (hAo.mem_nhds (hcA y))
  -- the points just outside the unit circle
  have hout : ∀ (y x : ℝ), 0 < x → x < Real.log q →
      Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Ann 1 q := by
    intro y x hx hxq
    have h : ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp x := by
      rw [Complex.norm_exp]; simp
    refine ⟨by rw [h]; exact Real.one_lt_exp_iff.2 hx, ?_⟩
    rw [h, ← Real.exp_log hq0]
    exact Real.exp_lt_exp.2 hxq
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hline : ∀ y : ℝ, Tendsto (fun x : ℝ => Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (c y)) := by
    intro y
    have h : Continuous fun x : ℝ => Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.add continuous_const)
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Complex.ofReal_zero, zero_add] at this
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 (Real.log q) := Ioo_mem_nhdsGT hlq
  have hv1 : ∀ y, ‖v (c y)‖ = 1 := by
    intro y
    have hlim : Tendsto (fun x : ℝ => ‖v (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I))‖)
        (𝓝[>] 0) (𝓝 ‖v (c y)‖) := ((hvc y).tendsto.comp (hline y)).norm
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
    · obtain ⟨s, hs, h⟩ := hunear ε hε
      refine le_of_tendsto hlim ?_
      have hls : 0 < Real.log (min s q) := Real.log_pos (lt_min hs hq1)
      filter_upwards [Ioo_mem_nhdsGT hls] with x hx
      have hxq : x < Real.log q :=
        hx.2.trans_le (Real.log_le_log (lt_min (one_pos.trans hs) hq0) (min_le_right _ _))
      have hA := hout y x hx.1 hxq
      have hxs : ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ < s := by
        have h2 : ‖Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)‖ = Real.exp x := by
          rw [Complex.norm_exp]; simp
        rw [h2]
        refine lt_of_lt_of_le ?_ (min_le_left s q)
        rw [← Real.exp_log (lt_min (one_pos.trans hs) hq0)]
        exact Real.exp_lt_exp.2 hx.2
      rw [hvu hA]
      have := h _ ⟨hA.1, hxs⟩
      rw [sub_zero] at this
      exact this.le
    · refine ge_of_tendsto hlim (hsmall.mono fun x hx => ?_)
      have hA := hout y x hx.1 hx.2
      have := hubig _ hA
      rw [sub_zero] at this
      rw [hvu hA]
      exact this.le
  have hv0 : ∀ y, v (c y) ≠ 0 := fun y => norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
  -- the logarithmic derivative on the circle
  set D : ℝ → ℂ := fun y => deriv v (c y) * c y / v (c y) with hD
  have hder : ∀ y, HasDerivAt v (deriv v (c y)) (c y) := fun y =>
    (hvd.differentiableAt (hAo.mem_nhds (hcA y))).hasDerivAt
  have hDc : Continuous D := by
    have hcc : Continuous c :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have h2 : ContinuousOn (deriv v) (Ann q⁻¹ q) := (hvd.deriv hAo).continuousOn
    exact ((h2.comp_continuous hcc hcA).mul hcc).div
      (hvd.continuousOn.comp_continuous hcc hcA) hv0
  have hDv : ∀ y, deriv v (c y) * c y = D y * v (c y) := fun y => (div_mul_cancel₀ _ (hv0 y)).symm
  have hsq : ∀ (f : ℝ → ℂ) (f' : ℂ) (x : ℝ), HasDerivAt f f' x →
      HasDerivAt (fun t => Complex.normSq (f t)) (2 * (f' * conj (f x)).re) x := by
    intro f f' x hf
    have hre : HasDerivAt (fun t => (f t).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
    have him : HasDerivAt (fun t => (f t).im) f'.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
    have h := (hre.mul hre).add (him.mul him)
    have e1 : (fun t => Complex.normSq (f t)) =
        fun t => (f t).re * (f t).re + (f t).im * (f t).im := by
      funext t; rw [Complex.normSq_apply]
    rw [e1]
    refine h.congr_deriv ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hrot : ∀ y, HasDerivAt (fun t => v (c t)) (Complex.I * (D y * v (c y))) y := by
    intro y
    have h2 : HasDerivAt c (c y * Complex.I) y := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).cexp
      simpa using this
    have h3 := (hder y).comp y h2
    refine h3.congr_deriv ?_
    rw [← hDv]; ring
  have hcj : ∀ y, v (c y) * conj (v (c y)) = 1 := fun y => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv1]; norm_num
  have hDim : ∀ y, (D y).im = 0 := by
    intro y
    have h2 := hsq _ _ _ (hrot y)
    have h3 : (fun t => Complex.normSq (v (c t))) = fun _ => 1 := by
      funext t; rw [Complex.normSq_eq_norm_sq, hv1]; norm_num
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const y (1 : ℝ))
    rw [mul_assoc, mul_assoc, hcj, mul_one] at h4
    simpa using h4
  have hDre : ∀ y, 0 ≤ (D y).re := by
    intro y
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)) (c y) 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const ((y : ℂ) * Complex.I)).cexp
      simpa [hc] using this
    have h2' : Complex.exp (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = c y := by
      rw [Complex.ofReal_zero, zero_add]
    have h3 : HasDerivAt (fun x : ℝ => v (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)))
        (D y * v (c y)) 0 := by
      have := (h2' ▸ hder y : HasDerivAt v (deriv v (c y))
        (Complex.exp (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))).comp (0 : ℝ) h2
      exact this.congr_deriv (hDv y)
    have h4 := hsq _ _ _ h3
    rw [h2', mul_assoc, hcj, mul_one] at h4
    have h5 := h4.tendsto_slope_zero_right
    have h6 : 0 ≤ 2 * (D y).re := by
      refine ge_of_tendsto h5 (hsmall.mono fun x hx => ?_)
      have hA := hout y x hx.1 hx.2
      have h7 := hubig _ hA
      rw [sub_zero, ← hvu hA] at h7
      rw [zero_add, h2', smul_eq_mul]
      refine mul_nonneg (inv_nonneg.2 hx.1.le) (sub_nonneg.2 ?_)
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hv1]
      exact pow_le_pow_left₀ zero_le_one h7.le 2
    linarith
  set I : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, (D t).re with hI
  have hDrc : Continuous fun t => (D t).re := Complex.continuous_re.comp hDc
  have hId : ∀ y, HasDerivAt I (D y).re y := fun y => (hDrc.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hF : ∀ y, v (c y) = v (c 0) * Complex.exp (Complex.I * I y) := by
    set f : ℝ → ℂ := fun y => v (c y) * Complex.exp (-(Complex.I * I y)) with hf
    have hf0 : ∀ y, HasDerivAt f 0 y := by
      intro y
      have h2 : HasDerivAt (fun t => Complex.exp (-(Complex.I * I t)))
          (Complex.exp (-(Complex.I * I y)) * -(Complex.I * ((D y).re : ℂ))) y :=
        ((hId y).ofReal_comp.const_mul Complex.I).neg.cexp
      refine ((hrot y).mul h2).congr_deriv ?_
      have h3 : D y = ((D y).re : ℂ) := Complex.ext (by simp) (by simp [hDim y])
      rw [← h3]; ring
    intro y
    have h2 : f y = f 0 :=
      is_const_of_deriv_eq_zero (fun t => (hf0 t).differentiableAt) (fun t => (hf0 t).deriv) y 0
    have h3 : I 0 = 0 := intervalIntegral.integral_same
    simp only [hf, h3, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h2
    rw [← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  set θ : ℝ → ℝ := fun y => -(Complex.arg (v (c 0))) - I y with hθ
  have hcisθ : ∀ y, cis (θ y) = (v (c y))⁻¹ := by
    intro y
    have h2 : Complex.exp ((Complex.arg (v (c 0)) : ℂ) * Complex.I) = v (c 0) := by
      have := Complex.norm_mul_exp_arg_mul_I (v (c 0))
      rwa [hv1, Complex.ofReal_one, one_mul] at this
    have h3 : v (c y) = Complex.exp ((Complex.arg (v (c 0)) : ℂ) * Complex.I + Complex.I * I y) := by
      rw [Complex.exp_add, h2]; exact hF y
    rw [h3, ← Complex.exp_neg, cis]
    congr 1
    simp only [hθ]
    push_cast
    ring
  have hθc : Continuous θ :=
    continuous_const.sub (continuous_iff_continuousAt.2 fun y => (hId y).continuousAt)
  have hIm : Monotone I := monotone_of_deriv_nonneg (fun y => (hId y).differentiableAt)
    fun y => (hId y).deriv ▸ hDre y
  have hθa : Antitone θ := fun x y h => sub_le_sub_left (hIm h) _
  have hsame : ∀ y y', cis (θ y) = cis (θ y') → y < y' → y' < y + 2 * π → False := by
    intro y y' h hlt hlt2
    rw [hcisθ, hcisθ] at h
    have h2 := hvi (hcA y) (hcA y') (inv_injective h)
    exact ringPt_inj ha0.ne' (show ringPt a y = ringPt a y' from congrArg ((a : ℂ) * ·) h2) hlt hlt2
  have hcper : ∀ y, c (y + 2 * π) = c y := fun y => by
    simp only [hc]
    rw [show (((y + 2 * π : ℝ)) : ℂ) * Complex.I = (y : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_periodic]
  have hDper : Function.Periodic (fun t => (D t).re) (2 * π) := fun t => by
    simp only [hD, hcper]
  have hshift : ∀ y, θ (y + 2 * π) = θ y - I (2 * π) := by
    intro y
    have h2 : I (y + 2 * π) - I y = I (2 * π) := by
      simp only [hI]
      rw [intervalIntegral.integral_interval_sub_left (hDrc.intervalIntegrable _ _)
        (hDrc.intervalIntegrable _ _)]
      have := hDper.intervalIntegral_add_eq y 0
      rwa [zero_add] at this
    simp only [hθ]
    linarith
  have hpi := Real.pi_pos
  have hturn : I (2 * π) = 2 * π := by
    have h2 : cis (θ (0 + 2 * π)) = cis (θ 0) := by rw [hcisθ, hcisθ, hcper]
    rw [hshift] at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : I (2 * π) = (-n : ℤ) * (2 * π) := by
      have := congrArg Complex.im hn
      simp at this
      push_cast
      linarith
    have h4 : 0 ≤ I (2 * π) := by
      have := hIm (show (0 : ℝ) ≤ 2 * π by positivity)
      rwa [show I 0 = 0 from intervalIntegral.integral_same] at this
    have h5 : (0 : ℤ) ≤ -n := by
      have : (0 : ℝ) ≤ ((-n : ℤ) : ℝ) :=
        nonneg_of_mul_nonneg_left (h3 ▸ h4) (by positivity)
      exact_mod_cast this
    have h6 : -n ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_mul] at h3
      have h7 : θ π = θ 0 := by
        have h8 := hθa (show (0 : ℝ) ≤ π by positivity)
        have h9 := hθa (show π ≤ 2 * π by linarith)
        have h10 := hshift 0
        rw [zero_add, h3, sub_zero] at h10
        linarith
      exact hsame 0 π (by rw [h7]) hpi (by linarith)
    have h7 : ¬(2 ≤ -n) := by
      intro h
      have h8 : 2 * (2 * π) ≤ I (2 * π) := by
        rw [h3]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
      have h9 : θ 0 - 2 * π ∈ Icc (θ (2 * π)) (θ 0) := by
        have h10 := hshift 0
        rw [zero_add] at h10
        constructor <;> linarith
      obtain ⟨y, hy, hye⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 2 * π by positivity)
        hθc.continuousOn h9
      have hy0 : 0 < y := hy.1.lt_of_ne fun e => by
        rw [← e] at hye
        linarith
      have hy2 : y < 2 * π := hy.2.lt_of_ne fun e => by
        have h10 := hshift 0
        rw [zero_add, ← e, hye] at h10
        rw [← e] at h8
        linarith
      refine hsame 0 y ?_ hy0 (by rwa [zero_add])
      rw [hye, cis, cis, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨1, by push_cast; ring⟩
    have h8 : -n = 1 := by omega
    rw [h3, h8, Int.cast_one, one_mul]
  refine ⟨θ, hθc, ?_, fun y => by rw [hshift, hturn], fun y => ?_⟩
  · intro x y hxy
    refine (hθa hxy.le).lt_of_ne fun h => ?_
    set y' : ℝ := min y (x + π) with hy'
    have hxy' : x < y' := lt_min hxy (by linarith)
    have h2 : θ y' = θ x := by
      have h3 := hθa hxy'.le
      have h4 := hθa (min_le_left y (x + π))
      rw [← hy'] at h4
      linarith
    exact hsame x y' (by rw [h2]) hxy' (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  · rw [hcisθ]
    have h2 : ringPt a y = (a : ℂ) * c y := rfl
    have h3 : Tendsto (fun z : ℂ => z / a) (𝓝[Ann a 1] (ringPt a y)) (𝓝 (c y)) := by
      have h4 := ((continuous_id.div_const (a : ℂ)).tendsto (ringPt a y)).mono_left
        (nhdsWithin_le_nhds (s := Ann a 1))
      rwa [id_eq, h2, mul_div_cancel_left₀ _ haC] at h4
    have h4 := ((hvc y).tendsto.comp h3).inv₀ (hv0 y)
    refine h4.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    have hz1 : z / (a : ℂ) ∈ Ann 1 q := by
      have hn : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      refine ⟨?_, ?_⟩
      · rw [hn, one_lt_div ha0]; exact hz.1
      · rw [hn, hq, inv_eq_one_div]; exact div_lt_div_of_pos_right hz.2 ha0
    show (v (z / a))⁻¹ = G z
    rw [hvu hz1, hu]
    simp only [mul_div_cancel₀ _ haC, inv_inv]

end IGBlueprint.Lib.N79_Boundary
