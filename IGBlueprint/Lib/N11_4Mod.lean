import QuantumZipper.Proofs.Complex.TopoJaniszewski
import Mathlib

/-!
# Node 11.4: a uniform boundary modulus for conformal maps of the disc

`disc_modulus`: a conformal map `ψ` of the unit disc into itself is uniformly continuous near
points whose image can be joined to `ψ 0` through a zone at whose points the complement of the
image is uniformly locally connected. The modulus depends only on the room around `ψ 0` and on
the modulus of local connectedness. Proof: a length–area crosscut, then Janiszewski's theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_4

variable {ψ : ℂ → ℂ}

theorem disc_open (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    {s : Set ℂ} (hs : s ⊆ ball 0 1) (ho : IsOpen s) : IsOpen (ψ '' s) := by
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball 0 1).isPreconnected with
    ⟨w, hw⟩ | h
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h1 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    have e : (0 : ℂ) = ((1 / 2 : ℝ) : ℂ) := hi h0 h1 ((hw _ h0).trans (hw _ h1).symm)
    exact absurd (Complex.ofReal_eq_zero.1 e.symm) (by norm_num)
  · exact h s hs ho

/-- A boundary point of the disc goes to the complement of the image. -/
theorem disc_boundary (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hc : ContinuousOn ψ (closedBall 0 1))
    (hi : InjOn ψ (ball 0 1)) {a : ℂ} (ha : ‖a‖ = 1) : ψ a ∉ ψ '' ball 0 1 := by
  rintro ⟨b, hb, hab⟩
  have hb1 : ‖b‖ < 1 := by simpa using hb
  set r := (1 - ‖b‖) / 2 with hr
  have hr0 : 0 < r := by linarith
  have hsub : ball b r ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z b
    linarith
  have ho := disc_open hd hi hsub isOpen_ball
  have hmem : ψ a ∈ ψ '' ball b r := ⟨b, mem_ball_self hr0, hab⟩
  have hac : a ∈ closedBall (0 : ℂ) 1 := by simp [ha]
  have h1 : ∀ᶠ z in 𝓝[ball 0 1] a, ψ z ∈ ψ '' ball b r :=
    ((hc a hac).mono ball_subset_closedBall) (ho.mem_nhds hmem)
  have h2 : ∀ᶠ z in 𝓝[ball 0 1] a, z ∉ ball b r := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [ball_mem_nhds a hr0] with z hz hz'
    rw [mem_ball, dist_eq_norm] at hz hz'
    have h3 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h3
    have h4 := norm_le_norm_add_norm_sub' a b
    linarith
  have : (𝓝[ball (0 : ℂ) 1] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_ball _ one_ne_zero]
    exact hac
  obtain ⟨z, ⟨⟨u, hu, huz⟩, hz2⟩, hz3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact hz2 (hi (hsub hu) hz3 huz ▸ hu)

/-- The area of the image bounds the integral of `‖ψ'‖²`. -/
theorem disc_area (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) :
    ∫⁻ z in ball (0 : ℂ) 1, (‖deriv ψ z‖ₑ) ^ 2 ≤ ENNReal.ofReal π := by
  set L : ℂ → ℂ →L[ℝ] ℂ := fun z => (deriv ψ z) • (1 : ℂ →L[ℝ] ℂ) with hLdef
  have hL : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivWithinAt ψ (L z) (ball 0 1) z := by
    intro z hz
    have h := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (h.complexToReal_fderiv).hasFDerivWithinAt
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball hL hi
  have hdet : ∀ z, ENNReal.ofReal |(L z).det| = (‖deriv ψ z‖ₑ) ^ 2 := by
    intro z
    have hd' : (L z).det = Complex.normSq (deriv ψ z) := by
      have : (L z : ℂ →ₗ[ℝ] ℂ) = (LinearMap.mulLeft ℂ (deriv ψ z)).restrictScalars ℝ := by
        ext <;> simp [hLdef]
      show LinearMap.det (L z : ℂ →ₗ[ℝ] ℂ) = _
      rw [this, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
      congr 1
      have e : LinearMap.mulLeft ℂ (deriv ψ z) = deriv ψ z • LinearMap.id := by ext; simp
      rw [e, LinearMap.det_smul, LinearMap.det_id]
      simp
    rw [hd', abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hdet] at h
  rw [h]
  refine (measure_mono hm.image_subset).trans (le_of_eq ?_)
  rw [Complex.volume_ball]
  simp [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- The circle of radius `ρ` about `x`. -/
def circ (x : ℂ) (ρ θ : ℝ) : ℂ := x + ρ * Complex.exp (θ * I)

theorem circ_cont (x : ℂ) (ρ : ℝ) : Continuous (circ x ρ) := by
  unfold circ; fun_prop

theorem circ_dist {x : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖circ x ρ θ - x‖ = ρ := by
  unfold circ
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

/-- The speed of the image of the circle, cut off outside the disc. -/
def spd (ψ : ℂ → ℂ) (x : ℂ) (ρ θ : ℝ) : ℝ≥0∞ :=
  (ball (0 : ℂ) 1).indicator (fun z => ‖deriv ψ z‖ₑ) (circ x ρ θ)

theorem spd_meas (ψ : ℂ → ℂ) (x : ℂ) : Measurable fun p : ℝ × ℝ => spd ψ x p.1 p.2 := by
  have h : Measurable fun p : ℝ × ℝ => circ x p.1 p.2 := by
    unfold circ; exact Continuous.measurable (by fun_prop)
  exact (((measurable_deriv ψ).enorm).indicator measurableSet_ball).comp h

/-- In polar coordinates about any point the integral of the squared speed is at most the area. -/
theorem polar_area (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) (x : ℂ) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ θ in Ioc (-π) π, spd ψ x ρ θ ^ 2
      ≤ ENNReal.ofReal π := by
  -- the whole polar integral is at most the area
    obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ≥0∞, F = fun z =>
      (ball (0 : ℂ) 1).indicator (fun z => ‖deriv ψ z‖ₑ ^ 2) (x + z) := ⟨_, rfl⟩
    have hFm : Measurable F := by
      rw [hF]
      exact ((((measurable_deriv ψ).enorm).pow_const 2).indicator measurableSet_ball).comp
        (measurable_const.add measurable_id)
    have h1 : ∫⁻ z, F z ≤ ENNReal.ofReal π := by
      rw [hF, lintegral_add_left_eq_self
        (fun z => (ball (0 : ℂ) 1).indicator (fun z => ‖deriv ψ z‖ₑ ^ 2) z) x,
        lintegral_indicator measurableSet_ball]
      exact disc_area hd hi hm
    have h2 := Complex.lintegral_comp_polarCoord_symm F
    have hsm : Measurable fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
      have e : (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
          = fun p : ℝ × ℝ => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) := by
        funext p; exact Complex.polarCoord_symm_apply p
      rw [e]
      exact Continuous.measurable (by fun_prop)
    have hpm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) := by
      have h3 : Measurable fun p : ℝ × ℝ => F (Complex.polarCoord.symm p) := hFm.comp hsm
      exact (ENNReal.measurable_ofReal.comp measurable_fst).smul h3
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hpm.aemeasurable] at h2
    have h4 : ∀ ρ, ENNReal.ofReal ρ * ∫⁻ θ in Ioc (-π) π, spd ψ x ρ θ ^ 2
        = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ • F (Complex.polarCoord.symm (ρ, θ)) := by
      intro ρ
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← restrict_Ioo_eq_restrict_Ioc]
      refine lintegral_congr fun θ => ?_
      have e : x + Complex.polarCoord.symm (ρ, θ) = circ x ρ θ := by
        rw [Complex.polarCoord_symm_apply, circ, Complex.exp_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
      rw [hF, smul_eq_mul]
      simp only [e, spd]
      by_cases h : circ x ρ θ ∈ ball (0 : ℂ) 1
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    calc ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ θ in Ioc (-π) π, spd ψ x ρ θ ^ 2
        = ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ρ • F (Complex.polarCoord.symm (ρ, θ)) := lintegral_congr h4
      _ ≤ ENNReal.ofReal π := h2.le.trans h1

/-- **Length–area.** Some circle of radius between `δ` and `√δ` has a short image, over any
period of the angle. -/
theorem short_circle (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hi : InjOn ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) (x : ℂ) {δ ℓ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hℓ : 0 < ℓ) (hlog : 4 * π ^ 2 < ℓ ^ 2 * -Real.log δ) :
    ∃ ρ ∈ Ioo δ (√δ), ∀ α : ℝ, ∫⁻ θ in Ioc α (α + 2 * π), spd ψ x ρ θ * ENNReal.ofReal ρ
      ≤ ENNReal.ofReal ℓ := by
  set I₀ : ℝ → ℝ≥0∞ := fun ρ => ∫⁻ θ in Ioc (-π) π, spd ψ x ρ θ ^ 2 with hI₀
  have hsq : δ < √δ := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg δ) (show δ ^ 2 < δ by nlinarith)
    rwa [Real.sqrt_sq hδ.le] at h
  have hmeas : Measurable I₀ :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioc (-π) π))
      (f := fun p : ℝ × ℝ => spd ψ x p.1 p.2 ^ 2) ((spd_meas ψ x).pow_const 2)
  have htot : ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * I₀ ρ ≤ ENNReal.ofReal π :=
    polar_area hd hi hm x
  have hex : ∃ ρ ∈ Ioo δ (√δ), ENNReal.ofReal (2 * π * ρ ^ 2) * I₀ ρ ≤ ENNReal.ofReal (ℓ ^ 2) := by
    by_contra hcon
    push Not at hcon
    set c : ℝ := ℓ ^ 2 / (2 * π) with hc
    have hc0 : 0 < c := by positivity
    have hlow : ∀ ρ ∈ Ioo δ (√δ), ENNReal.ofReal (c * ρ⁻¹) ≤ ENNReal.ofReal ρ * I₀ ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hδ.trans hρ.1
      have h := (hcon ρ hρ).le
      have e : ℓ ^ 2 = (c * ρ⁻¹) * (2 * π * ρ) := by
        rw [hc]; field_simp
      have e2 : (2 * π * ρ ^ 2) = (2 * π * ρ) * ρ := by ring
      rw [e, e2, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ c * ρ⁻¹),
        ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * π * ρ), mul_comm (ENNReal.ofReal (c * ρ⁻¹)),
        mul_assoc (ENNReal.ofReal (2 * π * ρ))] at h
      exact (ENNReal.mul_le_mul_iff_right
        (ENNReal.ofReal_pos.2 (by positivity : (0:ℝ) < 2 * π * ρ)).ne' ENNReal.ofReal_ne_top).1 h
    have hint : ∫⁻ ρ in Ioo δ (√δ), ENNReal.ofReal (c * ρ⁻¹) = ENNReal.ofReal (c * (-Real.log δ / 2)) := by
      have h0 : (0:ℝ) ∉ uIcc δ (√δ) := by
        rw [uIcc_of_le hsq.le]
        exact fun h => absurd h.1 (not_le.2 hδ)
      have hII : IntervalIntegrable (fun ρ : ℝ => c * ρ⁻¹) volume δ (√δ) :=
        (intervalIntegral.intervalIntegrable_inv (fun t ht => ne_of_mem_of_not_mem ht h0)
          continuousOn_id).const_mul c
      have hv : ∫ ρ in δ..(√δ), c * ρ⁻¹ = c * (-Real.log δ / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_inv h0,
          Real.log_div (Real.sqrt_pos.2 hδ).ne' hδ.ne', Real.log_sqrt hδ.le]
        ring
      rw [← hv, intervalIntegral.integral_of_le hsq.le, ← integral_Ioc_eq_integral_Ioo.symm,
        restrict_Ioo_eq_restrict_Ioc, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsq.le).1 hII)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have : 0 < ρ := hδ.trans hρ.1
      positivity
    have h3 : ENNReal.ofReal (c * (-Real.log δ / 2)) ≤ ENNReal.ofReal π := by
      rw [← hint]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo hlow) (le_trans ?_ htot)
      exact lintegral_mono_set fun ρ hρ => hδ.trans hρ.1
    rw [ENNReal.ofReal_le_ofReal_iff Real.pi_pos.le] at h3
    have e : c * (-Real.log δ / 2) = ℓ ^ 2 * -Real.log δ / (4 * π) := by
      rw [hc]; ring
    rw [e, div_le_iff₀ (by positivity)] at h3
    nlinarith
  obtain ⟨ρ, hρ, h⟩ := hex
  have hρ0 : 0 < ρ := hδ.trans hρ.1
  refine ⟨ρ, hρ, fun α => ?_⟩
  have hsm : Measurable fun θ => spd ψ x ρ θ :=
    Measurable.comp (g := fun p : ℝ × ℝ => spd ψ x p.1 p.2) (f := Prod.mk ρ) (spd_meas ψ x)
      measurable_prodMk_left
  have hper : Function.Periodic (fun θ => spd ψ x ρ θ) (2 * π) := by
    intro θ
    have e : circ x ρ (θ + 2 * π) = circ x ρ θ := by
      unfold circ
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have : ((2 * π : ℝ) : ℂ) * I = 2 * π * I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I, mul_one]
    simp [spd, e]
  have hshift : ∀ k : ℝ → ℝ≥0∞, Function.Periodic k (2 * π) →
      ∫⁻ θ in Ioc α (α + 2 * π), k θ = ∫⁻ θ in Ioc (-π) π, k θ := by
    intro k hk
    have h := (isAddFundamentalDomain_Ioc Real.two_pi_pos α volume).setLIntegral_eq
      (isAddFundamentalDomain_Ioc Real.two_pi_pos (-π) volume) k hk.map_vadd_zmultiples
    have e : -π + 2 * π = π := by ring
    rwa [e] at h
  have hsq' : (∫⁻ θ in Ioc (-π) π, spd ψ x ρ θ) ^ 2 ≤ ENNReal.ofReal (2 * π) * I₀ ρ := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (-π) π))
      Real.HolderConjugate.two_two hsm.aemeasurable (g := fun _ => 1) aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
    have h2 := pow_le_pow_left' h 2
    rw [mul_pow] at h2
    have e : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      intro a
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [e, e, mul_comm, Measure.restrict_apply_univ, Real.volume_Ioc] at h2
    have e2 : π - -π = 2 * π := by ring
    rw [e2] at h2
    simpa only [ENNReal.rpow_two] using h2
  rw [lintegral_mul_const _ hsm, hshift _ hper]
  have h4 : ((∫⁻ θ in Ioc (-π) π, spd ψ x ρ θ) * ENNReal.ofReal ρ) ^ 2 ≤ (ENNReal.ofReal ℓ) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow hρ0.le, ← ENNReal.ofReal_pow hℓ.le]
    refine le_trans (mul_le_mul_left hsq' _) (le_trans (le_of_eq ?_) h)
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h4

/-- A piece of the circle inside the disc: the image moves by at most its length. -/
theorem arc_bound (hd : DifferentiableOn ℂ ψ (ball 0 1)) (x : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a b : ℝ} (hab : a ≤ b) (hin : ∀ θ ∈ Icc a b, circ x ρ θ ∈ ball (0 : ℂ) 1) :
    ‖ψ (circ x ρ b) - ψ (circ x ρ a)‖ₑ ≤ ∫⁻ θ in Ioc a b, spd ψ x ρ θ * ENNReal.ofReal ρ := by
  set g : ℝ → ℂ := fun θ => deriv ψ (circ x ρ θ) * (ρ * (Complex.exp (θ * I) * I)) with hg
  have hder : ∀ θ ∈ uIcc a b, HasDerivAt (fun t => ψ (circ x ρ t)) (g θ) θ := by
    intro θ hθ
    rw [uIcc_of_le hab] at hθ
    have h1 : HasDerivAt (fun t : ℝ => circ x ρ t) (ρ * (Complex.exp (θ * I) * I)) θ := by
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
        simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
      exact (h2.cexp.const_mul (ρ : ℂ)).const_add x
    have h3 := (hd.differentiableAt (isOpen_ball.mem_nhds (hin θ hθ))).hasDerivAt
    exact h3.comp θ h1
  have hcont : ContinuousOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    have h1 : ContinuousOn (deriv ψ) (ball (0 : ℂ) 1) := (hd.deriv isOpen_ball).continuousOn
    exact (h1.comp (circ_cont x ρ).continuousOn hin).mul (Continuous.continuousOn (by fun_prop))
  have hint : IntervalIntegrable g volume a b := hcont.intervalIntegrable
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint,
    intervalIntegral.integral_of_le hab]
  refine le_trans (enorm_integral_le_lintegral_enorm _) (le_of_eq ?_)
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
  have hm := hin θ (Ioc_subset_Icc_self hθ)
  show ‖g θ‖ₑ = spd ψ x ρ θ * ENNReal.ofReal ρ
  rw [spd, indicator_of_mem hm, hg]
  simp only
  rw [enorm_mul, enorm_mul, enorm_mul]
  have e1 : ‖(ρ : ℂ)‖ₑ = ENNReal.ofReal ρ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hρ]
  have e2 : ‖Complex.exp (θ * I)‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
  have e3 : ‖I‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  rw [e1, e2, e3, one_mul, mul_one]

theorem compl_closedBall_preconnected (q : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (closedBall q r)ᶜ := by
  have e : (closedBall q r)ᶜ = (fun p : ℝ × ℝ => q + p.1 * Complex.exp (p.2 * I)) '' (Ioi r ×ˢ univ) := by
    ext z
    rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm]
    constructor
    · intro h
      exact ⟨(‖z - q‖, (z - q).arg), ⟨h, mem_univ _⟩, by
        simp only; rw [Complex.norm_mul_exp_arg_mul_I]; ring⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
      have hs' : r < s := hs
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (hr.trans hs'.le)]
      exact hs'
  rw [e]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- The angles at which the circle of radius `ρ` about `x` is in the disc: all of them, or an
open interval whose two ends are on the unit circle. -/
theorem circ_angles {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hx : x ∈ ball (0 : ℂ) 1) (hρx : ρ < ‖x‖) :
    (∀ θ, circ x ρ θ ∈ ball (0 : ℂ) 1) ∨
      ∃ a b : ℝ, a ≤ b ∧ b ≤ a + 2 * π ∧ ‖circ x ρ a‖ = 1 ∧ ‖circ x ρ b‖ = 1 ∧
        (∀ θ ∈ Ioo a b, circ x ρ θ ∈ ball (0 : ℂ) 1) ∧
        ∀ z ∈ sphere x ρ, z ∈ ball (0 : ℂ) 1 → ∃ θ ∈ Ioo a b, circ x ρ θ = z := by
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hx0 : 0 < ‖x‖ := hρ.trans hρx
  set α := x.arg with hα
  have hnorm : ∀ θ, ‖circ x ρ θ‖ ^ 2 = ‖x‖ ^ 2 + ρ ^ 2 + 2 * ρ * ‖x‖ * Real.cos (θ - α) := by
    intro θ
    have ex : x = ‖x‖ * Complex.exp (α * I) := (Complex.norm_mul_exp_arg_mul_I x).symm
    have e : circ x ρ θ = Complex.exp (α * I) * ((‖x‖ : ℂ) + ρ * Complex.exp ((θ - α : ℝ) * I)) := by
      unfold circ
      have : Complex.exp (θ * I) = Complex.exp (α * I) * Complex.exp ((θ - α : ℝ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]
      linear_combination ex
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm,
      Complex.normSq_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq (θ - α)
  set c := (1 - ‖x‖ ^ 2 - ρ ^ 2) / (2 * ρ * ‖x‖) with hc
  have hden : 0 < 2 * ρ * ‖x‖ := by positivity
  have hin : ∀ θ, circ x ρ θ ∈ ball (0 : ℂ) 1 ↔ Real.cos (θ - α) < c := by
    intro θ
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm, hc, lt_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  have hon : ∀ θ, Real.cos (θ - α) = c → ‖circ x ρ θ‖ = 1 := by
    intro θ h
    have h2 : ‖circ x ρ θ‖ ^ 2 = 1 := by
      rw [hnorm, h, hc]; field_simp; ring
    nlinarith [norm_nonneg (circ x ρ θ)]
  by_cases h1 : 1 < c
  · exact Or.inl fun θ => (hin θ).2 ((Real.cos_le_one _).trans_lt h1)
  push Not at h1
  have hc1 : -1 < c := by
    rw [hc, lt_div_iff₀ hden]
    nlinarith [mul_pos (sub_pos.2 hρx) (sub_pos.2 hx1)]
  set β := Real.arccos c with hβ
  have hβ0 : 0 ≤ β := Real.arccos_nonneg c
  have hβπ : β ≤ π := Real.arccos_le_pi c
  have hcos : Real.cos β = c := Real.cos_arccos hc1.le h1
  have hkey : ∀ t ∈ Icc (0:ℝ) (2 * π), (Real.cos t < c ↔ t ∈ Ioo β (2 * π - β)) := by
    intro t ht
    have key : ∀ u ∈ Icc (0:ℝ) π, (Real.cos u < c ↔ β < u) := by
      intro u hu
      rw [← hcos]
      exact Real.strictAntiOn_cos.lt_iff_gt hu ⟨hβ0, hβπ⟩
    rcases le_or_gt t π with h | h
    · rw [key t ⟨ht.1, h⟩]
      constructor
      · intro hb
        refine ⟨hb, ?_⟩
        rcases lt_or_eq_of_le hβπ with hlt | heq
        · linarith
        · linarith [Real.pi_pos]
      · exact fun hb => hb.1
    · have e : Real.cos t = Real.cos (2 * π - t) := (Real.cos_two_pi_sub t).symm
      rw [e, key (2 * π - t) ⟨by linarith [ht.2], by linarith⟩]
      constructor
      · intro hb
        exact ⟨by linarith, by linarith⟩
      · intro hb
        linarith [hb.2]
  refine Or.inr ⟨α + β, α + (2 * π - β), by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · refine hon _ ?_
    rw [show α + β - α = β by ring, hcos]
  · refine hon _ ?_
    rw [show α + (2 * π - β) - α = 2 * π - β by ring, Real.cos_two_pi_sub, hcos]
  · intro θ hθ
    rw [hin]
    have ht : θ - α ∈ Ioo β (2 * π - β) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    exact (hkey _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 ht
  · intro z hz hzb
    have hz' : ‖z - x‖ = ρ := by simpa [dist_eq_norm] using hz
    have e0 : circ x ρ (z - x).arg = z := by
      unfold circ
      rw [← hz', Complex.norm_mul_exp_arg_mul_I]; ring
    set t := toIcoMod Real.two_pi_pos 0 ((z - x).arg - α) with htdef
    have ht : t ∈ Icc (0:ℝ) (2 * π) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 ((z - x).arg - α)
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    have e1 : circ x ρ (α + t) = z := by
      rw [← e0]
      have hk : α + t = (z - x).arg - (toIcoDiv Real.two_pi_pos 0 ((z - x).arg - α) : ℝ) * (2 * π) := by
        rw [htdef, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos, zsmul_eq_mul]; ring
      have hper : Function.Periodic (circ x ρ) (2 * π) := by
        intro θ
        unfold circ
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have : ((2 * π : ℝ) : ℂ) * I = 2 * π * I := by push_cast; ring
        rw [this, Complex.exp_two_pi_mul_I, mul_one]
      rw [hk]
      exact hper.sub_int_mul_eq _
    have h2 : Real.cos t < c := by
      have h := (hin (α + t)).1 (e1 ▸ hzb)
      rwa [show α + t - α = t by ring] at h
    have h3 := (hkey t ht).1 h2
    exact ⟨α + t, ⟨by linarith [h3.1], by linarith [h3.2]⟩, e1⟩

/-- The room condition at a point `q`: two points of the complement near `q` lie in a compact
connected piece of the complement near `q`. -/
def Joined (D : Set ℂ) (q : ℂ) (ℓ ε : ℝ) : Prop :=
  ∀ a ∉ D, ∀ b ∉ D, ‖a - q‖ ≤ ℓ → ‖b - q‖ ≤ ℓ →
    ∃ B : Set ℂ, IsCompact B ∧ IsPreconnected B ∧ Disjoint B D ∧ a ∈ B ∧ b ∈ B ∧ B ⊆ closedBall q ε

/-- **The uniform modulus.** `δ` depends only on `c₀`, `ℓ` and `ε`. -/
theorem disc_modulus {c₀ ℓ ε' ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hℓε : ℓ ≤ ε') (hε' : 2 * ε' ≤ ε)
    (hε1 : ε' ≤ 1 / 2) (hℓc : ℓ < c₀ / 2) (hε'c : ε' < c₀ / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) →
      ContinuousOn ψ (closedBall 0 1) → InjOn ψ (ball 0 1) → MapsTo ψ (ball 0 1) (ball 0 1) →
      ball (ψ 0) c₀ ⊆ ψ '' ball 0 1 →
      ∀ x ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      (∃ Γ : Set ℂ, IsPreconnected Γ ∧ Γ ⊆ ψ '' ball 0 1 ∧ ψ x ∈ Γ ∧ ψ 0 ∈ Γ ∧
        ∀ q ∈ Γ, Joined (ψ '' ball 0 1) q ℓ ε') →
      ‖x - w‖ < δ → ‖ψ x - ψ w‖ ≤ ε := by
  set T : ℝ := 4 * π ^ 2 / ℓ ^ 2 + 1 with hT
  have hT0 : 0 < T := by positivity
  set δ := min (min (1 / 100) (ε / 5)) (Real.exp (-T)) with hδdef
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (Real.exp_pos _)
  have hδ1 : δ ≤ 1 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε / 5 := (min_le_left _ _).trans (min_le_right _ _)
  have hlog : 4 * π ^ 2 < ℓ ^ 2 * -Real.log δ := by
    have h1 : Real.log δ ≤ -T := by
      have := Real.log_le_log hδ0 (min_le_right _ _ : δ ≤ Real.exp (-T))
      rwa [Real.log_exp] at this
    have h2 : ℓ ^ 2 * T = 4 * π ^ 2 + ℓ ^ 2 := by
      rw [hT]; field_simp
    have h3 : ℓ ^ 2 * T ≤ ℓ ^ 2 * -Real.log δ := by
      have h4 : T ≤ -Real.log δ := by linarith
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg ℓ)
    have : 0 < ℓ ^ 2 := by positivity
    linarith
  refine ⟨δ, hδ0, fun ψ hd hc hi hm hroom x hx w hw hΓ hxw => ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hxw' : ‖w - x‖ < δ := by rwa [norm_sub_rev]
  rcases le_or_gt ‖x‖ (1 / 2) with hsmall | hbig
  · -- the interior: a Cauchy estimate
    have hder : ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ‖deriv ψ z‖ ≤ 5 := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hsub : closedBall z (1 / 5) ⊆ ball (0 : ℂ) 1 := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' u z
        linarith
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 1) (f := ψ) (c := z)
        (R := 1 / 5) (by norm_num)
        (DifferentiableOn.diffContOnCl (by
          rw [closure_ball z (by norm_num : (1 / 5 : ℝ) ≠ 0)]; exact hd.mono hsub))
        (fun u hu => by
          have := hm (hsub (sphere_subset_closedBall hu))
          rw [mem_ball_zero_iff] at this
          exact this.le)
      linarith
    have hmx : x ∈ closedBall (0 : ℂ) (3 / 4) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hmw : w ∈ closedBall (0 : ℂ) (3 / 4) := by
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' w x
      linarith
    have h := (convex_closedBall (0 : ℂ) (3 / 4)).norm_image_sub_le_of_norm_deriv_le
      (f := ψ) (C := 5) (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by norm_num) hz))) hder hmw hmx
    rw [norm_sub_rev x w] at hxw
    refine h.trans ?_
    rw [norm_sub_rev x w]
    linarith
  obtain ⟨ρ, hρ, hlen⟩ := short_circle hd hi hm x hδ0 (by linarith) hℓ hlog
  have hρ0 : 0 < ρ := hδ0.trans hρ.1
  have hρ4 : ρ < 1 / 4 := by
    refine hρ.2.trans_le ?_
    have h := Real.sqrt_le_sqrt (hδ1.trans (by norm_num : (1 / 100 : ℝ) ≤ (1 / 4) ^ 2))
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1 / 4)] at h
  have hρx : ρ < ‖x‖ := by linarith
  have hxin : x ∈ ball x ρ ∩ ball (0 : ℂ) 1 := ⟨mem_ball_self hρ0, hx⟩
  have hwin : w ∈ ball x ρ ∩ ball (0 : ℂ) 1 := by
    refine ⟨?_, hw⟩
    rw [mem_ball, dist_eq_norm]
    exact hxw'.trans hρ.1
  -- two points of the circle have images at distance at most `ℓ`
  have hbound : ∀ a b : ℝ, a ≤ b → b ≤ a + 2 * π → (∀ θ ∈ Icc a b, circ x ρ θ ∈ ball (0 : ℂ) 1) →
      ‖ψ (circ x ρ b) - ψ (circ x ρ a)‖ ≤ ℓ := by
    intro a b hab hb hin
    have h1 := arc_bound hd x hρ0.le hab hin
    have h2 := h1.trans ((lintegral_mono_set (Ioc_subset_Ioc_right hb)).trans (hlen a))
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hℓ.le] at h2
  rcases circ_angles hρ0 hx hρx with hfull | ⟨a, b, hab, hb2, hna, hnb, hin, hsurj⟩
  · -- a whole circle in the disc: the maximum principle
    have hsub : closedBall x ρ ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := hfull x.arg
      rw [mem_ball_zero_iff] at h
      have e : ‖circ x ρ x.arg‖ = ‖x‖ + ρ := by
        have : circ x ρ x.arg = ((‖x‖ + ρ : ℝ) : ℂ) * Complex.exp (x.arg * I) := by
          unfold circ
          push_cast
          linear_combination (-1 : ℂ) * Complex.norm_mul_exp_arg_mul_I x
        rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have := norm_le_norm_add_norm_sub' z x
      linarith
    have hmax : ∀ z ∈ closedBall x ρ, ‖ψ z - ψ (circ x ρ 0)‖ ≤ ℓ := by
      intro z hz
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball x ρ) isBounded_ball
        (f := fun u => ψ u - ψ (circ x ρ 0)) ?_ (fun u hu => ?_) ?_
      · refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball x hρ0.ne']
        exact (hd.mono hsub).sub_const _
      · rw [frontier_ball x hρ0.ne'] at hu
        have hu' : ‖u - x‖ = ρ := by simpa [dist_eq_norm] using hu
        set θ := toIocMod Real.two_pi_pos 0 (u - x).arg with hθ
        have hθm : θ ∈ Ioc (0:ℝ) (0 + 2 * π) := toIocMod_mem_Ioc _ _ _
        rw [zero_add] at hθm
        have hu2 : circ x ρ θ = u := by
          have hper : Function.Periodic (circ x ρ) (2 * π) := by
            intro t
            unfold circ
            rw [Complex.ofReal_add, add_mul, Complex.exp_add]
            have : ((2 * π : ℝ) : ℂ) * I = 2 * π * I := by push_cast; ring
            rw [this, Complex.exp_two_pi_mul_I, mul_one]
          have e : θ = (u - x).arg - (toIocDiv Real.two_pi_pos 0 (u - x).arg : ℝ) * (2 * π) := by
            rw [hθ, ← self_sub_toIocDiv_zsmul Real.two_pi_pos, zsmul_eq_mul]
          rw [e, hper.sub_int_mul_eq]
          unfold circ
          rw [← hu', Complex.norm_mul_exp_arg_mul_I]; ring
        have h := hbound 0 θ hθm.1.le (by linarith [hθm.2]) (fun t _ => hfull t)
        rwa [hu2] at h
      · rw [closure_ball x hρ0.ne']
        exact hz
    have h1 := hmax x (mem_closedBall_self hρ0.le)
    have h2 := hmax w (ball_subset_closedBall hwin.1)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (ψ x) (ψ (circ x ρ 0)) (ψ w)
    rw [norm_sub_rev (ψ (circ x ρ 0))] at h3
    linarith
  -- a crosscut
  obtain ⟨Γ, hΓc, hΓD, hΓx, hΓ0, hΓj⟩ := hΓ
  set D := ψ '' ball 0 1 with hD
  have hDo : IsOpen D := disc_open hd hi Subset.rfl isOpen_ball
  set Vi := ball x ρ ∩ ball (0 : ℂ) 1 with hVi
  set Vo := ball (0 : ℂ) 1 \ closedBall x ρ with hVo
  have h0o : (0 : ℂ) ∈ Vo := by
    refine ⟨mem_ball_self one_pos, ?_⟩
    rw [mem_closedBall, dist_zero_left]
    exact not_le.2 hρx
  have hVio : IsOpen Vi := isOpen_ball.inter isOpen_ball
  have hVoo : IsOpen Vo := isOpen_ball.sdiff isClosed_closedBall
  have hsplit : ∀ C : Set ℂ, IsPreconnected C → C ⊆ D → (C ∩ ψ '' Vi).Nonempty →
      (C ∩ ψ '' Vo).Nonempty → ∃ q ∈ C, ∃ θ ∈ Ioo a b, ψ (circ x ρ θ) = q := by
    intro C hC hCD h1 h2
    by_contra hcon
    have hcov : C ⊆ ψ '' Vi ∪ ψ '' Vo := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := hCD hq
      rcases lt_trichotomy (dist z x) ρ with h | h | h
      · exact Or.inl ⟨z, ⟨h, hz⟩, rfl⟩
      · obtain ⟨θ, hθ, e⟩ := hsurj z h hz
        exact absurd ⟨ψ z, hq, θ, hθ, by rw [e]⟩ hcon
      · exact Or.inr ⟨z, ⟨hz, fun h' => absurd (mem_closedBall.1 h') (not_le.2 h)⟩, rfl⟩
    have hdis : Disjoint (ψ '' Vi) (ψ '' Vo) := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨u, hu, e⟩
      have := hi hu.1 hz.2 e
      subst this
      exact hu.2 (ball_subset_closedBall hz.1)
    obtain ⟨q, hq⟩ := hC _ _ (disc_open hd hi inter_subset_right hVio)
      (disc_open hd hi sdiff_subset hVoo) hcov h1 h2
    exact hdis.ne_of_mem hq.2.1 hq.2.2 rfl
  obtain ⟨q, hqΓ, θ, hθ, hθq⟩ := hsplit Γ hΓc hΓD ⟨ψ x, hΓx, x, hxin, rfl⟩ ⟨ψ 0, hΓ0, 0, h0o, rfl⟩
  have hclosed : ∀ t ∈ Icc a b, circ x ρ t ∈ closedBall (0 : ℂ) 1 := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with h1 | h1
    · rcases lt_or_eq_of_le ht.2 with h2 | h2
      · exact ball_subset_closedBall (hin t ⟨h1, h2⟩)
      · rw [mem_closedBall_zero_iff, h2, hnb]
    · rw [mem_closedBall_zero_iff, ← h1, hna]
  set f : ℝ → ℂ := fun t => ψ (circ x ρ t) with hf
  have hfc : ContinuousOn f (Icc a b) := hc.comp (circ_cont x ρ).continuousOn hclosed
  have hab' : a < b := hθ.1.trans hθ.2
  -- the whole closed arc is near `q`
  have hopen : ∀ t ∈ Ioo a b, ‖f t - q‖ ≤ ℓ := by
    intro t ht
    have key : ∀ s u : ℝ, s ∈ Ioo a b → u ∈ Ioo a b → s ≤ u → ‖f u - f s‖ ≤ ℓ := by
      intro s u hs hu hsu
      refine hbound s u hsu (by linarith [hs.1, hu.2]) fun v hv => hin v ?_
      exact ⟨hs.1.trans_le hv.1, hv.2.trans_lt hu.2⟩
    rw [← hθq]
    rcases le_total θ t with h | h
    · exact key θ t hθ ht h
    · rw [norm_sub_rev]; exact key t θ ht hθ h
  have harc : ∀ t ∈ Icc a b, ‖f t - q‖ ≤ ℓ := by
    intro t ht
    have h : MapsTo f (closure (Ioo a b)) (closedBall q ℓ) := by
      refine MapsTo.closure_of_continuousOn (fun s hs => ?_) (by rwa [closure_Ioo hab'.ne])
        |>.mono_right isClosed_closedBall.closure_subset
      rw [mem_closedBall, dist_eq_norm]
      exact hopen s hs
    rw [closure_Ioo hab'.ne] at h
    have := h ht
    rwa [mem_closedBall, dist_eq_norm] at this
  have haD : f a ∉ D := disc_boundary hd hc hi hna
  have hbD : f b ∉ D := disc_boundary hd hc hi hnb
  obtain ⟨B, hBk, hBc, hBD, haB, hbB, hBq⟩ := hΓj q hqΓ (f a) haD (f b) hbD
    (harc a (left_mem_Icc.2 hab)) (harc b (right_mem_Icc.2 hab))
  -- the room around `ψ 0`
  have hfar : ψ 0 ∉ closedBall q ε' := by
    intro h
    rw [mem_closedBall, dist_eq_norm] at h
    have h1 : f a ∉ ball (ψ 0) c₀ := fun h' => haD (hroom h')
    rw [mem_ball, dist_eq_norm, not_lt] at h1
    have h2 := harc a (left_mem_Icc.2 hab)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (f a) q (ψ 0)
    rw [norm_sub_rev q] at h3
    linarith
  have hq1 : ‖q‖ < 1 := by
    obtain ⟨z, hz, rfl⟩ := hΓD hqΓ
    simpa using hm hz
  have hnear : ∀ z ∈ Vi, ψ z ∈ closedBall q ε' := by
    intro z hz
    by_contra hzfar
    set F1 := closedBall (0 : ℂ) 2 \ D with hF1
    set F2 := B ∪ f '' Icc a b with hF2
    have hF2q : F2 ⊆ closedBall q ε' := by
      rintro u (hu | ⟨t, ht, rfl⟩)
      · exact hBq hu
      · rw [mem_closedBall, dist_eq_norm]
        exact (harc t ht).trans hℓε
    have h12 : F1 ∩ F2 = B := by
      refine Subset.antisymm ?_ fun u hu => ⟨⟨?_, fun h => hBD.ne_of_mem hu h rfl⟩, Or.inl hu⟩
      · rintro u ⟨h1, h2 | ⟨t, ht, rfl⟩⟩
        · exact h2
        rcases lt_or_eq_of_le ht.1 with h3 | h3
        · rcases lt_or_eq_of_le ht.2 with h4 | h4
          · exact absurd ⟨_, hin t ⟨h3, h4⟩, rfl⟩ h1.2
          · rw [h4]; exact hbB
        · rw [← h3]; exact haB
      · have h := hBq hu
        rw [mem_closedBall, dist_eq_norm] at h
        rw [mem_closedBall_zero_iff]
        have := norm_le_norm_add_norm_sub' u q
        linarith
    have hDF1 : D ⊆ F1ᶜ := fun u hu h => h.2 hu
    have hzD : ψ z ∈ D := ⟨z, hz.2, rfl⟩
    have h0D : ψ 0 ∈ D := ⟨0, mem_ball_self one_pos, rfl⟩
    have hzF : ψ z ∉ F1 ∪ F2 := by
      rintro (h | h)
      · exact h.2 hzD
      · exact hzfar (hF2q h)
    have h0F : ψ 0 ∉ F1 ∪ F2 := by
      rintro (h | h)
      · exact h.2 h0D
      · exact hfar (hF2q h)
    have hDc : IsPreconnected D :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hc.mono ball_subset_closedBall)
    have h1 : ψ 0 ∈ connectedComponentIn F1ᶜ (ψ z) :=
      hDc.subset_connectedComponentIn hzD hDF1 h0D
    have h2 : ψ 0 ∈ connectedComponentIn F2ᶜ (ψ z) :=
      (compl_closedBall_preconnected q ((hℓ.le.trans hℓε))).subset_connectedComponentIn
        (mem_compl hzfar) (compl_subset_compl.2 hF2q) (mem_compl hfar)
    have h3 := QuantumZipper.CA.Topo.janiszewski (A := F1) (B := F2)
      ((isCompact_closedBall _ _).diff hDo) (hBk.union (isCompact_Icc.image_of_continuousOn hfc))
      (h12 ▸ hBc) hzF h0F h1 h2
    set C := connectedComponentIn (F1 ∪ F2)ᶜ (ψ z) with hC
    have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
    have hzC : ψ z ∈ C := mem_connectedComponentIn hzF
    have hCD : C ⊆ D := by
      refine hCc.subset_left_of_subset_union hDo (isClosed_closedBall (x := (0:ℂ)) (ε := 2)).isOpen_compl
        ?_ (fun u hu => ?_) ⟨ψ z, hzC, hzD⟩
      · rw [disjoint_left]
        intro u hu h
        refine h (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) ?_)
        obtain ⟨v, hv, rfl⟩ := hu
        exact ball_subset_closedBall (hm hv)
      · by_cases h : u ∈ closedBall (0 : ℂ) 2
        · refine Or.inl ?_
          by_contra h'
          exact connectedComponentIn_subset _ _ hu (Or.inl ⟨h, h'⟩)
        · exact Or.inr h
    obtain ⟨r, hr, t, ht, e⟩ := hsplit C hCc hCD ⟨ψ z, hzC, z, hz, rfl⟩ ⟨ψ 0, h3, 0, h0o, rfl⟩
    exact connectedComponentIn_subset _ _ hr (Or.inr (Or.inr ⟨t, Ioo_subset_Icc_self ht, e⟩))
  have h1 := hnear x hxin
  have h2 := hnear w hwin
  rw [mem_closedBall, dist_eq_norm] at h1 h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (ψ x) q (ψ w)
  rw [norm_sub_rev q] at h3
  linarith

end IGBlueprint.Lib.N11_4
