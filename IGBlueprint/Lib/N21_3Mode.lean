import IGBlueprint.Lib.N21_3GreenRad

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ComplexConjugate

open InnerProductSpace (HarmonicOnNhd)

/-! # Node 21.3: the linear modes of a holomorphic function against a radial bump

IG.tex: "sine and cosine of the angle times a radial bump normalized on the linear modes".
For `H` holomorphic near `B̄(0, δ)` and a continuous radial `a` supported in `B̄(0, δ)`:

  `∫ a(w) Re w · Re H(w) dw =  Re H'(0)/2 · ∫ a(w) |w|² dw`   (`integral_re_mul_re`),
  `∫ a(w) Im w · Re H(w) dw = −Im H'(0)/2 · ∫ a(w) |w|² dw`   (`integral_im_mul_re`).

Proof: `Re w Re H = (Re(wH) + Re(w̄H))/2`, `w̄H = w̄H(0) + |w|² K` with `K = dslope H 0`, and the
mean value property against radial tests for the harmonic functions `Re(wH)`, `Re(w̄ H(0))`
(both `0` at the centre) and `Re K` (`Re H'(0)` at the centre). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section Mode

variable {V : Set ℂ} {H : ℂ → ℂ} {δ : ℝ} {a : ℂ → ℝ}

/-- A function continuous on the ball times a test vanishing off it is integrable. -/
theorem integrable_mul_of_continuousOn {h : ℂ → ℝ} (hh : ContinuousOn h (closedBall 0 δ))
    (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0) :
    Integrable (fun w => h w * a w) := by
  have h1 : IntegrableOn (fun w => h w * a w) (closedBall 0 δ) :=
    (hh.mul hac.continuousOn).integrableOn_compact (isCompact_closedBall 0 δ)
  refine (integrableOn_iff_integrable_of_support_subset fun w hw => ?_).1 h1
  rw [mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hw (by simp only [hsupp w (not_le.1 hlt), mul_zero])

theorem harmonicOnNhd_re_of_differentiableOn (hV : IsOpen V) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F V) : HarmonicOnNhd (fun w => (F w).re) V :=
  fun _ hz => (hF.analyticAt (hV.mem_nhds hz)).harmonicAt_re

theorem harmonicOnNhd_im_of_differentiableOn (hV : IsOpen V) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F V) : HarmonicOnNhd (fun w => (F w).im) V :=
  fun _ hz => (hF.analyticAt (hV.mem_nhds hz)).harmonicAt_im

theorem dslope_decomp (w : ℂ) : H w = H 0 + w * dslope H 0 w := by
  have := sub_smul_dslope H 0 w
  rw [sub_zero, smul_eq_mul] at this
  rw [this]; ring

theorem norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

variable (hδ : 0 ≤ δ) (hV : IsOpen V) (hH : DifferentiableOn ℂ H V) (hB : closedBall 0 δ ⊆ V)
  (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
include hδ hV hH hB hac hsupp hrad

/-- The mean value property at the centre in the form used here. -/
theorem mv_zero {g : ℂ → ℝ} (hg : HarmonicOnNhd g V) {b : ℂ → ℝ} (hbc : Continuous b)
    (hbs : ∀ x, δ < ‖x‖ → b x = 0) (hbr : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) :
    ∫ w, g w * b w = g 0 * ∫ w, b w :=
  integral_mul_radial hV hg hB hbc (fun x hx => hbs x (by rwa [sub_zero] at hx))
    (fun c y => by simp only [zero_add]; exact hbr c y)

theorem mode_terms :
    (∫ w, (w * H w).re * a w = 0) ∧ (∫ w, (w * H w).im * a w = 0) ∧
    (∫ w, (w * conj (H 0)).re * a w = 0) ∧ (∫ w, (w * conj (H 0)).im * a w = 0) ∧
    ∫ w, (dslope H 0 w).re * (a w * ‖w‖ ^ 2) = (deriv H 0).re * ∫ w, a w * ‖w‖ ^ 2 ∧
    ∫ w, (dslope H 0 w).im * (a w * ‖w‖ ^ 2) = (deriv H 0).im * ∫ w, a w * ‖w‖ ^ 2 := by
  have h0V : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  have hwH : DifferentiableOn ℂ (fun w => w * H w) V := differentiableOn_id.mul hH
  have hwc : DifferentiableOn ℂ (fun w => w * conj (H 0)) V :=
    differentiableOn_id.mul (differentiableOn_const _)
  have hK : DifferentiableOn ℂ (dslope H 0) V :=
    (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).2 hH
  have hbc : Continuous fun w : ℂ => a w * ‖w‖ ^ 2 := hac.mul (continuous_norm.pow 2)
  have hbs : ∀ x, δ < ‖x‖ → a x * ‖x‖ ^ 2 = 0 := fun x hx => by rw [hsupp x hx, zero_mul]
  have hbr : ∀ (c : Circle) (y : ℂ), a (c * y) * ‖c * y‖ ^ 2 = a y * ‖y‖ ^ 2 :=
    fun c y => by rw [hrad, norm_mul, Circle.norm_coe, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mv_zero hδ hV hH hB hac hsupp hrad (harmonicOnNhd_re_of_differentiableOn hV hwH) hac
      hsupp hrad]; simp
  · rw [mv_zero hδ hV hH hB hac hsupp hrad (harmonicOnNhd_im_of_differentiableOn hV hwH) hac
      hsupp hrad]; simp
  · rw [mv_zero hδ hV hH hB hac hsupp hrad (harmonicOnNhd_re_of_differentiableOn hV hwc) hac
      hsupp hrad]; simp
  · rw [mv_zero hδ hV hH hB hac hsupp hrad (harmonicOnNhd_im_of_differentiableOn hV hwc) hac
      hsupp hrad]; simp
  · rw [mv_zero hδ hV hH hB hac hsupp hrad (harmonicOnNhd_re_of_differentiableOn hV hK) hbc
      hbs hbr, dslope_same]
  · rw [mv_zero hδ hV hH hB hac hsupp hrad (harmonicOnNhd_im_of_differentiableOn hV hK) hbc
      hbs hbr, dslope_same]

/-- **The cosine mode.** -/
theorem integral_re_mul_re :
    ∫ w, a w * w.re * (H w).re = (deriv H 0).re / 2 * ∫ w, a w * ‖w‖ ^ 2 := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := mode_terms hδ hV hH hB hac hsupp hrad
  have hcont : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F V → ContinuousOn (fun w => (F w).re)
      (closedBall 0 δ) := fun hF => (Complex.continuous_re.comp_continuousOn hF.continuousOn).mono hB
  have h0V : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  have hK : DifferentiableOn ℂ (dslope H 0) V :=
    (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).2 hH
  have hwH : DifferentiableOn ℂ (fun w => w * H w) V := differentiableOn_id.mul hH
  have hwc : DifferentiableOn ℂ (fun w => w * conj (H 0)) V :=
    differentiableOn_id.mul (differentiableOn_const _)
  have i1 : Integrable (fun w => (w * H w).re * a w) :=
    integrable_mul_of_continuousOn (hcont hwH) hac hsupp
  have i2 : Integrable (fun w => (w * conj (H 0)).re * a w) :=
    integrable_mul_of_continuousOn (hcont hwc) hac hsupp
  have i3 : Integrable (fun w => (dslope H 0 w).re * (a w * ‖w‖ ^ 2)) :=
    integrable_mul_of_continuousOn (a := fun w => a w * ‖w‖ ^ 2) (hcont hK)
      (hac.mul (continuous_norm.pow 2)) (fun x hx => by simp only [hsupp x hx, zero_mul])
  have hpt : (fun w => a w * w.re * (H w).re) = fun w =>
      (1 / 2) * ((w * H w).re * a w) + (1 / 2) * ((w * conj (H 0)).re * a w) +
        (1 / 2) * ((dslope H 0 w).re * (a w * ‖w‖ ^ 2)) := by
    funext w
    have hd := dslope_decomp (H := H) w
    rw [norm_sq_eq]
    conv_lhs => rw [hd]
    conv_rhs => rw [show w * H w = w * (H 0 + w * dslope H 0 w) by rw [← hd]]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have i12 : Integrable (fun w => (1 / 2 : ℝ) * ((w * H w).re * a w) +
      (1 / 2 : ℝ) * ((w * conj (H 0)).re * a w)) := (i1.const_mul _).add (i2.const_mul _)
  rw [hpt, integral_add i12 (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h3, h5]
  ring

/-- **The sine mode.** -/
theorem integral_im_mul_re :
    ∫ w, a w * w.im * (H w).re = -((deriv H 0).im / 2) * ∫ w, a w * ‖w‖ ^ 2 := by
  obtain ⟨-, h2, -, h4, -, h6⟩ := mode_terms hδ hV hH hB hac hsupp hrad
  have hcont : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F V → ContinuousOn (fun w => (F w).im)
      (closedBall 0 δ) := fun hF => (Complex.continuous_im.comp_continuousOn hF.continuousOn).mono hB
  have h0V : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  have hK : DifferentiableOn ℂ (dslope H 0) V :=
    (Complex.differentiableOn_dslope (hV.mem_nhds h0V)).2 hH
  have hwH : DifferentiableOn ℂ (fun w => w * H w) V := differentiableOn_id.mul hH
  have hwc : DifferentiableOn ℂ (fun w => w * conj (H 0)) V :=
    differentiableOn_id.mul (differentiableOn_const _)
  have i1 : Integrable (fun w => (w * H w).im * a w) :=
    integrable_mul_of_continuousOn (hcont hwH) hac hsupp
  have i2 : Integrable (fun w => (w * conj (H 0)).im * a w) :=
    integrable_mul_of_continuousOn (hcont hwc) hac hsupp
  have i3 : Integrable (fun w => (dslope H 0 w).im * (a w * ‖w‖ ^ 2)) :=
    integrable_mul_of_continuousOn (a := fun w => a w * ‖w‖ ^ 2) (hcont hK)
      (hac.mul (continuous_norm.pow 2)) (fun x hx => by simp only [hsupp x hx, zero_mul])
  have hpt : (fun w => a w * w.im * (H w).re) = fun w =>
      (1 / 2) * ((w * H w).im * a w) + (1 / 2) * ((w * conj (H 0)).im * a w) -
        (1 / 2) * ((dslope H 0 w).im * (a w * ‖w‖ ^ 2)) := by
    funext w
    have hd := dslope_decomp (H := H) w
    rw [norm_sq_eq]
    conv_lhs => rw [hd]
    conv_rhs => rw [show w * H w = w * (H 0 + w * dslope H 0 w) by rw [← hd]]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have i12 : Integrable (fun w => (1 / 2 : ℝ) * ((w * H w).im * a w) +
      (1 / 2 : ℝ) * ((w * conj (H 0)).im * a w)) := (i1.const_mul _).add (i2.const_mul _)
  rw [hpt, integral_sub i12 (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, h2, h4, h6]
  ring

end Mode

end IGBlueprint.Lib.N21_3
