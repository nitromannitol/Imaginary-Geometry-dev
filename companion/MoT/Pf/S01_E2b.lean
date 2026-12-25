import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The radial part of a three-dimensional Gaussian step

The density of `‖v + W‖`, `W` a centred Gaussian vector of variance `s` per coordinate and `‖v‖ = x > 0`,
is at most `(y/x)` times the one-dimensional Gaussian density of mean `x`. By induction over the steps of
a random walk the products telescope, so the norm of the walk has a law which is bounded by
(last value)/(first value) times the law of the one-dimensional walk.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace MoT.Pf.S01_E2

/-- Polar coordinates for a radial function of two Gaussian variables. -/
lemma lintegral_two_gaussian {s : ℝ≥0} (hs : s ≠ 0) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ a, ∫⁻ b, G (a ^ 2 + b ^ 2) ∂gaussianReal 0 s ∂gaussianReal 0 s =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / s * exp (-r ^ 2 / (2 * s))) * G (r ^ 2) := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
  have mpdf := measurable_gaussianPDF 0 s
  set h : ℝ × ℝ → ℝ≥0∞ := fun p =>
    gaussianPDF 0 s p.1 * gaussianPDF 0 s p.2 * G (p.1 ^ 2 + p.2 ^ 2) with hh
  have mh : Measurable h :=
    ((mpdf.comp measurable_fst).mul (mpdf.comp measurable_snd)).mul
      (hG.comp (by fun_prop))
  have e1 : ∫⁻ a, ∫⁻ b, G (a ^ 2 + b ^ 2) ∂gaussianReal 0 s ∂gaussianReal 0 s = ∫⁻ p, h p := by
    have inner : ∀ a, ∫⁻ b, G (a ^ 2 + b ^ 2) ∂gaussianReal 0 s =
        ∫⁻ b, gaussianPDF 0 s b * G (a ^ 2 + b ^ 2) := fun a => by
      rw [gaussianReal_of_var_ne_zero 0 hs,
        lintegral_withDensity_eq_lintegral_mul _ mpdf (g := fun b => G (a ^ 2 + b ^ 2))
          (by exact hG.comp (by fun_prop))]
      rfl
    have mi : Measurable fun a => ∫⁻ b, gaussianPDF 0 s b * G (a ^ 2 + b ^ 2) :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => gaussianPDF 0 s p.2 * G (p.1 ^ 2 + p.2 ^ 2))
        ((mpdf.comp measurable_snd).mul (hG.comp (by fun_prop)))
    simp_rw [inner]
    rw [gaussianReal_of_var_ne_zero 0 hs, lintegral_withDensity_eq_lintegral_mul _ mpdf mi,
      Measure.volume_eq_prod, lintegral_prod _ mh.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [Pi.mul_apply, ← lintegral_const_mul _ (by exact mpdf.mul (hG.comp (by fun_prop)))]
    simp_rw [hh, mul_assoc]
  set k : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r / s * exp (-r ^ 2 / (2 * s))) * G (r ^ 2) with hk
  have mk : Measurable k := (Measurable.ennreal_ofReal (by fun_prop)).mul (hG.comp (by fun_prop))
  have e2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • h (polarCoord.symm p) =
      ENNReal.ofReal (2 * π)⁻¹ * k p.1 := by
    rintro ⟨r, θ⟩ hp
    have hr : (0 : ℝ) < r := hp.1
    have hsq : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq θ
    simp only [polarCoord_symm_apply, hh, hk, gaussianPDF, smul_eq_mul, hsq, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_mul (mul_nonneg hr.le (gaussianPDFReal_nonneg _ _ _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hexp : exp (-(r * cos θ) ^ 2 / (2 * s)) * exp (-(r * sin θ) ^ 2 / (2 * s))
        = exp (-r ^ 2 / (2 * s)) := by
      rw [← exp_add, ← add_div, ← neg_add, hsq]
    have hsqrt : √(2 * π * s) * √(2 * π * s) = 2 * π * s := mul_self_sqrt (by positivity)
    simp only [gaussianPDFReal, sub_zero]
    rw [show r * ((√(2 * π * s))⁻¹ * exp (-(r * cos θ) ^ 2 / (2 * s))) *
          ((√(2 * π * s))⁻¹ * exp (-(r * sin θ) ^ 2 / (2 * s)))
        = r * (√(2 * π * s) * √(2 * π * s))⁻¹ *
          (exp (-(r * cos θ) ^ 2 / (2 * s)) * exp (-(r * sin θ) ^ 2 / (2 * s))) by
        rw [mul_inv]; ring, hexp, hsqrt]
    field_simp
  rw [e1, ← lintegral_comp_polarCoord_symm, setLIntegral_congr_fun polarCoord.open_target.measurableSet e2,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by exact ((mk.comp measurable_fst).const_mul _).aemeasurable)]
  refine lintegral_congr fun r => ?_
  dsimp only
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    mul_assoc, mul_comm (k r), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (2 * π)⁻¹ * (π - -π) = 1 by field_simp; ring, ENNReal.ofReal_one, one_mul]

lemma integral_sin_exp {c : ℝ} (hc : 0 < c) :
    ∫⁻ φ in Ioo 0 π, ENNReal.ofReal (sin φ * exp (c * cos φ)) ≤ ENNReal.ofReal (exp c / c) := by
  have hcont : Continuous fun φ => sin φ * exp (c * cos φ) := by fun_prop
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc 0 π)] fun φ => sin φ * exp (c * cos φ) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun φ hφ => ?_
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1.le hφ.2) (exp_pos _).le
  have hint : ∫ φ in (0 : ℝ)..π, sin φ * exp (c * cos φ) = (exp c - exp (-c)) / c := by
    have hd : ∀ φ : ℝ, HasDerivAt (fun φ => -exp (c * cos φ) / c) (sin φ * exp (c * cos φ)) φ := by
      intro φ
      have := ((((hasDerivAt_cos φ).const_mul c).exp).neg).div_const c
      refine this.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ) (hcont.intervalIntegrable _ _),
      cos_pi, cos_zero, mul_one, mul_neg_one]
    ring
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc) h0,
    ← intervalIntegral.integral_of_le pi_pos.le, hint]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (sub_le_self _ (exp_pos _).le) hc.le)

/-- **The one-step bound.** -/
theorem radial_bound {x : ℝ} (hx : 0 < x) {s : ℝ≥0} (hs : s ≠ 0) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, F (√((x + a) ^ 2 + b ^ 2 + c ^ 2)) ∂gaussianReal 0 s ∂gaussianReal 0 s
        ∂gaussianReal 0 s ≤
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y / x) * gaussianPDF x s y * F y := by
  have hs' : (0 : ℝ) < s := lt_of_le_of_ne s.2 (fun h => hs (NNReal.coe_eq_zero.1 h.symm))
  have mpdf := measurable_gaussianPDF x s
  set k : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.2 / s * exp (-p.2 ^ 2 / (2 * s))) * F (√(p.1 ^ 2 + p.2 ^ 2)) with hk
  have mk : Measurable k :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul (hF.comp (by fun_prop))
  set h : ℝ × ℝ → ℝ≥0∞ := (univ ×ˢ Ioi (0 : ℝ)).indicator (fun p => gaussianPDF x s p.1 * k p) with hh
  have mh : Measurable h :=
    ((mpdf.comp measurable_fst).mul mk).indicator (MeasurableSet.univ.prod measurableSet_Ioi)
  have e1 : ∫⁻ a, ∫⁻ b, ∫⁻ c, F (√((x + a) ^ 2 + b ^ 2 + c ^ 2)) ∂gaussianReal 0 s ∂gaussianReal 0 s
      ∂gaussianReal 0 s = ∫⁻ p, h p := by
    have two : ∀ z : ℝ, ∫⁻ b, ∫⁻ c, F (√(z ^ 2 + b ^ 2 + c ^ 2)) ∂gaussianReal 0 s ∂gaussianReal 0 s
        = ∫⁻ r in Ioi (0 : ℝ), k (z, r) := by
      intro z
      have := lintegral_two_gaussian hs (fun u => F (√(z ^ 2 + u))) (hF.comp (by fun_prop))
      simpa only [← add_assoc] using this
    have mm : Measurable fun z => ∫⁻ r in Ioi (0 : ℝ), k (z, r) := mk.lintegral_prod_right'
    simp_rw [two]
    have shift : (gaussianReal 0 s).map (x + ·) = gaussianReal x s := by
      rw [gaussianReal_map_const_add, zero_add]
    rw [← lintegral_map mm (measurable_const_add x), shift, gaussianReal_of_var_ne_zero x hs,
      lintegral_withDensity_eq_lintegral_mul _ mpdf mm, Measure.volume_eq_prod,
      lintegral_prod _ mh.aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Pi.mul_apply, ← lintegral_const_mul _ (by exact mk.comp measurable_prodMk_left),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [hh, indicator, hr]
  set C : ℝ := (√(2 * π * s))⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  -- the polar integrand in `(y, φ)`
  set g : ℝ → ℝ → ℝ := fun y φ =>
    C * (y ^ 2 / s) * exp (-(x ^ 2 + y ^ 2) / (2 * s)) * (sin φ * exp (x * y / s * cos φ)) with hg
  have e2 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • h (polarCoord.symm p) =
      (univ ×ˢ Ioo (0 : ℝ) π).indicator (fun q => ENNReal.ofReal (g q.1 q.2) * F q.1) p := by
    rintro ⟨y, φ⟩ hp
    have hy : (0 : ℝ) < y := hp.1
    have hφ : φ ∈ Ioo (-π) π := hp.2
    have hsq : (y * cos φ) ^ 2 + (y * sin φ) ^ 2 = y ^ 2 := by
      linear_combination y ^ 2 * cos_sq_add_sin_sq φ
    by_cases h0 : 0 < φ
    · have hsin : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 hφ.2
      have m1 : (y * cos φ, y * sin φ) ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨trivial, mul_pos hy hsin⟩
      have m2 : (y, φ) ∈ univ ×ˢ Ioo (0 : ℝ) π := ⟨trivial, h0, hφ.2⟩
      rw [polarCoord_symm_apply, hh, indicator_of_mem m1, indicator_of_mem m2]
      simp only [hk, gaussianPDF, smul_eq_mul, hsq, sqrt_sq hy.le, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul (by
        exact mul_nonneg hy.le (gaussianPDFReal_nonneg _ _ _))]
      congr 1
      have hexp : exp (-(y * cos φ - x) ^ 2 / (2 * s)) * exp (-(y * sin φ) ^ 2 / (2 * s))
          = exp (-(x ^ 2 + y ^ 2) / (2 * s)) * exp (x * y / s * cos φ) := by
        rw [← exp_add, ← exp_add]
        congr 1
        field_simp
        linear_combination (-1 : ℝ) * hsq
      simp only [gaussianPDFReal, hg, ← hC]
      linear_combination (C * y ^ 2 * sin φ / s) * hexp
    · have hsin : sin φ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h0) hφ.1.le
      have m1 : (y * cos φ, y * sin φ) ∉ univ ×ˢ Ioi (0 : ℝ) := fun hm =>
        (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hy.le hsin)) hm.2
      have m2 : (y, φ) ∉ univ ×ˢ Ioo (0 : ℝ) π := fun hm => h0 hm.2.1
      rw [polarCoord_symm_apply, hh, indicator_of_notMem m1, indicator_of_notMem m2, smul_zero]
  have mg : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (g q.1 q.2) * F q.1 :=
    (Measurable.ennreal_ofReal (by fun_prop)).mul (hF.comp measurable_fst)
  have hsub : (univ ×ˢ Ioo (0 : ℝ) π) ∩ polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π := by
    rw [polarCoord_target, prod_inter_prod, univ_inter]
    congr 1
    exact inter_eq_left.2 (Ioo_subset_Ioo_left (neg_nonpos.2 pi_pos.le))
  rw [e1, ← lintegral_comp_polarCoord_symm, setLIntegral_congr_fun polarCoord.open_target.measurableSet e2,
    setLIntegral_indicator (MeasurableSet.univ.prod measurableSet_Ioo), hsub, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ mg.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hc : 0 < x * y / s := by positivity
  set D : ℝ := C * (y ^ 2 / s) * exp (-(x ^ 2 + y ^ 2) / (2 * s)) with hD
  have hD0 : 0 ≤ D := by positivity
  have msin : Measurable fun φ => ENNReal.ofReal (sin φ * exp (x * y / s * cos φ)) := by fun_prop
  have e3 : ∀ φ, ENNReal.ofReal (g y φ) * F y =
      (ENNReal.ofReal D * F y) * ENNReal.ofReal (sin φ * exp (x * y / s * cos φ)) := fun φ => by
    simp only [hg, ← hD]
    rw [ENNReal.ofReal_mul hD0]; ring
  simp_rw [e3]
  rw [lintegral_const_mul _ msin]
  refine (mul_le_mul_right (integral_sin_exp hc) _).trans (le_of_eq ?_)
  rw [mul_right_comm, ← ENNReal.ofReal_mul hD0, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hexp : exp (-(x ^ 2 + y ^ 2) / (2 * s)) * exp (x * y / s) = exp (-(y - x) ^ 2 / (2 * s)) := by
    rw [← exp_add]; congr 1; field_simp; ring
  simp only [hD, gaussianPDFReal, ← hC, ← hexp]
  field_simp

end MoT.Pf.S01_E2
