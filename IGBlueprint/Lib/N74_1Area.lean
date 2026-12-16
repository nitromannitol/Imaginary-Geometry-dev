import IGBlueprint.Lib.N74_1Arc

/-!
# Node 74.1: the area formula for univalent maps

`volume (f '' s) = ∫⁻ z in s, ‖f' z‖²` for `f` injective and holomorphic on an open set
(`volume_image`), and the length–area (Courant–Lebesgue) estimate: for a measurable weight `g`,
some radius `r ∈ (a, b)` has `ell g ζ r ^ 2 * log (b / a) ≤ 2π ∫ g²` (`exists_good_radius`), and
`ell` bounds the displacement of a holomorphic map along an arc of that circle
(`enorm_sub_le_ell`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N74_1Area

/-- The determinant of complex multiplication by `c`, as a real linear map, is `‖c‖²`. -/
theorem det_smulRight (c : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

/-- **Area formula.** -/
theorem volume_image {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    (hi : InjOn f s) :
    volume (f '' s) = ∫⁻ z in s, ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
  have hd : ∀ z ∈ s, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) s z :=
    fun z hz => ((hf.differentiableAt (hs.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs.measurableSet hd hi
    (fun _ => 1)
  simp only [mul_one, lintegral_const, det_smulRight] at h
  rw [one_mul, Measure.restrict_apply_univ] at h
  rw [h]
  refine setLIntegral_congr_fun hs.measurableSet fun z _ => ?_
  rw [abs_of_nonneg (by positivity)]

/-! ### Length–area: a good radius -/

open scoped ENNReal Real

/-- The point at radius `r` and angle `θ` around `ζ`. -/
def pz (ζ : ℂ) (r θ : ℝ) : ℂ := ζ + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)

theorem continuous_pz (ζ : ℂ) : Continuous fun p : ℝ × ℝ => pz ζ p.1 p.2 := by
  unfold pz; fun_prop

theorem continuous_pz' (ζ : ℂ) (r : ℝ) : Continuous (pz ζ r) := by
  unfold pz; fun_prop

/-- The weighted length `∫ g(ζ + r e^{iθ}) r dθ` of the circle of radius `r` around `ζ`. -/
def ell (g : ℂ → ℝ≥0∞) (ζ : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (-π) π, g (pz ζ r θ) * ENNReal.ofReal r

theorem measurable_ell {g : ℂ → ℝ≥0∞} (hg : Measurable g) (ζ : ℂ) : Measurable (ell g ζ) := by
  have h : Measurable fun p : ℝ × ℝ => g (pz ζ p.1 p.2) * ENNReal.ofReal p.1 :=
    (hg.comp (continuous_pz ζ).measurable).mul (ENNReal.measurable_ofReal.comp measurable_fst)
  exact h.lintegral_prod_right'

/-- **Polar coordinates.** -/
theorem polar_le (G : ℂ → ℝ≥0∞) (hG : Measurable G) (ζ : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, G (pz ζ r θ) ≤ ∫⁻ z, G z := by
  rw [← lintegral_add_left_eq_self G ζ, ← Complex.lintegral_comp_polarCoord_symm]
  show _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 • G (ζ + Complex.polarCoord.symm p)
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (pz ζ p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hG.comp (continuous_pz ζ).measurable)
  have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π :=
    prod_mono (fun r hr => lt_of_le_of_lt ha hr.1) subset_rfl
  calc ∫⁻ r in Ioo a b, ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, G (pz ζ r θ)
      = ∫⁻ p in Ioo a b ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * G (pz ζ p.1 p.2) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
        refine lintegral_congr fun r => ?_
        exact (lintegral_const_mul _ (hG.comp (continuous_pz' ζ r).measurable)).symm
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * G (pz ζ p.1 p.2) :=
        lintegral_mono_set hsub
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          ENNReal.ofReal p.1 • G (ζ + Complex.polarCoord.symm p) := by
        refine lintegral_congr fun p => ?_
        rw [Complex.polarCoord_symm_apply]
        rfl

/-- **Cauchy–Schwarz on a circle.** -/
theorem ell_sq_le {g : ℂ → ℝ≥0∞} (hg : Measurable g) (ζ : ℂ) (r : ℝ) :
    ell g ζ r ^ 2 ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal r ^ 2 *
      ∫⁻ θ in Ioo (-π) π, g (pz ζ r θ) ^ 2 := by
  set h : ℝ → ℝ≥0∞ := fun θ => g (pz ζ r θ) with hh
  have hhm : Measurable h := hg.comp (continuous_pz' ζ r).measurable
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (-π) π))
    Real.HolderConjugate.two_two hhm.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioo, one_mul] at hcs
  have e2 : π - -π = 2 * π := by ring
  rw [e2] at hcs
  have hell : ell g ζ r = (∫⁻ θ in Ioo (-π) π, h θ) * ENNReal.ofReal r := by
    rw [ell, lintegral_mul_const _ hhm]
  rw [hell, mul_pow]
  have hsq : (∫⁻ θ in Ioo (-π) π, h θ) ^ 2 ≤
      (∫⁻ θ in Ioo (-π) π, h θ ^ 2) * ENNReal.ofReal (2 * π) := by
    calc (∫⁻ θ in Ioo (-π) π, h θ) ^ 2
        ≤ ((∫⁻ θ in Ioo (-π) π, h θ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            ENNReal.ofReal (2 * π) ^ (1 / (2 : ℝ))) ^ 2 := pow_le_pow_left₀ (zero_le) hcs 2
      _ = (∫⁻ θ in Ioo (-π) π, h θ ^ 2) * ENNReal.ofReal (2 * π) := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast
          (ENNReal.ofReal _ ^ _), ← ENNReal.rpow_mul]
        norm_num
  calc (∫⁻ θ in Ioo (-π) π, h θ) ^ 2 * ENNReal.ofReal r ^ 2
      ≤ (∫⁻ θ in Ioo (-π) π, h θ ^ 2) * ENNReal.ofReal (2 * π) * ENNReal.ofReal r ^ 2 :=
        mul_le_mul_left hsq _
    _ = _ := by ring

theorem lintegral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (Real.log (b / a)) := by
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo a b) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun r hr => ne_of_gt (lt_of_lt_of_le ha hr.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => (inv_pos.2 (ha.trans hr.1)).le),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    integral_inv_of_pos ha (ha.trans hab)]

/-- **Length–area.** Some radius `r ∈ (a, b)` has
`ell g ζ r ^ 2 * log (b / a) ≤ 2π ∫ g²`. -/
theorem exists_good_radius {g : ℂ → ℝ≥0∞} (hg : Measurable g) (ζ : ℂ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ r ∈ Ioo a b, ell g ζ r ^ 2 * ENNReal.ofReal (Real.log (b / a)) ≤
      ENNReal.ofReal (2 * π) * ∫⁻ z, g z ^ 2 := by
  set dens : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r⁻¹ with hdens
  have hdm : Measurable dens := ENNReal.measurable_ofReal.comp measurable_inv
  set ν := (volume.restrict (Ioo a b)).withDensity dens with hν
  set F : ℝ → ℝ≥0∞ := fun r => ell g ζ r ^ 2 with hFdef
  have hF : Measurable F := (measurable_ell hg ζ).pow_const 2
  have hνs : ν (Ioo a b) = ENNReal.ofReal (Real.log (b / a)) := by
    rw [hν, withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_self]
    exact lintegral_inv_Ioo ha hab
  have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).2 hab)
  have hν0 : ν (Ioo a b) ≠ 0 := by rw [hνs]; exact (ENNReal.ofReal_pos.2 hlog).ne'
  have hνt : ν (Ioo a b) ≠ ⊤ := by rw [hνs]; exact ENNReal.ofReal_ne_top
  have hbound : ∫⁻ r in Ioo a b, F r ∂ν ≤ ENNReal.ofReal (2 * π) * ∫⁻ z, g z ^ 2 := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hdm hF]
    have hG : Measurable fun z => g z ^ 2 := hg.pow_const 2
    calc ∫⁻ r in Ioo a b, (dens * F) r
        ≤ ∫⁻ r in Ioo a b, ENNReal.ofReal (2 * π) *
            (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, g (pz ζ r θ) ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
          have hr0 : 0 < r := ha.trans hr.1
          have h1 := ell_sq_le hg ζ r
          have e : dens r * ENNReal.ofReal r ^ 2 = ENNReal.ofReal r := by
            rw [hdens, ← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (inv_pos.2 hr0).le]
            congr 1
            field_simp
          calc (dens * F) r = dens r * ell g ζ r ^ 2 := rfl
            _ ≤ dens r * (ENNReal.ofReal (2 * π) * ENNReal.ofReal r ^ 2 *
                  ∫⁻ θ in Ioo (-π) π, g (pz ζ r θ) ^ 2) := mul_le_mul_right h1 _
            _ = ENNReal.ofReal (2 * π) * ((dens r * ENNReal.ofReal r ^ 2) *
                  ∫⁻ θ in Ioo (-π) π, g (pz ζ r θ) ^ 2) := by ring
            _ = _ := by rw [e]
      _ = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioo a b, ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-π) π, g (pz ζ r θ) ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * π) * ∫⁻ z, g z ^ 2 :=
          mul_le_mul_right (polar_le (fun z => g z ^ 2) hG ζ ha.le) _
  obtain ⟨r, hr, hFr⟩ := exists_le_setLAverage hν0 hνt hF.aemeasurable
  refine ⟨r, hr, ?_⟩
  rw [setLAverage_eq] at hFr
  rw [← hνs]
  calc F r * ν (Ioo a b) ≤ (∫⁻ x in Ioo a b, F x ∂ν) / ν (Ioo a b) * ν (Ioo a b) :=
        mul_le_mul_left hFr _
    _ = ∫⁻ x in Ioo a b, F x ∂ν := ENNReal.div_mul_cancel hν0 hνt
    _ ≤ _ := hbound

/-! ### Image of an arc of a circle -/

theorem hasDerivAt_pz (ζ : ℂ) (r θ : ℝ) :
    HasDerivAt (pz ζ r) ((r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have h3 := ((h1.add (h2.mul_const Complex.I)).const_mul (r : ℂ)).const_add ζ
  show HasDerivAt (fun t : ℝ => ζ + (r : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I))
    _ θ
  rw [Complex.ofReal_neg] at h3
  exact h3

theorem norm_deriv_pz (r θ : ℝ) :
    ‖(r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I)‖ = |r| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : ‖(-Real.sin θ + Real.cos θ * Complex.I : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_add_mul_I, neg_sq, Real.sin_sq_add_cos_sq,
      Real.sqrt_one]
  rw [this, mul_one]

theorem contDiff_pz (ζ : ℂ) (r : ℝ) : ContDiff ℝ 1 (pz ζ r) := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hs : ContDiff ℝ 1 (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  exact contDiff_const.add (contDiff_const.mul (hc.add (hs.mul contDiff_const)))

/-- **The image of an arc of a circle is short when `ell` is small.** -/
theorem enorm_sub_le_ell {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (ζ : ℂ) {r θ₁ θ₂ : ℝ} (hr : 0 ≤ r) (h12 : θ₁ ≤ θ₂) (hθ : Icc θ₁ θ₂ ⊆ Icc (-π) π)
    (hin : ∀ θ ∈ Icc θ₁ θ₂, pz ζ r θ ∈ U) :
    ‖f (pz ζ r θ₂) - f (pz ζ r θ₁)‖ₑ ≤ ell (U.indicator fun z => ‖deriv f z‖ₑ) ζ r := by
  set h : ℝ → ℂ := fun θ => f (pz ζ r θ) with hh
  have hfc : ContDiffOn ℂ 1 f U := hf.contDiffOn hU
  have hcd : ContDiffOn ℝ 1 h (Icc θ₁ θ₂) :=
    (hfc.restrict_scalars ℝ).comp (contDiff_pz ζ r).contDiffOn hin
  have hderiv : ∀ θ ∈ Icc θ₁ θ₂, ‖deriv h θ‖ₑ ≤
      (U.indicator fun z => ‖deriv f z‖ₑ) (pz ζ r θ) * ENNReal.ofReal r := by
    intro θ hθ'
    have hfz : HasDerivAt f (deriv f (pz ζ r θ)) (pz ζ r θ) :=
      (hf.differentiableAt (hU.mem_nhds (hin θ hθ'))).hasDerivAt
    have hc := hfz.comp θ (hasDerivAt_pz ζ r θ)
    rw [show h = f ∘ pz ζ r from rfl, hc.deriv, indicator_of_mem (hin θ hθ')]
    rw [enorm_mul, show ‖(r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I)‖ₑ = ENNReal.ofReal r by
      rw [← ofReal_norm, norm_deriv_pz, abs_of_nonneg hr]]
  calc ‖h θ₂ - h θ₁‖ₑ ≤ ∫⁻ θ in Icc θ₁ θ₂, ‖deriv h θ‖ₑ :=
        enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd h12
    _ ≤ ∫⁻ θ in Icc θ₁ θ₂, (U.indicator fun z => ‖deriv f z‖ₑ) (pz ζ r θ) * ENNReal.ofReal r :=
        setLIntegral_mono' measurableSet_Icc hderiv
    _ ≤ ∫⁻ θ in Icc (-π) π, (U.indicator fun z => ‖deriv f z‖ₑ) (pz ζ r θ) * ENNReal.ofReal r :=
        lintegral_mono_set hθ
    _ = ell (U.indicator fun z => ‖deriv f z‖ₑ) ζ r := by
        rw [ell, setLIntegral_congr Ioo_ae_eq_Icc.symm]

end IGBlueprint.Lib.N74_1Area
