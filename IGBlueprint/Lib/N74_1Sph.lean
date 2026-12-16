import IGBlueprint.Lib.N74_1Mod

/-!
# Node 74.1: spherical length–area

The spherical form of the length–area estimate (IG.tex, proof of the derivative at the seed:
"a concentric crosscut of radius between `ε` and `√ε` has image length `O(1/√|log ε|)` by
Cauchy–Schwarz and the spherical area bound").

* `chord_le_ell`: the chordal distance `2 sarg` between the images of two points of an arc of a
  circle is at most `8 ell g`, for the spherical weight `g = ‖h'‖ / (1 + ‖h‖²)`.
* `lintegral_sq_le`: for `h` univalent on an open set, `∫ g² ≤ Msph`, a finite constant.
* `exists_good_radius'`: a radius in `(ρ², ρ)` with `ell g ≤ ε`, for `ρ` small in terms of `ε`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace IGBlueprint.Lib.N74_1Sph

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Area

/-- The spherical weight of `h` at `z`. -/
def sw (h : ℂ → ℂ) (z : ℂ) : ℝ := ‖deriv h z‖ / (1 + ‖h z‖ ^ 2)

/-- The weight as an extended function on `U`. -/
def wt (h : ℂ → ℂ) (U : Set ℂ) : ℂ → ℝ≥0∞ := U.indicator fun z => ENNReal.ofReal (sw h z)

/-! ### The chordal distance through the two coordinates of `vec` -/

theorem chord_le (a b : ℂ) :
    2 * sarg (pt a) (pt b) ≤ ‖cf a • a - cf b • b‖ + ‖cf a - cf b‖ := by
  rw [← norm_vec_sub]
  have e : vec (pt a) - vec (pt b) = WithLp.toLp 2 (cf a • a - cf b • b, (1 - cf a) - (1 - cf b)) :=
    rfl
  rw [e, WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  have h2 : ‖(1 - cf a) - (1 - cf b)‖ = ‖cf a - cf b‖ := by
    rw [show (1 - cf a) - (1 - cf b) = -(cf a - cf b) by ring, norm_neg]
  rw [h2, Real.sqrt_le_left]
  · nlinarith [norm_nonneg (cf a • a - cf b • b), norm_nonneg (cf a - cf b)]
  · positivity

/-! ### Derivatives along a curve -/

theorem contDiff_cf : ContDiff ℝ 1 cf :=
  contDiff_const.div ((contDiff_norm_sq ℝ).add contDiff_const) fun z => by positivity

theorem two_norm_le (z : ℂ) : 2 * ‖z‖ ≤ ‖z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖z‖ - 1)]

theorem hasDerivAt_cf {H : ℝ → ℂ} {H' : ℂ} {θ : ℝ} (hH : HasDerivAt H H' θ) :
    ∃ c', HasDerivAt (fun t => cf (H t)) c' θ ∧
      ‖c'‖ * (‖H θ‖ ^ 2 + 1) ^ 2 ≤ 4 * (‖H θ‖ * ‖H'‖) := by
  have hd : HasDerivAt (fun t => ‖H t‖ ^ 2 + 1) (2 * inner ℝ (H θ) H') θ :=
    hH.norm_sq.add_const 1
  have hne : ‖H θ‖ ^ 2 + 1 ≠ 0 := by positivity
  have hc := (hasDerivAt_const θ (2 : ℝ)).div hd hne
  refine ⟨_, hc, ?_⟩
  have hi : |inner ℝ (H θ) H'| ≤ ‖H θ‖ * ‖H'‖ := abs_real_inner_le_norm _ _
  have hpos : 0 < ‖H θ‖ ^ 2 + 1 := by positivity
  rw [Real.norm_eq_abs, zero_mul, zero_sub, abs_div, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hpos 2),
    div_mul_cancel₀ _ (pow_pos hpos 2).ne']
  linarith

theorem cf_deriv_le {H : ℝ → ℂ} {H' : ℂ} {θ : ℝ} {c' : ℝ}
    (hc : ‖c'‖ * (‖H θ‖ ^ 2 + 1) ^ 2 ≤ 4 * (‖H θ‖ * ‖H'‖)) :
    ‖c'‖ ≤ 2 * ‖H'‖ / (‖H θ‖ ^ 2 + 1) ∧ ‖c'‖ * ‖H θ‖ ≤ 4 * ‖H'‖ / (‖H θ‖ ^ 2 + 1) := by
  have hpos : 0 < ‖H θ‖ ^ 2 + 1 := by positivity
  have h2 := two_norm_le (H θ)
  have hH0 := norm_nonneg H'
  have hn := norm_nonneg (H θ)
  have hc0 := norm_nonneg c'
  rw [le_div_iff₀ hpos, le_div_iff₀ hpos]
  constructor
  · by_contra hlt
    push Not at hlt
    have : 2 * ‖H'‖ * (‖H θ‖ ^ 2 + 1) < ‖c'‖ * (‖H θ‖ ^ 2 + 1) * (‖H θ‖ ^ 2 + 1) :=
      mul_lt_mul_of_pos_right hlt hpos
    nlinarith [mul_le_mul_of_nonneg_left h2 hH0]
  · by_contra hlt
    push Not at hlt
    have : 4 * ‖H'‖ * (‖H θ‖ ^ 2 + 1) < ‖c'‖ * ‖H θ‖ * (‖H θ‖ ^ 2 + 1) * (‖H θ‖ ^ 2 + 1) :=
      mul_lt_mul_of_pos_right hlt hpos
    have h3 : ‖c'‖ * ‖H θ‖ * (‖H θ‖ ^ 2 + 1) * (‖H θ‖ ^ 2 + 1) ≤ 4 * (‖H θ‖ * ‖H'‖) * ‖H θ‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hc hn]
    nlinarith [mul_nonneg hH0 hn, sq_nonneg ‖H θ‖]

theorem cf_le (z : ℂ) : cf z ≤ 2 / (‖z‖ ^ 2 + 1) := le_rfl

theorem hasDerivAt_P {H : ℝ → ℂ} {H' : ℂ} {θ : ℝ} (hH : HasDerivAt H H' θ) :
    ∃ p', HasDerivAt (fun t => cf (H t) • H t) p' θ ∧ ‖p'‖ ≤ 6 * ‖H'‖ / (‖H θ‖ ^ 2 + 1) := by
  obtain ⟨c', hc, hc'⟩ := hasDerivAt_cf hH
  obtain ⟨-, hc2⟩ := cf_deriv_le hc'
  refine ⟨_, hc.smul hH, ?_⟩
  have hpos : 0 < ‖H θ‖ ^ 2 + 1 := by positivity
  have hcf : 0 ≤ cf (H θ) := by unfold cf; positivity
  calc ‖cf (H θ) • H' + c' • H θ‖ ≤ ‖cf (H θ) • H'‖ + ‖c' • H θ‖ := norm_add_le _ _
    _ = 2 / (‖H θ‖ ^ 2 + 1) * ‖H'‖ + ‖c'‖ * ‖H θ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hcf]; rfl
    _ ≤ 2 / (‖H θ‖ ^ 2 + 1) * ‖H'‖ + 4 * ‖H'‖ / (‖H θ‖ ^ 2 + 1) := by gcongr
    _ = 6 * ‖H'‖ / (‖H θ‖ ^ 2 + 1) := by ring

/-- `‖f b - f a‖ₑ ≤ ∫ ‖f'‖ₑ` from pointwise derivatives. -/
theorem enorm_sub_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hcd : ContDiffOn ℝ 1 f (Icc a b))
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) :
    ‖f b - f a‖ₑ ≤ ∫⁻ x in Icc a b, ‖f' x‖ₑ := by
  refine (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd hab).trans
    (setLIntegral_mono' measurableSet_Icc fun x hx => ?_)
  rw [(hd x hx).deriv]

/-- **Chordal length of the image of an arc of a circle.** -/
theorem chord_le_ell {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U)
    (ζ : ℂ) {r θ₁ θ₂ : ℝ} (hr : 0 ≤ r) (h12 : θ₁ ≤ θ₂) (hθ : Icc θ₁ θ₂ ⊆ Icc (-π) π)
    (hin : ∀ θ ∈ Icc θ₁ θ₂, pz ζ r θ ∈ U) :
    ENNReal.ofReal (2 * sarg (pt (h (pz ζ r θ₂))) (pt (h (pz ζ r θ₁)))) ≤
      8 * ell (wt h U) ζ r := by
  set H : ℝ → ℂ := fun θ => h (pz ζ r θ) with hHdef
  have hfc : ContDiffOn ℂ 1 h U := hh.contDiffOn hU
  have hcd : ContDiffOn ℝ 1 H (Icc θ₁ θ₂) :=
    (hfc.restrict_scalars ℝ).comp (contDiff_pz ζ r).contDiffOn hin
  set H' : ℝ → ℂ := fun θ => deriv h (pz ζ r θ) * ((r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I))
  have hHd : ∀ θ ∈ Icc θ₁ θ₂, HasDerivAt H (H' θ) θ := fun θ hθ' =>
    ((hh.differentiableAt (hU.mem_nhds (hin θ hθ'))).hasDerivAt).comp θ (hasDerivAt_pz ζ r θ)
  have hnH' : ∀ θ, ‖H' θ‖ = ‖deriv h (pz ζ r θ)‖ * r := fun θ => by
    simp only [H', norm_mul]
    rw [← norm_mul, norm_deriv_pz, abs_of_nonneg hr]
  set J : ℝ → ℝ≥0∞ := fun θ => wt h U (pz ζ r θ) * ENNReal.ofReal r with hJ
  have hJθ : ∀ θ ∈ Icc θ₁ θ₂, ∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal (c * ‖H' θ‖ / (‖H θ‖ ^ 2 + 1)) = ENNReal.ofReal c * J θ := by
    intro θ hθ' c hc
    simp only [J, wt, indicator_of_mem (hin θ hθ'), sw]
    rw [← ENNReal.ofReal_mul (show 0 ≤ ‖deriv h (pz ζ r θ)‖ / (1 + ‖h (pz ζ r θ)‖ ^ 2) by
      positivity), ← ENNReal.ofReal_mul hc, hnH']
    congr 1
    simp only [H]
    rw [add_comm (‖h (pz ζ r θ)‖ ^ 2) 1]
    ring
  choose p' hp' hp'b using fun θ (hθ' : θ ∈ Icc θ₁ θ₂) => hasDerivAt_P (hHd θ hθ')
  choose c' hc' hc'b using fun θ (hθ' : θ ∈ Icc θ₁ θ₂) => hasDerivAt_cf (hHd θ hθ')
  have hc'b' : ∀ θ (hθ' : θ ∈ Icc θ₁ θ₂), ‖c' θ hθ'‖ ≤ 2 * ‖H' θ‖ / (‖H θ‖ ^ 2 + 1) :=
    fun θ hθ' => (cf_deriv_le (hc'b θ hθ')).1
  classical
  let P' : ℝ → ℂ := fun θ => if hθ' : θ ∈ Icc θ₁ θ₂ then p' θ hθ' else 0
  let C' : ℝ → ℝ := fun θ => if hθ' : θ ∈ Icc θ₁ θ₂ then c' θ hθ' else 0
  have hP := enorm_sub_le_of_hasDerivAt (f := fun t => cf (H t) • H t) (f' := P') h12
    ((contDiff_cf.comp_contDiffOn hcd).smul hcd)
    (fun θ hθ' => by rw [show P' θ = p' θ hθ' from dif_pos hθ']; exact hp' θ hθ')
  have hC := enorm_sub_le_of_hasDerivAt (f := fun t => cf (H t)) (f' := C') h12
    (contDiff_cf.comp_contDiffOn hcd)
    (fun θ hθ' => by rw [show C' θ = c' θ hθ' from dif_pos hθ']; exact hc' θ hθ')
  have hPb : ∫⁻ x in Icc θ₁ θ₂, ‖P' x‖ₑ ≤ ∫⁻ x in Icc θ₁ θ₂, 6 * J x := by
    refine setLIntegral_mono' measurableSet_Icc fun θ hθ' => ?_
    rw [show P' θ = p' θ hθ' from dif_pos hθ']
    rw [← ofReal_norm, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← hJθ θ hθ' 6 (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (hp'b θ hθ')
  have hCb : ∫⁻ x in Icc θ₁ θ₂, ‖C' x‖ₑ ≤ ∫⁻ x in Icc θ₁ θ₂, 2 * J x := by
    refine setLIntegral_mono' measurableSet_Icc fun θ hθ' => ?_
    rw [show C' θ = c' θ hθ' from dif_pos hθ']
    rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← hJθ θ hθ' 2 (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (hc'b' θ hθ')
  have hJell : ∫⁻ x in Icc θ₁ θ₂, J x ≤ ell (wt h U) ζ r := by
    calc ∫⁻ x in Icc θ₁ θ₂, J x ≤ ∫⁻ x in Icc (-π) π, J x := lintegral_mono_set hθ
      _ = ell (wt h U) ζ r := by rw [ell, setLIntegral_congr Ioo_ae_eq_Icc.symm]
  calc ENNReal.ofReal (2 * sarg (pt (H θ₂)) (pt (H θ₁)))
      ≤ ENNReal.ofReal (‖cf (H θ₂) • H θ₂ - cf (H θ₁) • H θ₁‖ + ‖cf (H θ₂) - cf (H θ₁)‖) :=
        ENNReal.ofReal_le_ofReal (chord_le _ _)
    _ = ‖cf (H θ₂) • H θ₂ - cf (H θ₁) • H θ₁‖ₑ + ‖cf (H θ₂) - cf (H θ₁)‖ₑ := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    _ ≤ (∫⁻ x in Icc θ₁ θ₂, 6 * J x) + ∫⁻ x in Icc θ₁ θ₂, 2 * J x :=
        add_le_add (hP.trans hPb) (hC.trans hCb)
    _ = 8 * ∫⁻ x in Icc θ₁ θ₂, J x := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num),
          ← add_mul]
        norm_num
    _ ≤ 8 * ell (wt h U) ζ r := mul_le_mul_right hJell 8

/-! ### The spherical area bound -/

/-- The spherical area of the plane, as a lower integral. -/
def Msph : ℝ≥0∞ := ∫⁻ w : ℂ, ENNReal.ofReal (1 / (1 + ‖w‖ ^ 2) ^ 2)

theorem Msph_lt_top : Msph < ⊤ := by
  have hint : Integrable (fun w : ℂ => 4 * (1 + ‖w‖) ^ (-(4 : ℝ))) volume := by
    refine (integrable_one_add_norm ?_).const_mul 4
    rw [Complex.finrank_real_complex]
    norm_num
  refine lt_of_le_of_lt (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
  have h1 : 0 < 1 + ‖w‖ := by positivity
  have e : (1 + ‖w‖) ^ (4 : ℝ) = (1 + ‖w‖) ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (1 + ‖w‖) 4
  rw [Real.rpow_neg h1.le, e, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖w‖ - 1)]
  have h4 : ((1 + ‖w‖) ^ 2) ^ 2 ≤ (2 * (1 + ‖w‖ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  nlinarith [h4]

theorem measurable_wt {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) :
    Measurable (wt h U) := by
  classical
  have hc : ContinuousOn (fun z => ENNReal.ofReal (sw h z)) U := by
    have hd : ContinuousOn (deriv h) U :=
      ((hh.contDiffOn hU : ContDiffOn ℂ 1 h U)).continuousOn_deriv_of_isOpen hU le_rfl
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    exact (continuous_norm.comp_continuousOn hd).div
      (continuousOn_const.add ((continuous_norm.comp_continuousOn hh.continuousOn).pow 2))
      fun z _ => by positivity
  have := hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0∞))) hU.measurableSet
  convert this using 1
  funext z
  by_cases hz : z ∈ U <;> simp [wt, hz]

/-- **Spherical area bound.** -/
theorem lintegral_sq_le {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hh : DifferentiableOn ℂ h U)
    (hi : InjOn h U) : ∫⁻ z, wt h U z ^ 2 ≤ Msph := by
  have hd : ∀ z ∈ U, HasFDerivWithinAt h
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv h z)).restrictScalars ℝ) U z :=
    fun z hz => ((hh.differentiableAt (hU.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU.measurableSet hd hi
    (fun w => ENNReal.ofReal (1 / (1 + ‖w‖ ^ 2) ^ 2))
  have e1 : (fun z => wt h U z ^ 2) =
      U.indicator fun z => ENNReal.ofReal (sw h z) ^ 2 := by
    funext z
    by_cases hz : z ∈ U
    · simp [wt, indicator_of_mem hz]
    · simp [wt, indicator_of_notMem hz]
  rw [e1, lintegral_indicator hU.measurableSet]
  calc ∫⁻ z in U, ENNReal.ofReal (sw h z) ^ 2
      = ∫⁻ z in U, ENNReal.ofReal |((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (deriv h z)).restrictScalars ℝ).det| *
          ENNReal.ofReal (1 / (1 + ‖h z‖ ^ 2) ^ 2) := by
        refine setLIntegral_congr_fun hU.measurableSet fun z _ => ?_
        rw [det_smulRight, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_pow (by unfold sw; positivity), sw]
        congr 1
        field_simp
    _ = ∫⁻ w in h '' U, ENNReal.ofReal (1 / (1 + ‖w‖ ^ 2) ^ 2) := hcv.symm
    _ ≤ Msph := setLIntegral_le_lintegral _ _

/-! ### A good radius -/

/-- **A short crosscut.** For `ρ` small in terms of `ε`, any measurable weight of square integral
at most `Msph` has `ell g ζ r ≤ ε` for some `r ∈ (ρ², ρ)`. -/
theorem exists_good_radius' {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ρ₀ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ → ∀ g : ℂ → ℝ≥0∞, Measurable g →
      ∫⁻ z, g z ^ 2 ≤ Msph → ∀ ζ : ℂ, ∃ r ∈ Ioo (ρ ^ 2) ρ, ell g ζ r ≤ ENNReal.ofReal ε := by
  set M := Msph.toReal with hM
  have hMt : Msph = ENNReal.ofReal M := (ENNReal.ofReal_toReal Msph_lt_top.ne).symm
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set L₀ := 2 * π * M / ε ^ 2 + 1 with hL₀
  refine ⟨Real.exp (-L₀), Real.exp_pos _, Real.exp_lt_one_iff.2 (by
    have : 0 ≤ 2 * π * M / ε ^ 2 := by positivity
    linarith), fun ρ hρ hρ₀ g hg hgM ζ => ?_⟩
  have hρ1 : ρ < 1 := hρ₀.trans (Real.exp_lt_one_iff.2 (by
    have : 0 ≤ 2 * π * M / ε ^ 2 := by positivity
    linarith))
  have hab : ρ ^ 2 < ρ := by nlinarith
  obtain ⟨r, hr, hrb⟩ := exists_good_radius hg ζ (pow_pos hρ 2) hab
  refine ⟨r, hr, ?_⟩
  have hL : Real.log (ρ / ρ ^ 2) = -Real.log ρ := by
    rw [pow_two, div_mul_cancel_left₀ hρ.ne', Real.log_inv]
  have hLb : L₀ < -Real.log ρ := by
    have := Real.log_lt_log hρ hρ₀
    rw [Real.log_exp] at this
    linarith
  have hLpos : 0 < -Real.log ρ := by
    have : 0 < L₀ := by positivity
    linarith
  rw [hL] at hrb
  have h3 : ENNReal.ofReal (2 * π) * Msph ≤ ENNReal.ofReal ε ^ 2 * ENNReal.ofReal (-Real.log ρ) := by
    rw [hMt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hε.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 2 * π * M ≤ ε ^ 2 * L₀ := by
      rw [hL₀, mul_add, mul_div_cancel₀ _ (by positivity)]
      nlinarith
    nlinarith
  have h6 := (hrb.trans (mul_le_mul_right hgM _)).trans h3
  rw [mul_comm _ (ENNReal.ofReal (-Real.log ρ)), mul_comm _ (ENNReal.ofReal (-Real.log ρ)),
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hLpos).ne' ENNReal.ofReal_ne_top,
    ENNReal.pow_le_pow_left_iff two_ne_zero] at h6
  exact h6

end IGBlueprint.Lib.N74_1Sph
