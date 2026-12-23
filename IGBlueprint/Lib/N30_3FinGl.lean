import IGBlueprint.Lib.N30_3FinSplit
import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N26_1FinTiltB

/-!
# Node 30.3: the Laplace transform of a field with Green conditional law

`gauss_law`: a variable whose conditional characters given `G` are Gaussian has, on every event of `G`, the
law of `m + √s N` with an independent normal variable `N`. `gauss_lap`: hence its Laplace transform.
`green_lap` proves `N30_3Fin.GreenLap`; the covariance of a window is a quadratic form on all tests
(`cov_smul`, `cov_nonneg`), also on tests of a window which is not admissible, such as the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_3FinGl

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  LQGMetric.MarkovExt LQGMetric.MarkovGerm

/-! ### The covariance on all tests -/

section Cov

variable {U A : Window}

theorem cov_eq (hA : ZBAdmissible A) (θ : Test U) (t : ℝ) :
    greenCov (points A) (t • θ : Test U) (t • θ : Test U) = ‖rv A (t • extC U θ)‖ ^ 2 := by
  have e : ((t • θ : Test U) : ℂ → ℝ) = ((t • extC U θ : TestC) : ℂ → ℝ) := by
    funext z
    show t * θ z = t * extC U θ z
    rw [coe_extC]
  rw [e]
  exact (norm_rv_sq hA _).symm

theorem cov_smul (hA : ZBAdmissible A) (θ : Test U) (t : ℝ) :
    greenCov (points A) (t • θ : Test U) (t • θ : Test U) = t ^ 2 * greenCov (points A) θ θ := by
  have h1 := cov_eq hA θ 1
  rw [one_smul, one_smul] at h1
  rw [cov_eq hA, h1, rv_smul hA, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem cov_nonneg (hA : ZBAdmissible A) (θ : Test U) : 0 ≤ greenCov (points A) θ θ := by
  have h1 := cov_eq hA θ 1
  rw [one_smul] at h1
  rw [h1]; positivity

end Cov

/-! ### Gaussian conditional laws -/

section Gauss

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X m s : Ω → ℝ} {B : Set Ω}

theorem char_inner (a b t : ℝ) (hb : 0 ≤ b) :
    ∫ y, Complex.exp (t * ((a + √b * y : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      charGaussian (t * a) (t ^ 2 * b) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) (t * √b)
  rw [charFun_apply_real] at h
  have e : ∀ y : ℝ, Complex.exp (t * ((a + √b * y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * a * Complex.I) * Complex.exp (((t * √b : ℝ) : ℂ) * y * Complex.I) := fun y => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_const_mul, h, ← Complex.exp_add]
  unfold charGaussian
  congr 1
  have h2 : ((√b : ℝ) : ℂ) ^ 2 = b := by rw [← Complex.ofReal_pow, Real.sq_sqrt hb]
  push_cast
  rw [mul_pow, h2]
  ring

theorem lap_inner (a b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (a + √b * y)) ∂gaussianReal 0 1 = ENNReal.ofReal (Real.exp (a + b / 2)) := by
  have hi : Integrable (fun y : ℝ => Real.exp (a + √b * y)) (gaussianReal 0 1) := by
    simp only [Real.exp_add]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simp only [Real.exp_add]
  rw [integral_const_mul]
  congr 1
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) √b
  rw [show ∫ y, Real.exp (√b * y) ∂gaussianReal 0 1 = mgf id (gaussianReal 0 1) √b from rfl, h,
    Real.sq_sqrt hb]
  congr 1; push_cast; ring

/-- **The law on an event of `G`.** -/
theorem gauss_law (hG : G ≤ mΩ) (hX : Measurable X) (hm : Measurable[G] m) (hs : Measurable[G] s)
    (hs0 : ∀ x, 0 ≤ s x)
    (hc : ∀ t : ℝ, P[fun x => cis (t * X x) | G] =ᵐ[P] fun x => charGaussian (t * m x) (t ^ 2 * s x))
    (hB : MeasurableSet[G] B) :
    (P.restrict B).map X =
      ((P.restrict B).prod (gaussianReal 0 1)).map fun y : Ω × ℝ => m y.1 + √(s y.1) * y.2 := by
  have hm' : Measurable m := hm.mono hG le_rfl
  have hs' : Measurable s := hs.mono hG le_rfl
  have hY : Measurable fun y : Ω × ℝ => m y.1 + √(s y.1) * y.2 :=
    (hm'.comp measurable_fst).add ((hs'.comp measurable_fst).sqrt.mul measurable_snd)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hexp : Continuous fun u : ℝ => Complex.exp (t * (u : ℂ) * Complex.I) := by fun_prop
  have hn : ∀ u : ℝ, ‖Complex.exp (t * (u : ℂ) * Complex.I)‖ = 1 := fun u => by
    rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  rw [charFun_apply_real, charFun_apply_real, integral_map hX.aemeasurable hexp.aestronglyMeasurable,
    integral_map hY.aemeasurable hexp.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_prod (μ := P.restrict B) (ν := gaussianReal 0 1)
    (fun y : Ω × ℝ => Complex.exp (t * ((m y.1 + √(s y.1) * y.2 : ℝ) : ℂ) * Complex.I))
    (Integrable.of_bound (hexp.measurable.comp hY).aestronglyMeasurable 1 (ae_of_all _ fun y => (hn _).le))).symm
  have e1 : (fun x => Complex.exp (t * (X x : ℂ) * Complex.I)) = fun x => cis (t * X x) := by
    funext x; unfold cis; push_cast; rfl
  have hi : Integrable (fun x => cis (t * X x)) P := by
    rw [← e1]
    exact Integrable.of_bound (hexp.measurable.comp hX).aestronglyMeasurable 1 (ae_of_all _ fun x => (hn _).le)
  rw [e1, ← setIntegral_condExp hG hi hB]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hc t)] with x hx
  rw [hx]
  exact (char_inner (m x) (s x) t (hs0 x)).symm

/-- **The Laplace transform on an event of `G`.** -/
theorem gauss_lap (hG : G ≤ mΩ) (hX : Measurable X) (hm : Measurable[G] m) (hs : Measurable[G] s)
    (hs0 : ∀ x, 0 ≤ s x)
    (hc : ∀ t : ℝ, P[fun x => cis (t * X x) | G] =ᵐ[P] fun x => charGaussian (t * m x) (t ^ 2 * s x))
    (hB : MeasurableSet[G] B) :
    ∫⁻ x in B, ENNReal.ofReal (Real.exp (X x)) ∂P = ∫⁻ x in B, ENNReal.ofReal (Real.exp (m x + s x / 2)) ∂P := by
  have hm' : Measurable m := hm.mono hG le_rfl
  have hs' : Measurable s := hs.mono hG le_rfl
  have hY : Measurable fun y : Ω × ℝ => m y.1 + √(s y.1) * y.2 :=
    (hm'.comp measurable_fst).add ((hs'.comp measurable_fst).sqrt.mul measurable_snd)
  have hE : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp u) := Real.measurable_exp.ennreal_ofReal
  have h1 : ∫⁻ x in B, ENNReal.ofReal (Real.exp (X x)) ∂P =
      ∫⁻ u, ENNReal.ofReal (Real.exp u) ∂(P.restrict B).map X := (lintegral_map hE hX).symm
  rw [h1, gauss_law hG hX hm hs hs0 hc hB, lintegral_map hE hY]
  refine (lintegral_prod (fun y : Ω × ℝ => ENNReal.ofReal (Real.exp (m y.1 + √(s y.1) * y.2)))
    (hE.comp hY).aemeasurable).trans ?_
  exact lintegral_congr fun x => lap_inner (m x) (s x) (hs0 x)

/-- **The Laplace transform with a weight of `G`.** -/
theorem gauss_weight (hG : G ≤ mΩ) (hX : Measurable X) (hm : Measurable[G] m) (hs : Measurable[G] s)
    (hs0 : ∀ x, 0 ≤ s x)
    (hc : ∀ t : ℝ, P[fun x => cis (t * X x) | G] =ᵐ[P] fun x => charGaussian (t * m x) (t ^ 2 * s x))
    {w : Ω → ℝ≥0∞} (hw : Measurable[G] w) :
    ∫⁻ x, w x * ENNReal.ofReal (Real.exp (X x)) ∂P =
      ∫⁻ x, w x * ENNReal.ofReal (Real.exp (m x + s x / 2)) ∂P := by
  have hw' : Measurable w := hw.mono hG le_rfl
  have d1 : Measurable fun x => ENNReal.ofReal (Real.exp (X x)) := (Real.measurable_exp.comp hX).ennreal_ofReal
  have d2 : Measurable fun x => ENNReal.ofReal (Real.exp (m x + s x / 2)) :=
    (Real.measurable_exp.comp ((hm.mono hG le_rfl).add ((hs.mono hG le_rfl).div_const 2))).ennreal_ofReal
  have key : (P.withDensity fun x => ENNReal.ofReal (Real.exp (X x))).trim hG =
      (P.withDensity fun x => ENNReal.ofReal (Real.exp (m x + s x / 2))).trim hG := by
    refine @Measure.ext Ω G _ _ fun B hB => ?_
    rw [trim_measurableSet_eq hG hB, trim_measurableSet_eq hG hB, withDensity_apply _ (hG _ hB),
      withDensity_apply _ (hG _ hB)]
    exact gauss_lap hG hX hm hs hs0 hc hB
  have e : ∀ d : Ω → ℝ≥0∞, Measurable d → ∫⁻ x, w x * d x ∂P = ∫⁻ x, w x ∂(P.withDensity d).trim hG :=
    fun d hd => by
      rw [lintegral_trim hG hw]
      refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul P hd hw').symm
      exact lintegral_congr fun x => mul_comm _ _
  rw [e _ d1, e _ d2, key]

end Gauss

/-- **Laplace transform of a field with Green conditional law.** -/
theorem green_lap : N30_3Fin.GreenLap := by
  intro Ω G mΩ P _ U φ M A hG hφ hM hA θ w hw
  obtain ⟨M₀, hM₀, hMe⟩ := N26_1Fin.exists_mean_version hM
  obtain ⟨f, hf, hfe⟩ := N26_1Fin.exists_var_version hM θ
  have hev : ∀ θ : Test U, Measurable fun T : Fld U => T θ := fun θ => LQGMetric.measurable_distOn_apply θ
  have key := gauss_weight (P := P) (X := fun x => hφ.mk φ x θ) (m := fun x => M₀ x θ)
    (s := fun x => max (f x) 0) hG ((hev θ).comp hφ.measurable_mk) ((hev θ).comp hM₀) (hf.max measurable_const)
    (fun x => le_max_right _ _) (fun t => ?_) hw
  · refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
    · filter_upwards [hφ.ae_eq_mk] with x hx
      rw [hx]
    · filter_upwards [hMe, hfe, hA] with x h1 h2 h3
      show w x * ENNReal.ofReal (Real.exp (M₀ x θ + max (f x) 0 / 2)) = _
      rw [← h1, ← h2, max_eq_left (cov_nonneg h3.2 θ)]
  · have h1 : (fun x => cis (t * hφ.mk φ x θ)) =ᵐ[P] fun x => cis (φ x (t • θ : Test U)) := by
      filter_upwards [hφ.ae_eq_mk] with x hx
      rw [hx, map_smul, smul_eq_mul]
    refine (condExp_congr_ae h1).trans ((hM.2.2 (t • θ)).trans ?_)
    filter_upwards [hMe, hfe, hA] with x h1 h2 h3
    show charGaussian (M x (t • θ)) (greenCov (points (A x)) (t • θ : Test U) (t • θ : Test U)) = _
    rw [cov_smul h3.2, ← h2, max_eq_left (cov_nonneg h3.2 θ), ← h1, map_smul, smul_eq_mul]

end IGBlueprint.Lib.N30_3FinGl
