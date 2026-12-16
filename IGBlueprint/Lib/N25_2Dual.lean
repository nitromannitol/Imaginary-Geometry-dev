import IGBlueprint.Lib.N25_2Far

/-!
# Node 25.2, (R5): dual bounds for differences of translates

* `zeroGFFTestCov_le_of_dual`: if `|∫ f φ| ≤ E(f)/2 + D/2` for every `f ∈ C_c^∞(U)` (`E` the
  Dirichlet energy), then `Var⟨h̊^U, φ⟩ ≤ D` (the Riesz vector `v` of `φ` lies in the closure of
  the gradient features, so `‖v‖² ≤ ‖v‖²/2 + D/2`).
* `integral_sq_translate_le`: `∫ (f(u + a) − f(u + b))² du ≤ |a − b|² ∫ |∇f|²` for `f` smooth
  with compact support.
* `zeroGFFTestCov_translate_le`: for `φ = ψ(· − a) − ψ(· − b)`,
  `Var⟨h̊^U, φ⟩ ≤ 2π |a − b|² ∫ ψ²`, uniformly in the window `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3

/-- The gradient features of `C_c^∞(D)` form a subspace. -/
def featSub (D : Set ℂ) : Submodule ℝ (GradSpace D) where
  carrier := gradFeat D '' zeroSpace D
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (isDNSpace_zeroSpace D).add_mem f hf g hg,
      gradFeat_add (isDNSpace_zeroSpace D) hf hg⟩
  zero_mem' := ⟨0, (isDNSpace_zeroSpace D).zero_mem, gradFeat_zero (isDNSpace_zeroSpace D)⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, rfl⟩
    exact ⟨a • f, (isDNSpace_zeroSpace D).smul_mem a f hf,
      gradFeat_smul (isDNSpace_zeroSpace D) a hf⟩

/-- **Dual bound for the zero-boundary variance.** -/
theorem zeroGFFTestCov_le_of_dual {U : TopologicalSpace.Opens ℂ} (hadm : ZBAdmissible U)
    (φ : TestOn U) {D : ℝ}
    (h : ∀ f ∈ zeroSpace (U : Set ℂ),
      |∫ x, f x * φ x| ≤ dirichletEnergyOn U f / 2 + D / 2) :
    zeroGFFTestCov U φ φ ≤ D := by
  have hV := isDNSpace_zeroSpace (U : Set ℂ)
  rw [zeroGFFTestCov_eq_inner hadm, real_inner_self_eq_norm_sq]
  set v := zbRiesz U φ
  by_cases hpos : ∃ g ∈ zeroSpace (U : Set ℂ), 0 < dirichletEnergyOn U g
  swap
  · have hv : v = 0 := zbRiesz_eq_zero_of_nopos hpos φ
    have h0 := h 0 hV.zero_mem
    simp only [Pi.zero_apply, zero_mul, integral_zero, abs_zero] at h0
    have hE : dirichletEnergyOn (U : Set ℂ) 0 = 0 := by simp [dirichletEnergyOn]
    rw [hv, norm_zero]
    linarith
  have hset : ∀ w ∈ gradClosure (U : Set ℂ) (zeroSpace U), |⟪v, w⟫| ≤ ‖w‖ ^ 2 / 2 + D / 2 := by
    intro w hw
    have hclosed : IsClosed {w : GradSpace (U : Set ℂ) | |⟪v, w⟫| ≤ ‖w‖ ^ 2 / 2 + D / 2} :=
      isClosed_le (continuous_const.inner continuous_id).abs
        ((continuous_norm.pow 2).div_const 2 |>.add continuous_const)
    have hsub : (Submodule.span ℝ (gradFeat (U : Set ℂ) '' zeroSpace U) : Set _) ⊆
        {w | |⟪v, w⟫| ≤ ‖w‖ ^ 2 / 2 + D / 2} := by
      intro w hw
      have hspan : Submodule.span ℝ (gradFeat (U : Set ℂ) '' zeroSpace U) ≤ featSub U :=
        Submodule.span_le.2 fun w hw => hw
      obtain ⟨f, hf, rfl⟩ := hspan hw
      show |⟪v, gradFeat U f⟫| ≤ _
      rw [inner_zbRiesz_gradFeat hadm hpos φ hf,
        norm_gradFeat_sq (hV.smooth _ hf) (hV.energy _ hf)]
      exact h f hf
    exact closure_minimal hsub hclosed hw
  have := hset v (zbRiesz_mem φ)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at this
  linarith

/-- `(∫₀¹ G)² ≤ ∫₀¹ G²` for continuous `G`. -/
theorem sq_intervalIntegral_le {G : ℝ → ℝ} (hG : Continuous G) :
    (∫ t in (0 : ℝ)..1, G t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, G t ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hb : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ C :=
    (isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn)
  obtain ⟨C, hC⟩ := hb
  have hL : MemLp G 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine MemLp.of_bound hG.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  have h1 := integral_abs_le_sqrt hL
  have h2 : |∫ t in Ioc (0 : ℝ) 1, G t| ≤ ∫ t in Ioc (0 : ℝ) 1, |G t| :=
    abs_integral_le_integral_abs
  have h3 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, G t ^ 2 := integral_nonneg fun t => sq_nonneg _
  have h4 := Real.sq_sqrt h3
  calc (∫ t in Ioc (0 : ℝ) 1, G t) ^ 2 = |∫ t in Ioc (0 : ℝ) 1, G t| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ t in Ioc (0 : ℝ) 1, G t ^ 2)) ^ 2 := by
        gcongr
        exact h2.trans h1
    _ = _ := h4

theorem integrable_norm_fderiv_sq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable fun u => ‖fderiv ℝ f u‖ ^ 2 := by
  have hc : HasCompactSupport fun u => ‖fderiv ℝ f u‖ ^ 2 := by
    refine (hfc.fderiv (𝕜 := ℝ)).mono fun x hx h => hx ?_
    simp [h]
  exact ((hf.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hc

/-- **Translation estimate**: `∫ (f(u + a) − f(u + b))² ≤ |a − b|² ∫ |∇f|²`. -/
theorem integral_sq_translate_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (a b : ℂ) :
    ∫ u, (f (u + a) - f (u + b)) ^ 2 ≤ ‖a - b‖ ^ 2 * ∫ u, ‖fderiv ℝ f u‖ ^ 2 := by
  set c : ℝ → ℂ := fun t => b + t • (a - b) with hc
  have hcc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  set F : ℂ → ℝ → ℝ := fun u t => ‖fderiv ℝ f (u + c t)‖ ^ 2 with hF
  have hFc : Continuous (Function.uncurry F) :=
    (hDf.comp (continuous_fst.add (hcc.comp continuous_snd))).norm.pow 2
  -- the fundamental theorem of calculus along the segment
  have hftc : ∀ u, f (u + a) - f (u + b) =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (u + c t) (a - b) := by
    intro u
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (u + c t))
        (fderiv ℝ f (u + c t) (a - b)) t := by
      intro t _
      have hγ : HasDerivAt (fun t : ℝ => u + c t) (a - b) t := by
        have := ((hasDerivAt_id t).smul_const (a - b))
        simpa [hc, one_smul, add_assoc] using (this.const_add b).const_add u
      exact ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hγ
    have hint : IntervalIntegrable (fun t => fderiv ℝ f (u + c t) (a - b)) volume 0 1 :=
      ((hDf.comp (continuous_const.add hcc)).clm_apply continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [hc]
  -- pointwise bound
  have hpt : ∀ u, (f (u + a) - f (u + b)) ^ 2 ≤
      ‖a - b‖ ^ 2 * ∫ t in (0 : ℝ)..1, F u t := by
    intro u
    rw [hftc u]
    refine (sq_intervalIntegral_le ((hDf.comp (continuous_const.add hcc)).clm_apply
      continuous_const)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
    · exact (((hDf.comp (continuous_const.add hcc)).clm_apply continuous_const).pow 2
        ).intervalIntegrable _ _
    · exact (continuous_const.mul (hFc.comp (continuous_const.prodMk continuous_id))
        ).intervalIntegrable _ _
    · have := (fderiv ℝ f (u + c t)).le_opNorm (a - b)
      have h' : |fderiv ℝ f (u + c t) (a - b)| ≤ ‖fderiv ℝ f (u + c t)‖ * ‖a - b‖ := by
        simpa [Real.norm_eq_abs] using this
      calc (fderiv ℝ f (u + c t) (a - b)) ^ 2 ≤ (‖fderiv ℝ f (u + c t)‖ * ‖a - b‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h' 2
        _ = ‖a - b‖ ^ 2 * F u t := by simp only [hF]; ring
  -- integrate and swap
  have hA : Integrable fun u => (f (u + a) - f (u + b)) ^ 2 := by
    have h1 : Continuous fun u => (f (u + a) - f (u + b)) ^ 2 :=
      ((hf.continuous.comp (continuous_id.add continuous_const)).sub
        (hf.continuous.comp (continuous_id.add continuous_const))).pow 2
    refine h1.integrable_of_hasCompactSupport ?_
    have ha := hfc.comp_homeomorph (Homeomorph.addRight a)
    have hb := hfc.comp_homeomorph (Homeomorph.addRight b)
    refine (ha.sub hb).mono fun x hx h => hx ?_
    simp only [Pi.sub_apply, Function.comp_apply, Homeomorph.coe_addRight]
    simpa using h
  have hE := integrable_norm_fderiv_sq hf hfc
  have hI0 : 0 ≤ ∫ u, ‖fderiv ℝ f u‖ ^ 2 := integral_nonneg fun u => sq_nonneg _
  have hfin : ∀ u, IntegrableOn (F u) (Ioc (0 : ℝ) 1) := fun u =>
    ((hFc.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hI0),
    ofReal_integral_eq_lintegral_ofReal hA (Eventually.of_forall fun u => sq_nonneg _)]
  calc ∫⁻ u, ENNReal.ofReal ((f (u + a) - f (u + b)) ^ 2)
      ≤ ∫⁻ u, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖a - b‖ ^ 2 * F u t) := by
        refine lintegral_mono fun u => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal ((hfin u).const_mul _)
          (Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
        exact ENNReal.ofReal_le_ofReal (hpt u)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ u, ENNReal.ofReal (‖a - b‖ ^ 2 * F u t) := by
        refine lintegral_lintegral_swap ?_
        exact (ENNReal.measurable_ofReal.comp
          (measurable_const.mul hFc.measurable)).aemeasurable
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖a - b‖ ^ 2 * ∫ u, ‖fderiv ℝ f u‖ ^ 2) := by
        refine lintegral_congr fun t => ?_
        have hEt : Integrable fun u => ‖a - b‖ ^ 2 * F u t := by
          have := (hE.comp_add_right (c t)).const_mul (‖a - b‖ ^ 2)
          simpa [hF] using this
        rw [← ofReal_integral_eq_lintegral_ofReal hEt
          (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          integral_const_mul]
        congr 2
        exact integral_add_right_eq_self (fun u => ‖fderiv ℝ f u‖ ^ 2) (c t)
    _ = ENNReal.ofReal (‖a - b‖ ^ 2 * ∫ u, ‖fderiv ℝ f u‖ ^ 2) := by
        rw [setLIntegral_const]
        simp

/-- **Variance of a difference of translates**, uniformly in the window. -/
theorem zeroGFFTestCov_translate_le {U : TopologicalSpace.Opens ℂ} (hadm : ZBAdmissible U)
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (a b : ℂ) (φ : TestOn U)
    (hφ : ∀ x, φ x = ψ (x - a) - ψ (x - b)) :
    zeroGFFTestCov U φ φ ≤ 2 * π * ‖a - b‖ ^ 2 * ∫ x, ψ x ^ 2 := by
  have hψ2 : Integrable fun x => ψ x ^ 2 :=
    (hψ.pow 2).integrable_of_hasCompactSupport (hψc.mono fun x hx h => hx (by simpa using h))
  have hI : 0 ≤ ∫ x, ψ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  apply zeroGFFTestCov_le_of_dual hadm φ
  intro f hf
  have hfc : Continuous f := hf.1.continuous
  have hfs : HasCompactSupport f := hf.2.1
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have hE : dirichletEnergyOn (U : Set ℂ) f = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 :=
    energy_eq_of_tsupport_subset hf.2.2
  have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ f z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  -- move the translates onto `f`
  have hint : ∀ c : ℂ, Integrable fun x => f x * ψ (x - c) := fun c =>
    (hfc.mul (hψ.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (hfs.mul_right)
  have e1 : ∫ x, f x * φ x = ∫ u, (f (u + a) - f (u + b)) * ψ u := by
    have : (fun x => f x * φ x) = fun x => f x * ψ (x - a) - f x * ψ (x - b) := by
      funext x; rw [hφ]; ring
    rw [this, integral_sub (hint a) (hint b)]
    have ha := integral_add_right_eq_self (μ := (volume : Measure ℂ))
      (fun x => f x * ψ (x - a)) a
    have hb := integral_add_right_eq_self (μ := (volume : Measure ℂ))
      (fun x => f x * ψ (x - b)) b
    simp only [add_sub_cancel_right] at ha hb
    rw [← ha, ← hb, ← integral_sub]
    · congr 1; funext u; ring
    · exact (hint a).comp_add_right a |>.congr (Eventually.of_forall fun u => by simp)
    · exact (hint b).comp_add_right b |>.congr (Eventually.of_forall fun u => by simp)
  rw [e1, hE]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, zero_mul, integral_zero, abs_zero, norm_zero]
    have : 0 ≤ (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := mul_nonneg (by positivity) hE0
    nlinarith
  have hc : 0 < 2 * π * ‖a - b‖ ^ 2 := by
    have : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    positivity
  set c := 2 * π * ‖a - b‖ ^ 2
  have hΔ := integral_sq_translate_le hf1 hfs a b
  have hΔi : Integrable fun u => (f (u + a) - f (u + b)) ^ 2 := by
    have h1 : Continuous fun u => (f (u + a) - f (u + b)) ^ 2 :=
      ((hfc.comp (continuous_id.add continuous_const)).sub
        (hfc.comp (continuous_id.add continuous_const))).pow 2
    refine h1.integrable_of_hasCompactSupport ?_
    have ha := hfs.comp_homeomorph (Homeomorph.addRight a)
    have hb := hfs.comp_homeomorph (Homeomorph.addRight b)
    refine (ha.sub hb).mono fun x hx h => hx ?_
    simp only [Pi.sub_apply, Function.comp_apply, Homeomorph.coe_addRight]
    simpa using h
  have hbound : ∀ u, |(f (u + a) - f (u + b)) * ψ u| ≤
      (f (u + a) - f (u + b)) ^ 2 / (2 * c) + c * ψ u ^ 2 / 2 := by
    intro u
    set x := f (u + a) - f (u + b)
    set y := ψ u
    rw [abs_mul, div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    have h1 := sq_nonneg (|x| - c * |y|)
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have h3 : c ^ 2 * |y| ^ 2 = c ^ 2 * y ^ 2 := by rw [sq_abs]
    nlinarith
  calc |∫ u, (f (u + a) - f (u + b)) * ψ u|
      ≤ ∫ u, |(f (u + a) - f (u + b)) * ψ u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, ((f (u + a) - f (u + b)) ^ 2 / (2 * c) + c * ψ u ^ 2 / 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _)
          ((hΔi.div_const _).add ((hψ2.const_mul c).div_const 2))
          (Eventually.of_forall hbound)
    _ = (∫ u, (f (u + a) - f (u + b)) ^ 2) / (2 * c) + c * (∫ u, ψ u ^ 2) / 2 := by
        rw [integral_add (hΔi.div_const _) ((hψ2.const_mul c).div_const 2), integral_div,
          integral_div, integral_const_mul]
    _ ≤ (‖a - b‖ ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) / (2 * c) + c * (∫ u, ψ u ^ 2) / 2 := by
        gcongr
    _ = (2 * π)⁻¹ * (∫ z, ‖fderiv ℝ f z‖ ^ 2) / 2 +
          2 * π * ‖a - b‖ ^ 2 * (∫ x, ψ x ^ 2) / 2 := by
        have hn : ‖a - b‖ ≠ 0 := (norm_pos_iff.2 (sub_ne_zero.2 hab)).ne'
        simp only [c]
        field_simp

end IGBlueprint.Lib.N25_2
