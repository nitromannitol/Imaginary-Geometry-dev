import IGBlueprint.Lib.N30_2AnnulusCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The zero-trace Poincaré estimate on a straight bank collar, in
ordinary planar Lebesgue measure. Its constant is the squared vertical
width and does not depend on the horizontal interval. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper.K3

namespace IGBlueprint.Lib.N25_5BankRectangle

/-- A rectangular collar on the upper side of the real axis. -/
def bankRect (a b e : ℝ) : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ioc a b ×ˢ Ioc 0 e)

theorem measurableSet_bankRect (a b e : ℝ) : MeasurableSet (bankRect a b e) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ioc.prod measurableSet_Ioc)

/-- Fubini with the vertical interval on the inside of the integral. -/
theorem integral_bankRect {f : ℂ → ℝ} (hf : Continuous f) {a b e : ℝ} (hab : a ≤ b) (he : 0 ≤ e) :
    ∫ z in bankRect a b e, f z = ∫ x in a..b, ∫ y in 0..e, f ((x:ℂ)+y*Complex.I) := by
  let F (p : ℝ × ℝ) := f ((p.1 : ℂ)+p.2*Complex.I)
  have hFc : Continuous F := hf.comp (by fun_prop)
  have hInt : IntegrableOn F (Ioc a b ×ˢ Ioc 0 e) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding F (Ioc a b ×ˢ Ioc 0 e)
  have hEq : ∫ z in bankRect a b e, f z = ∫ p in Ioc a b ×ˢ Ioc 0 e, F p := by
    simpa only [bankRect,F,Complex.measurableEquivRealProd_apply,Complex.re_add_im] using h
  rw [hEq,Measure.volume_eq_prod,← Measure.prod_restrict] at ⊢
  change Integrable F (volume.restrict (Ioc a b ×ˢ Ioc 0 e)) at hInt
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hInt
  rw [integral_prod _ hInt,intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards with x
  rw [intervalIntegral.integral_of_le he]

/-- Along a vertical segment starting at the bank, the fundamental
theorem of calculus and Cauchy--Schwarz give the width times the
integrated squared derivative. -/
theorem vertical_sq_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {x e y : ℝ}
    (he : 0 ≤ e) (hy : y ∈ Icc 0 e) (h0 : f (x:ℂ) = 0) :
    f ((x:ℂ)+y*Complex.I)^2 ≤ e*∫ t in 0..e, ‖fderiv ℝ f ((x:ℂ)+t*Complex.I)‖^2 := by
  let F (t : ℝ) := f ((x:ℂ)+t*Complex.I)
  let D (t : ℝ) := fderiv ℝ f ((x:ℂ)+t*Complex.I) Complex.I
  have hp : Continuous (fun t : ℝ => (x:ℂ)+t*Complex.I) := by fun_prop
  have hDc : Continuous D := (hf.continuous_fderiv one_ne_zero |>.comp hp).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have hp' : HasDerivAt (fun t : ℝ => (x:ℂ)+t*Complex.I) Complex.I t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (x:ℂ)
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp'
  have hF0 : F 0 = 0 := by simpa [F] using h0
  have h := IGBlueprint.Lib.N30_2AnnulusCircle.sq_le_length_mul_deriv hDc hd hy (show (0:ℝ) ∈ Icc 0 e from ⟨le_rfl,he⟩) hF0
  rw [sub_zero] at h
  have hGc : Continuous (fun t : ℝ => ‖fderiv ℝ f ((x:ℂ)+t*Complex.I)‖^2) := ((hf.continuous_fderiv one_ne_zero).comp hp).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) he ((hDc.pow 2).intervalIntegrable _ _)
    (hGc.intervalIntegrable _ _) (fun t _ => ?_)
  · exact h.trans (mul_le_mul_of_nonneg_left hmono he)
  · have hnorm := (fderiv ℝ f ((x:ℂ)+t*Complex.I)).le_opNorm Complex.I
    rw [Complex.norm_I,mul_one,Real.norm_eq_abs] at hnorm
    change |D t| ≤ _ at hnorm
    exact (sq_abs (D t)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hnorm 2)

/-- The actual squared norm of a smooth function vanishing at the
straight bank is at most the square of the collar width times the
Dirichlet gradient integral on the collar itself. -/
theorem bank_rectangle_poincare {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {a b e : ℝ} (hab : a ≤ b) (he : 0 ≤ e)
    (h0 : ∀ x ∈ Icc a b, f (x:ℂ) = 0) :
    ∫ z in bankRect a b e, f z^2 ≤ e^2*∫ z in bankRect a b e, ‖fderiv ℝ f z‖^2 := by
  let P (x : ℝ) := ∫ y in 0..e, f ((x:ℂ)+y*Complex.I)^2
  let Q (x : ℝ) := ∫ y in 0..e, ‖fderiv ℝ f ((x:ℂ)+y*Complex.I)‖^2
  have hP : Continuous P := by
    dsimp [P]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 e
    unfold Function.uncurry
    fun_prop
  have hQ : Continuous Q := by
    dsimp [Q]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 e
    unfold Function.uncurry
    exact ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).norm.pow 2
  have hrow (x : ℝ) (hx : x ∈ Icc a b) : P x ≤ e^2*Q x := by
    have hFc : Continuous (fun y : ℝ => f ((x:ℂ)+y*Complex.I)^2) := (hf.continuous.comp (by fun_prop)).pow 2
    calc P x ≤ ∫ y in (0:ℝ)..e, e*Q x := by
          apply intervalIntegral.integral_mono_on (μ := volume) he (hFc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
          exact fun y hy => vertical_sq_bound hf he hy (h0 x hx)
      _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring
  have hFsq : Continuous (fun z => f z^2) := hf.continuous.pow 2
  have hDsq : Continuous (fun z => ‖fderiv ℝ f z‖^2) := (hf.continuous_fderiv one_ne_zero).norm.pow 2
  rw [integral_bankRect hFsq hab he,integral_bankRect hDsq hab he]
  change (∫ x in a..b, P x) ≤ e^2*∫ x in a..b, Q x
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (hP.intervalIntegrable _ _) ((hQ.const_mul _).intervalIntegrable _ _) hrow

end IGBlueprint.Lib.N25_5BankRectangle
