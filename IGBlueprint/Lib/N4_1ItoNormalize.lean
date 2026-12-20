import IGBlueprint.Lib.N4_1ChartVelocity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Normalize the reflected chart at spatial scale √q. Differentiation
of its real slice gives the coefficients of the unit-variance formula. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem scaled_slice_derivatives {O : Set ℂ} {f : ℂ → ℂ}
    (ho : IsOpen O) (hf : DifferentiableOn ℂ f O) {k : ℝ} (hk : 0 < k)
    (y x : ℝ) (hx : ((k*x : ℝ) : ℂ) ∈ O) :
    HasDerivAt (fun z : ℝ => ((f (k*z : ℝ)).re - y) / k)
      (deriv f (k*x : ℝ)).re x ∧
    HasDerivAt (fun z : ℝ => (deriv f (k*z : ℝ)).re)
      (2 * (k * (deriv (deriv f) (k*x : ℝ)).re / 2)) x ∧
    HasDerivAt (fun z : ℝ => k * (deriv (deriv f) (k*z : ℝ)).re / 2)
      (k ^ 2 * (deriv (deriv (deriv f)) (k*x : ℝ)).re / 2) x := by
  have h (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g O) :
      HasDerivAt (fun z : ℝ => (g (k*z : ℝ)).re) ((deriv g (k*x : ℝ)).re * k) x := by
    have hs : HasDerivAt (fun z : ℝ => k*z) k x := by
      simpa using (hasDerivAt_id' x).const_mul k
    exact (hg.differentiableAt (ho.mem_nhds hx)).hasDerivAt.real_of_complex.comp x hs
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_div_cancel_right₀ _ hk.ne'] using ((h f hf).sub_const y).div_const k
  · convert h _ (hf.deriv ho) using 1
    ring
  · rw [show k ^ 2 * (deriv (deriv (deriv f)) (k*x : ℝ)).re / 2 =
      k * ((deriv (deriv (deriv f)) (k*x : ℝ)).re * k) / 2 by ring]
    exact ((h _ ((hf.deriv ho).deriv ho)).const_mul k).div_const 2

theorem scaled_slice_increments {T : ℝ} {f V : ℝ → ℂ} (hc : ContinuousOn f (Icc 0 T))
    (hv : ContinuousOn V (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (V t) t)
    (y k : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((f t).re - y) / k - ((f 0).re - y) / k = ∫ u in (0 : ℝ)..t, (V u).re / k := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv' : ContinuousOn (fun u => (V u).re / k) (Icc 0 t) :=
    (Complex.continuous_re.comp_continuousOn (hv.mono hsub)).div_const k
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u => ((f u).re - y) / k)
    ht.1 ((Complex.continuous_re.comp_continuousOn (hc.mono hsub)).sub continuousOn_const |>.div_const k)
    ?_ (hv'.intervalIntegrable_of_Icc ht.1)).symm
  intro u hu
  have h : HasDerivAt (fun v => (f v).re) (V u).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hd u ⟨hu.1,hu.2.trans_le ht.2⟩)
  exact (h.sub_const y).div_const k

end IGBlueprint.Lib.N4_1
