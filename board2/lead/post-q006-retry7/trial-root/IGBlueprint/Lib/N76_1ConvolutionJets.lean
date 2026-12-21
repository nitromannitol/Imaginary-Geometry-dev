import IGBlueprint.Lib.N76_1TargetSmooth
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! All derivatives of a smooth convolution are the corresponding
averages of translated derivatives. This uses the existing dominated
first-derivative lemma and the multilinear curry equivalence. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N76_1ConvolutionJets

/-- Exact derivative formula for every order, including the zero-th,
for the actual smooth average of a compactly supported function. -/
theorem convolution_jet (ν : Measure ℂ) [IsFiniteMeasure ν] {g : ℂ→ℂ} (hg : Continuous g)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℂ→E} (hF : ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (n : ℕ) (x : ℂ) :
    iteratedFDeriv ℝ n (fun x=>∫ y,F (x-g y)∂ν) x = ∫ y,iteratedFDeriv ℝ n F (x-g y)∂ν := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ ℂ E).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ n ih =>
    have he : iteratedFDeriv ℝ n (fun x=>∫ y,F (x-g y)∂ν) = fun x=>∫ y,iteratedFDeriv ℝ n F (x-g y)∂ν := funext ih
    have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ n F) := hF.iteratedFDeriv_right (by simp)
    have hfd := (QuantumZipper.K3.hasFDerivAt_integral_comp_sub ν hg hd (hFc.iteratedFDeriv n) x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,he,hfd]
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1)=>ℂ) E).symm.toContinuousLinearEquiv
    change C (∫ y,fderiv ℝ (iteratedFDeriv ℝ n F) (x-g y)∂ν)=_
    calc
      _ = ∫ y,C (fderiv ℝ (iteratedFDeriv ℝ n F) (x-g y))∂ν :=
        (ContinuousLinearEquiv.integral_comp_comm (𝕜:=ℝ) C (fun y : ℂ=>fderiv ℝ (iteratedFDeriv ℝ n F) (x-g y))).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun y=>by rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]; rfl)

end IGBlueprint.Lib.N76_1ConvolutionJets

#print axioms IGBlueprint.Lib.N76_1ConvolutionJets.convolution_jet
