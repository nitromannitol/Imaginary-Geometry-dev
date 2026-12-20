import IGBlueprint.Lib.SemimartTaylor

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace IGBlueprint.Lib.N21_3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differential of an exponentially rescaled linear coordinate. -/
theorem fderiv_exp_linear (ℓ h : E →L[ℝ] ℝ) (x v : E) :
    fderiv ℝ (fun x=>Real.exp (-(h x))*ℓ x) x v = Real.exp (-(h x))*(ℓ v-h v*ℓ x) := by
  have hd := ((h.hasFDerivAt (x:=x)).neg.exp).mul (ℓ.hasFDerivAt (x:=x))
  have he : HasFDerivAt (fun x=>Real.exp (-(h x))*ℓ x) _ x := hd
  rw [he.fderiv]
  simp [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  ring

/-- The Hessian along a direction which leaves the exponential clock
fixed vanishes. -/
theorem fderiv2_exp_linear_clock_zero (ℓ h : E →L[ℝ] ℝ) (x v : E) (hv : h v=0) :
    fderiv ℝ (fderiv ℝ (fun x=>Real.exp (-(h x))*ℓ x)) x v v=0 := by
  let F : E → ℝ := fun x=>Real.exp (-(h x))*ℓ x
  have hf : ContDiff ℝ 2 F := by unfold F;fun_prop
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x := ((hf.fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).differentiable (by norm_num)) x
  have hd := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have he : (fun y=>fderiv ℝ F y v)=(fun y=>Real.exp (-(h y))*ℓ v) := by
    funext y
    simp [F,fderiv_exp_linear,hv]
  have heq := congrArg (fun g : E → ℝ=>fderiv ℝ g x v) he
  rw [hd.fderiv] at heq
  have hh := ((h.hasFDerivAt (x:=x)).neg.exp).mul_const (ℓ v)
  have hh' : HasFDerivAt (fun y=>Real.exp (-(h y))*ℓ v) _ x := hh
  rw [hh'.fderiv] at heq
  simpa [F,hv,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] using heq

end IGBlueprint.Lib.N21_3
