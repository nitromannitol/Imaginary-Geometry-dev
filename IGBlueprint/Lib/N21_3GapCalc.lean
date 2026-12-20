import IGBlueprint.Lib.N21_3SlopePhysical

set_option autoImplicit false
noncomputable section
open Set Complex Filter Topology
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def gapMap (p : Seed) (x : ModeIndex → ℝ) : ℝ :=
  ((cc p+uu p)^2-(x (some 0)^2+x (some 1)^2))/(2*cc p*uu p)

theorem contDiff_gapMap (p : Seed) : ContDiff ℝ 3 (gapMap p) := by unfold gapMap;fun_prop

theorem fderiv_gapMap (p : Seed) (x v : ModeIndex → ℝ) :
    fderiv ℝ (gapMap p) x v= -(x (some 0)*v (some 0)+x (some 1)*v (some 1))/(cc p*uu p) := by
  let l : (ModeIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (some 0)
  let m : (ModeIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (some 1)
  have hd := ((hasFDerivAt_const ((cc p+uu p)^2) x).sub (((l.hasFDerivAt (x:=x)).pow 2).add ((m.hasFDerivAt (x:=x)).pow 2))).mul_const ((2*cc p*uu p)⁻¹)
  have hh := hd.congr_of_eventuallyEq (show gapMap p =ᶠ[𝓝 x] _ from Eventually.of_forall fun y=>rfl)
  rw [hh.fderiv]
  simp [l,m,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,div_eq_mul_inv,mul_inv_rev]
  ring

theorem fderiv2_gapMap (p : Seed) (x v : ModeIndex → ℝ) :
    fderiv ℝ (fderiv ℝ (gapMap p)) x v v= -(v (some 0)^2+v (some 1)^2)/(cc p*uu p) := by
  let l : (ModeIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (some 0)
  let m : (ModeIndex → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (some 1)
  have hf : DifferentiableAt ℝ (fderiv ℝ (gapMap p)) x := (((contDiff_gapMap p).fderiv_right (show (1:WithTop ℕ∞)+1≤3 by norm_num)).differentiable (by norm_num)) x
  have hd := hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have he : (fun y=>fderiv ℝ (gapMap p) y v)=(fun y=> -(l y*l v+m y*m v)/(cc p*uu p)) := by
    funext y
    rw [fderiv_gapMap]
    rfl
  have hh := (((l.hasFDerivAt (x:=x)).mul_const (l v)).add ((m.hasFDerivAt (x:=x)).mul_const (m v))).neg.mul_const ((cc p*uu p)⁻¹)
  have hh' := hh.congr_of_eventuallyEq (show (fun y=> -(l y*l v+m y*m v)/(cc p*uu p)) =ᶠ[𝓝 x] _ from Eventually.of_forall fun y=>rfl)
  have hhEq := congrArg (fun F : (ModeIndex → ℝ) → ℝ=>fderiv ℝ F x v) he
  rw [hd.fderiv,hh'.fderiv] at hhEq
  convert hhEq using 1 <;> simp [l,m,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,pow_two,div_eq_mul_inv] <;> ring

end IGBlueprint.Lib.N21_3
