import IGBlueprint.Lib.N21_3GapIto
import IGBlueprint.Lib.N21_3AngleReg
import IGBlueprint.Lib.N21_3AngleLimits

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def angleCenterMap (g : ℝ → ℝ) (lmb : ℝ) (x : Fin 2 → ℝ) := g (x 1)+lmb*x 0

theorem fderiv_angleCenterMap {g : ℝ → ℝ} (hg : Differentiable ℝ g) (lmb : ℝ) (x v : Fin 2 → ℝ) :
    fderiv ℝ (angleCenterMap g lmb) x v=deriv g (x 1)*v 1+lmb*v 0 := by
  let l : (Fin 2→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let m : (Fin 2→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd := ((hg (x 1)).hasDerivAt.comp_hasFDerivAt x (l.hasFDerivAt (x:=x))).add ((m.hasFDerivAt (x:=x)).const_mul lmb)
  have hh := hd.congr_of_eventuallyEq (show angleCenterMap g lmb =ᶠ[𝓝 x] _ from Eventually.of_forall fun _=>rfl)
  rw [hh.fderiv]
  simp [l,m,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]

theorem fderiv2_angleCenterMap {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (lmb : ℝ) (x v : Fin 2→ℝ) :
    fderiv ℝ (fderiv ℝ (angleCenterMap g lmb)) x v v=deriv (deriv g) (x 1)*(v 1)^2 := by
  let l : (Fin 2→ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hF : ContDiff ℝ 3 (angleCenterMap g lmb) := (hg.comp (contDiff_apply ℝ ℝ 1)).add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))
  have hgd : ContDiff ℝ 2 (deriv g) := hg.deriv'
  have hf : DifferentiableAt ℝ (fderiv ℝ (angleCenterMap g lmb)) x := ((hF.fderiv_right (show (2:WithTop ℕ∞)+1≤3 by norm_num)).differentiable (by norm_num)) x
  have hd := hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have he : (fun y=>fderiv ℝ (angleCenterMap g lmb) y v)=(fun y=>deriv g (l y)*v 1+lmb*v 0) := by
    funext y
    exact fderiv_angleCenterMap (hg.differentiable (by norm_num)) lmb y v
  have hh := (((hgd.differentiable (by norm_num) (l x)).hasDerivAt.comp_hasFDerivAt x l.hasFDerivAt).mul_const (v 1)).add_const (lmb*v 0)
  have hhEq := congrArg (fun F : (Fin 2→ℝ) → ℝ=>fderiv ℝ F x v) he
  have hh' := hh.congr_of_eventuallyEq (show (fun y=>deriv g (l y)*v 1+lmb*v 0) =ᶠ[𝓝 x] _ from Eventually.of_forall fun y=>rfl)
  rw [hd.fderiv,hh'.fderiv] at hhEq
  simpa [l,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,pow_two,mul_assoc,mul_comm,mul_left_comm] using hhEq

theorem angleCenter_active_gen_noise (p : Seed) {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/4) (e : PlaneRay) (u lmb : ℝ)
    (x : Fin 2→ℝ) (hY : x 1=1-Real.cos (e.X u)) (hy : x 1∈Icc 0 1) :
    itoGen (angleCenterMap (angleReg ε hε) lmb) x (gapDriftVec p e u) (fun i j=>gapNoiseVec p e u i*gapNoiseVec p e u j)=
      angleGen (cc p) (cc p+uu p) p.b (e.X u) ε ∧
    fderiv ℝ (angleCenterMap (angleReg ε hε) lmb) x (gapNoiseVec p e u)=angleNoise (cc p) (e.X u) ε+lmb := by
  have hg := contDiff_angleReg hε hε1
  have hder := angleReg_eval_derivs hε hε1 hy
  dsimp only at hder
  constructor
  · rw [itoGen_rank_one,fderiv_angleCenterMap (hg.differentiable (by norm_num)),fderiv2_angleCenterMap hg,hder.2.1,hder.2.2]
    simp [gapDriftVec,gapNoiseVec,angleGen,angleDen,gapDrift,gapNoise,hY]
    ring
  · rw [fderiv_angleCenterMap (hg.differentiable (by norm_num)),hder.2.1]
    simp [gapNoiseVec,angleNoise,angleDen,gapNoise,hY]
    ring

end IGBlueprint.Lib.N21_3
