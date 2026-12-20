import IGBlueprint.Lib.N3_2ZhanV
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N3_2

/-- The positive Euler factor is twice differentiable on the open
cross-ratio interval. -/
theorem intermediateU_differentiable {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hx : x∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ (intermediateU k ρ) x ∧
      DifferentiableAt ℝ (deriv (intermediateU k ρ)) x := by
  by_cases h : ρ=0
  · have he : intermediateU k ρ=fun _=>1 := by funext x; simp [intermediateU,h]
    rw [he]
    simp
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    have he : intermediateU k ρ=eulerHyp (2*ρ/k) (4/k-1) := by funext x; simp [intermediateU,h]
    rw [he]
    let a := 2*ρ/k
    let q := 4/k-1
    let C := eulerIntegral a q 0
    have hd (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : deriv (eulerHyp a q) t=deriv (eulerIntegral a q) t/C :=
      ((hasDerivAt_eulerIntegral ha hq ht).div_const C).deriv.trans
        (congrArg (fun z=>z/C) (hasDerivAt_eulerIntegral ha hq ht).deriv.symm)
    have hx' : x∈Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
    refine ⟨((hasDerivAt_eulerIntegral ha hq hx').div_const C).differentiableAt,?_⟩
    exact (((hasDerivAt_eulerIntegral_deriv ha hq hx').div_const C).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with t ht; exact hd t ht)).differentiableAt

/-- The function V is positive before a cross-ratio collision. -/
theorem intermediateV_pos {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hx : x∈Ioo (0:ℝ) 1) : 0 < intermediateV k ρ x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (intermediateU_pos hk hk4 hρ (Ioo_subset_Icc_self hx))

/-- The first and second derivatives of V, with its actual Euler factor. -/
theorem intermediateV_derivatives {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hx : x∈Ioo (0:ℝ) 1) :
    let p := ρ/k
    let U := intermediateU k ρ
    deriv (intermediateV k ρ) x=p*x^(p-1)*U x+x^p*deriv U x ∧
    deriv (deriv (intermediateV k ρ)) x=p*(p-1)*x^(p-2)*U x+2*p*x^(p-1)*deriv U x+x^p*deriv (deriv U) x := by
  dsimp only
  let p := ρ/k
  let U := intermediateU k ρ
  have hd (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) :
      deriv (intermediateV k ρ) z=p*z^(p-1)*U z+z^p*deriv U z := by
    exact ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hz.1.ne')).mul
      (intermediateU_differentiable hk hk4 hρ hz).1.hasDerivAt).deriv
  refine ⟨hd x hx,?_⟩
  obtain ⟨hU,hU'⟩ := intermediateU_differentiable hk hk4 hρ hx
  have h₁ := ((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hx.1.ne')).const_mul p).mul hU.hasDerivAt
  have h₂ := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.1.ne')).mul hU'.hasDerivAt
  have h := (h₁.add h₂).congr_of_eventuallyEq (show deriv (intermediateV k ρ)=ᶠ[𝓝 x]
    (fun z=>p*z^(p-1)*U z+z^p*deriv U z) from by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz; exact hd z hz)
  rw [h.deriv]
  rw [show p-1-1=p-2 by ring]
  ring

/-- The normalized logarithmic derivative of U and its drift agree with
Zhan's definition (3.5). -/
theorem intermediateG_eq_U {k ρ x : ℝ} : intermediateG k ρ x =
    ρ+k*x*deriv (intermediateU k ρ) x/intermediateU k ρ x := by
  by_cases h : ρ=0
  · have he : intermediateU k ρ=fun _=>1 := by funext x; simp [intermediateU,h]
    rw [intermediateG,if_pos h,he,h]; simp
  · have he : intermediateU k ρ=eulerHyp (2*ρ/k) (4/k-1) := by funext x; simp [intermediateU,h]
    rw [intermediateG,if_neg h,he,eulerLogDerivative]; ring

/-- Equations (4.29) and (4.30) for the actual V factor, valid also at
zero force. -/
theorem intermediateV_equations {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hx : x∈Ioo (0:ℝ) 1) :
    x*deriv (intermediateV k ρ) x/intermediateV k ρ x=intermediateG k ρ x/k ∧
    k/2*(deriv (deriv (intermediateV k ρ)) x/intermediateV k ρ x)*x^2 =
      ((2-k/2)*(x+1)/(x-1)-k/2)*intermediateG k ρ x/k-ρ*(k-4-ρ)/(2*k) := by
  let p := ρ/k
  let U := intermediateU k ρ
  have hU : 0<U x := intermediateU_pos hk hk4 hρ (Ioo_subset_Icc_self hx)
  obtain ⟨h₁,h₂⟩ := intermediateV_derivatives hk hk4 hρ hx
  have hp : 0<x^p := Real.rpow_pos_of_pos hx.1 _
  have he₁ : x^(p-1)*x=x^p := by rw [←Real.rpow_add_one hx.1.ne']; congr 1; ring
  have he₂ : x^(p-2)*x=x^(p-1) := by rw [←Real.rpow_add_one hx.1.ne']; congr 1; ring
  have heG := intermediateG_eq_U (k:=k) (ρ:=ρ) (x:=x)
  have hlog : x*deriv (intermediateV k ρ) x/intermediateV k ρ x=p+x*deriv U x/U x := by
    rw [h₁]
    change x*(p*x^(p-1)*U x+x^p*deriv U x)/(x^p*U x)=p+x*deriv U x/U x
    field_simp [hp.ne',hU.ne']
    linear_combination p*U x*he₁
  refine ⟨?_,?_⟩
  · rw [hlog,heG]
    change p+x*deriv U x/U x=(ρ+k*x*deriv U x/U x)/k
    unfold p
    field_simp [hk.ne',hU.ne']
  · have hGauss := intermediateU_gauss hk hk4 hρ hx
    have hGauss' : x*(1-x)*(deriv (deriv U) x/U x)+
        ((2*ρ/k)+(4/k-1)+1-((2*ρ/k)-(4/k-1)+1)*x)*(deriv U x/U x)+(2*ρ/k)*(4/k-1)=0 := by
      field_simp [hU.ne',hk.ne'] at hGauss ⊢
      simpa [U,mul_comm,mul_left_comm,mul_assoc] using hGauss
    have hEq := intermediateV_equation_algebra hk.ne' hx.2.ne hx.1.ne' hGauss'
    have hNorm : deriv (deriv (intermediateV k ρ)) x/intermediateV k ρ x*x^2 =
        p*(p-1)+2*p*x*(deriv U x/U x)+x^2*(deriv (deriv U) x/U x) := by
      rw [h₂]
      change (p*(p-1)*x^(p-2)*U x+2*p*x^(p-1)*deriv U x+x^p*deriv (deriv U) x)/(x^p*U x)*x^2=_
      field_simp [hp.ne',hU.ne']
      linear_combination p*(p-1)*U x*(x*he₂+he₁)+2*p*x*deriv U x*he₁
    rw [mul_assoc,hNorm,heG]
    convert hEq using 1 <;> ring

end IGBlueprint.Lib.N3_2
