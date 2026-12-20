import IGBlueprint.Lib.N3_2ZhanODE

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology

namespace IGBlueprint.Lib.N3_2

/-- First derivative of the Euler integral on (-1,1). -/
theorem hasDerivAt_eulerIntegral {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ioo (-1:ℝ) 1) :
    HasDerivAt (eulerIntegral a q) (-q*eulerMoment (fun t=>eulerWeight a q t*t) (q-1) x) x :=
  hasDerivAt_eulerMoment (show Measurable (eulerWeight a q) from by unfold eulerWeight; fun_prop)
    (integrable_eulerWeight ha (by linarith)) hx

/-- Second derivative, again with the actual fixed Euler weight. -/
theorem hasDerivAt_eulerIntegral_deriv {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ioo (-1:ℝ) 1) :
    HasDerivAt (deriv (eulerIntegral a q))
      (q*(q-1)*eulerMoment (fun t=>eulerWeight a q t*t*t) (q-2) x) x := by
  have hm : Measurable (eulerWeight a q) := by unfold eulerWeight; fun_prop
  have hi := integrable_weight_mul_id hm (integrable_eulerWeight ha (by linarith : -1<q))
  have h := (hasDerivAt_eulerMoment (p:=q-1) (hm.mul measurable_id) hi hx).const_mul (-q)
  have he : -q*(-(q-1)*eulerMoment (fun t=>eulerWeight a q t*t*t) (q-1-1) x) =
      q*(q-1)*eulerMoment (fun t=>eulerWeight a q t*t*t) (q-2) x := by
    rw [show q-1-1=q-2 by ring]
    ring
  apply (h.congr_deriv he).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact (hasDerivAt_eulerIntegral ha hq ht).deriv

/-- Equation (3.1) in Zhan's paper (with a = 2ρ/κ, b = -q, c = a+q+1),
for the actual Euler integral. -/
theorem euler_gauss_equation {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ioo (-1:ℝ) 1) :
    x*(1-x)*deriv (deriv (eulerIntegral a q)) x +
      (a+q+1-(a-q+1)*x)*deriv (eulerIntegral a q) x + a*q*eulerIntegral a q x=0 := by
  rw [(hasDerivAt_eulerIntegral_deriv ha hq hx).deriv,(hasDerivAt_eulerIntegral ha hq hx).deriv]
  have he := euler_moment_equation ha hq hx
  linear_combination q*he

/-- The normalized Euler solution satisfies the same Gauss equation. -/
theorem eulerHyp_gauss_equation {a q x : ℝ} (ha : 0<a) (hq : 0<q) (hx : x∈Ioo (-1:ℝ) 1) :
    x*(1-x)*deriv (deriv (eulerHyp a q)) x +
      (a+q+1-(a-q+1)*x)*deriv (eulerHyp a q) x + a*q*eulerHyp a q x=0 := by
  let C := eulerIntegral a q 0
  have hd (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) : deriv (eulerHyp a q) t=deriv (eulerIntegral a q) t/C := by
    exact ((HasDerivAt.div_const (hasDerivAt_eulerIntegral ha hq ht) C).deriv).trans
      (congrArg (fun z=>z/C) (hasDerivAt_eulerIntegral ha hq ht).deriv.symm)
  have hdd : deriv (deriv (eulerHyp a q)) x=deriv (deriv (eulerIntegral a q)) x/C := by
    have h := (hasDerivAt_eulerIntegral_deriv ha hq hx).div_const C
    have he := h.congr_of_eventuallyEq (show deriv (eulerHyp a q)=ᶠ[𝓝 x] fun t=>deriv (eulerIntegral a q) t/C from by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hd t ht)
    exact he.deriv.trans (congrArg (fun z=>z/C) (hasDerivAt_eulerIntegral_deriv ha hq hx).deriv.symm)
  rw [hdd,hd x hx]
  change x*(1-x)*(deriv (deriv (eulerIntegral a q)) x/C)+
    (a+q+1-(a-q+1)*x)*(deriv (eulerIntegral a q) x/C)+a*q*(eulerIntegral a q x/C)=0
  rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,←add_div,←add_div,euler_gauss_equation ha hq hx,zero_div]

end IGBlueprint.Lib.N3_2
