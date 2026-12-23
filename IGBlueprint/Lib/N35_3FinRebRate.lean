import IGBlueprint.Lib.N35_3FinRebMrk

/-!
# Node 35.3: the speed of a mark in the moving chart
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

theorem cot_cis {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) :
    ((Real.cot (x/2) : ℝ) : ℂ) = Complex.I * (cis x + 1)/(cis x - 1) ∧ cis x - 1 ≠ 0 := by
  have hs : Real.sin (x/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hs' : Complex.sin ((x/2 : ℝ) : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.2 hs
  have h0 := cne (x/2)
  have hI := Complex.I_ne_zero
  have e1 : Complex.sin ((x/2 : ℝ) : ℂ) = (cis (x/2) - (cis (x/2))⁻¹)/(2*Complex.I) := by
    rw [← cneg]
    unfold cis Complex.sin
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have e2 : Complex.cos ((x/2 : ℝ) : ℂ) = (cis (x/2) + (cis (x/2))⁻¹)/2 := by
    rw [← cneg]
    unfold cis Complex.cos
    push_cast
    ring
  have e3 : cis x = cis (x/2)^2 := by rw [pow_two, ← cadd]; congr 1; ring
  have h1 : cis (x/2) - (cis (x/2))⁻¹ ≠ 0 := by
    intro h
    rw [e1, h, zero_div] at hs'
    exact hs' rfl
  have h2 : cis x - 1 ≠ 0 := by
    have : cis x - 1 = cis (x/2) * (cis (x/2) - (cis (x/2))⁻¹) := by
      rw [e3]
      field_simp
    rw [this]
    exact mul_ne_zero h0 h1
  refine ⟨?_, h2⟩
  rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, e1, e2, e3]
  rw [e3] at h2
  have h3 : cis (x/2) - (cis (x/2))⁻¹ = (cis (x/2)^2 - 1)/cis (x/2) := by field_simp
  rw [h3]
  field_simp

/-- The rational identity, without inverses in disguise. -/
theorem mark_core {e f a A d1 d2 d3 d4 d5 d6 : ℂ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (h4 : d4 ≠ 0)
    (h5 : d5 ≠ 0) (h6 : d6 ≠ 0) (e1 : d1 = 1 - A*f) (e2 : d2 = f - a) (e3 : d3 = 1 - A*e) (e4 : d4 = e - a)
    (e5 : d5 = 1 - a*A) (e6 : d6 = f - e) :
    (f+e)/d6 + (2*e^2/d4^2 - 2/d3^2)/2 +
      (-(A*((1+A*e)/d3)*f - A*((f+e)/d6)*f)/d1 - -(a*((e+a)/d4) + a*((f+e)/d6))/d2) =
    (d5*e/(d4*d3))^2 * ((f + e - 2*a - 2*A*e*f + a*A*e + a*A*f)/(d6*d5)) := by
  field_simp
  subst e1 e2 e3 e4 e5 e6
  ring

/-- The rational identity: `e`, `f` stand for the tip and the mark, `a`, `A` for the second target and its conjugate. -/
theorem mark_alg {e f a A J : ℂ} (he : e ≠ 0) (hf : f ≠ 0) (hef : f - e ≠ 0) (h1 : 1 - A*f ≠ 0) (h2 : f - a ≠ 0)
    (h3 : 1 - A*e ≠ 0) (h4 : e - a ≠ 0) (h5 : 1 - a*A ≠ 0) (hJ : J ≠ 0) (hJ2 : J^2 = -1)
    {V F F' X X' R : ℂ} (hV : V = J*(f/e + 1)/(f/e - 1))
    (hF : F = 2/(1-a/e)^2 - 1) (hF' : F' = 2/(1-A*e)^2 - 1)
    (hX : X = -((A*((1+A*e)/(1-A*e)))*f + A*(J*V*f))/(1 - A*f))
    (hX' : X' = -((a*((1+a/e)/(1-a/e)))*f⁻¹ + a*(-J*V*f⁻¹))/(1 - a*f⁻¹))
    (hR : R = (f*(1-a/f)/(1-A*f))/(e*(1-a/e)/(1-A*e))) :
    V - (F - F')/(2*J) - 2*((X - X')/(2*J)) = ((1-a*A)/((1-a/e)*(1-A*e)))^2 * (J*(R+1)/(R-1)) := by
  have hc := mark_core h1 h2 h3 h4 h5 hef rfl rfl rfl rfl rfl rfl
  have hd := mul_ne_zero h1 h4
  have e1 : (1:ℂ) - a/e = (e-a)/e := by rw [sub_div, div_self he]
  have e2 : (1:ℂ) - a/f = (f-a)/f := by rw [sub_div, div_self hf]
  have e4 : R = (f-a)*(1-A*e)/((1-A*f)*(e-a)) := by
    rw [hR, e1, e2, mul_div_cancel₀ _ hf, mul_div_cancel₀ _ he, div_div_div_eq]
  have e5 : R - 1 = (f-e)*(1-a*A)/((1-A*f)*(e-a)) := by
    rw [e4, div_sub_one hd]
    congr 1
    ring
  have e6 : R + 1 = (f + e - 2*a - 2*A*e*f + a*A*e + a*A*f)/((1-A*f)*(e-a)) := by
    rw [e4, div_add_one hd]
    congr 1
    ring
  have e7 : V = J*((f+e)/(f-e)) := by
    rw [hV, div_add_one he, div_sub_one he, mul_div_assoc, div_div_div_cancel_right₀ he]
  have e8 : J*(R+1)/(R-1) = J*((f + e - 2*a - 2*A*e*f + a*A*e + a*A*f)/((f-e)*(1-a*A))) := by
    rw [e5, e6, mul_div_assoc, div_div_div_cancel_right₀ hd]
  have e9 : (2:ℂ)*J ≠ 0 := mul_ne_zero two_ne_zero hJ
  have e10 : ∀ z : ℂ, z/(2*J) = -J*z/2 := fun z => by
    rw [div_eq_div_iff e9 two_ne_zero]
    linear_combination (2*z)*hJ2
  have e11 : F = 2*e^2/(e-a)^2 - 1 := by
    rw [hF, e1, div_pow, div_div_eq_mul_div]
  have e12 : X = -(A*((1+A*e)/(1-A*e))*f - A*((f+e)/(f-e))*f)/(1-A*f) := by
    rw [hX, e7]
    congr 2
    linear_combination (A*((f+e)/(f-e))*f)*hJ2
  have e13 : X' = -(a*((e+a)/(e-a)) + a*((f+e)/(f-e)))/(f-a) := by
    have h : (1:ℂ) + a/e = (e+a)/e := by rw [add_div, div_self he]
    have h' : (1:ℂ) - a*f⁻¹ = (f-a)/f := by rw [← div_eq_mul_inv, e2]
    rw [hX', h', h, e1, div_div_div_cancel_right₀ he, e7, div_div_eq_mul_div]
    congr 1
    have hf' : f⁻¹*f = 1 := inv_mul_cancel₀ hf
    linear_combination (-(a*((e+a)/(e-a))) + a*J*(J*((f+e)/(f-e))))*hf' + a*((f+e)/(f-e))*hJ2
  have e14 : (1-a*A)/((1-a/e)*(1-A*e)) = (1-a*A)*e/((e-a)*(1-A*e)) := by
    rw [e1, div_mul_eq_mul_div, div_div_eq_mul_div]
  rw [e8, e10, e10, e14, e12, e13, e11, hF', e7]
  linear_combination J*hc

end Reb

end IGBlueprint.Lib.N35_3
