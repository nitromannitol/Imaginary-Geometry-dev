import IGBlueprint.Lib.N3_2ZhanDrift

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N3_2

def intermediateU (k ρ x : ℝ) := if ρ=0 then 1 else eulerHyp (2*ρ/k) (4/k-1) x

def intermediateV (k ρ x : ℝ) := x^(ρ/k)*intermediateU k ρ x

/-- The intermediate hypergeometric factor is strictly positive on the
open cross-ratio region, including the zero-force endpoint. -/
theorem intermediateU_pos {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hx : x∈Icc (0:ℝ) 1) :
    0 < intermediateU k ρ x := by
  by_cases h : ρ=0
  · simp [intermediateU,h]
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    rw [intermediateU,if_neg h]
    obtain ⟨h₀,hb⟩ := eulerHyp_bounds ha hq
    exact h₀.trans_le (hb x hx).1

/-- The normalized actual Euler factor with positive or zero force satisfies
Zhan's original hypergeometric equation. -/
theorem intermediateU_gauss {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hx : x∈Ioo (0:ℝ) 1) :
    x*(1-x)*deriv (deriv (intermediateU k ρ)) x +
      ((2*ρ/k)+(4/k-1)+1-((2*ρ/k)-(4/k-1)+1)*x)*deriv (intermediateU k ρ) x +
      (2*ρ/k)*(4/k-1)*intermediateU k ρ x=0 := by
  by_cases h : ρ=0
  · have he : intermediateU k ρ=fun _=>1 := by funext x; simp [intermediateU,h]
    rw [he,h]
    simp
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    have he : intermediateU k ρ=eulerHyp (2*ρ/k) (4/k-1) := by funext x; simp [intermediateU,h]
    rw [he]
    exact eulerHyp_gauss_equation ha hq ⟨by linarith [hx.1],hx.2⟩

/-- Zhan's algebraic transformation (4.30) from the Gauss equation, with
normalized logarithmic derivatives u=U'/U, v=U''/U. -/
theorem intermediateV_equation_algebra {k ρ x u v : ℝ} (hk : k≠0) (hx : x≠1) (hx0 : x≠0)
    (h : x*(1-x)*v + ((2*ρ/k)+(4/k-1)+1-((2*ρ/k)-(4/k-1)+1)*x)*u + (2*ρ/k)*(4/k-1)=0) :
    k/2*((ρ/k)*(ρ/k-1)+2*(ρ/k)*x*u+x^2*v)=
      ((2-k/2)*(x+1)/(x-1)-k/2)*(ρ+k*x*u)/k-ρ*(k-4-ρ)/(2*k) := by
  field_simp [hk,hx,sub_ne_zero.mpr hx,sub_ne_zero.mpr hx.symm] at h ⊢
  linear_combination (-x)*h

end IGBlueprint.Lib.N3_2
