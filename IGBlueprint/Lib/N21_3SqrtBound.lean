import IGBlueprint.Lib.N21_3GapPhysical

set_option autoImplicit false
noncomputable section
open scoped Real
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

/-- Positive radial repulsion dominates the square-root Itô correction,
with a bound uniform down to the collision level. -/
theorem sqrt_gap_generator_lower {c d : ℝ} (hc : 0<c) (hd : 0<d) (b θ ε : ℝ) (hε : 0<ε) :
    let y := 1-Real.cos θ
    let z := Real.sqrt (y+ε)
    let β := d/c*(1+Real.cos θ)+Real.cos θ/(2*c^2)+b/c*Real.sin θ
    let α := (-Real.sin θ/c)^2
    d/c/z-(d/c+1/(2*c^2)+|b|/c) ≤ 1/(2*z)*β-α/(8*z^3) := by
  intro y z β α
  have hy : 0≤y := sub_nonneg.2 (Real.cos_le_one θ)
  have hy2 : y≤2 := by unfold y;linarith [Real.neg_one_le_cos θ]
  have hz : 0<z := Real.sqrt_pos.2 (by linarith)
  have hzsq : z^2=y+ε := Real.sq_sqrt (by linarith)
  have hs : Real.sin θ^2=y*(2-y) := (Y_bracket θ).symm
  have hys : y≤2*z := by
    by_contra! h
    have hh : (2*z)^2<y^2 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith [mul_nonneg hy (sub_nonneg.2 hy2)]
  have hss : |Real.sin θ|≤2*z := by
    by_contra! h
    have hh : (2*z)^2 < |Real.sin θ|^2 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [sq_abs] at hh
    nlinarith [sq_nonneg y]
  have hratio : α/(4*z^2)≤1/(2*c^2) := by
    unfold α
    rw [div_pow,neg_sq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    field_simp
    nlinarith [sq_nonneg y]
  have hb : -(2*|b|/c*z)≤b/c*Real.sin θ := by
    have hh := neg_abs_le (b/c*Real.sin θ)
    rw [abs_mul,abs_div,abs_of_pos hc] at hh
    have hm := mul_le_mul_of_nonneg_left hss (div_nonneg (abs_nonneg b) hc.le)
    calc -(2*|b|/c*z)=-(|b|/c*(2*z)) := by ring
      _ ≤ -(|b|/c*|Real.sin θ|) := neg_le_neg hm
      _ ≤ _ := hh
  have hA : 0≤d/c+1/(2*c^2) := by positivity
  have hAy := mul_le_mul_of_nonneg_left hys hA
  have hβ : β = 2*d/c+1/(2*c^2)-(d/c+1/(2*c^2))*y+b/c*Real.sin θ := by unfold β y;ring
  have hmain : 2*d/c-2*z*(d/c+1/(2*c^2)+|b|/c) ≤ β-α/(4*z^2) := by
    calc 2*d/c-2*z*(d/c+1/(2*c^2)+|b|/c) = 2*d/c-((d/c+1/(2*c^2))*(2*z))-(2*|b|/c*z) := by ring
      _ ≤ 2*d/c-(d/c+1/(2*c^2))*y+b/c*Real.sin θ := by linarith only [hAy,hb]
      _ ≤ _ := by rw [hβ]; linarith only [hratio]
  have hmain' := div_le_div_of_nonneg_right hmain (by positivity : 0≤2*z)
  have eL : (2*d/c-2*z*(d/c+1/(2*c^2)+|b|/c))/(2*z)=d/c/z-(d/c+1/(2*c^2)+|b|/c) := by field_simp [hc.ne',hz.ne'] <;> ring
  have eR : (β-α/(4*z^2))/(2*z)=1/(2*z)*β-α/(8*z^3) := by field_simp [hz.ne'] <;> ring
  rw [eL,eR] at hmain'
  exact hmain' 

end IGBlueprint.Lib.N21_3
