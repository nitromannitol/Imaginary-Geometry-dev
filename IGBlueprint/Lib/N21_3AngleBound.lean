import IGBlueprint.Lib.N21_3AngleLimits

set_option autoImplicit false
noncomputable section
open scoped Real
namespace IGBlueprint.Lib.N21_3

/-- Uniform bounds for the regularized angle generator and noise on the
endpoint window `0 < 1-cos θ ≤ 1`. -/
theorem angle_bound {c d : ℝ} (hc : 0<c) (hd : 0<d) (b θ ε : ℝ) (hε : 0<ε) (hε1 : ε≤1/4)
    (hy : 0<1-Real.cos θ) (hy1 : 1-Real.cos θ≤1) :
    |angleGen c d b θ ε|≤(2*(2*d/c+1/(2*c^2)+|b|/c)+8/c^2)*(Real.sqrt (1-Real.cos θ))⁻¹ ∧
    |angleNoise c θ ε|≤4/c := by
  let y := 1-Real.cos θ
  let z := angleDen θ ε
  let r := Real.sqrt y
  have hr : 0<r := Real.sqrt_pos.2 hy
  have hrsq : r^2=y := Real.sq_sqrt hy.le
  have hzs : z^2=(y+ε)*(2-y-ε) := by unfold z angleDen;rw [Real.sq_sqrt (by nlinarith [hy,hy1,hε])];unfold y;ring
  have hz : 0<z := by unfold z angleDen;apply Real.sqrt_pos.2;rw [show 1-Real.cos θ=y from rfl,show 1+Real.cos θ-ε=2-y-ε by unfold y;ring];exact mul_pos (by linarith) (by linarith)
  have hz2 : y≤2*z^2 := by rw [hzs];nlinarith [mul_nonneg (show 0≤y+ε by linarith) (show 0≤(2-y-ε)-1/2 by linarith)]
  have hzr : r≤2*z := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity : 0≤2*z) (by norm_num : (2:ℕ)≠0)
    nlinarith
  have hss : |Real.sin θ|≤2*r := by
    have he : Real.sin θ^2=y*(2-y) := (Y_bracket θ).symm
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by positivity : 0≤2*r) (by norm_num : (2:ℕ)≠0)
    rw [sq_abs] at hh
    nlinarith [sq_nonneg y]
  have hinv : z⁻¹≤2*r⁻¹ := by
    rw [← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ hz hr).2
    linarith
  let β := d/c*(1+Real.cos θ)+Real.cos θ/(2*c^2)+b/c*Real.sin θ
  let C := 2*d/c+1/(2*c^2)+|b|/c
  have hβ : |β|≤C := by
    unfold β C
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul,abs_of_pos (div_pos hd hc),abs_of_nonneg (by linarith [Real.neg_one_le_cos θ] : 0≤1+Real.cos θ)]
      calc d/c*(1+Real.cos θ)≤d/c*2 := mul_le_mul_of_nonneg_left (by linarith [Real.cos_le_one θ]) (div_nonneg hd.le hc.le)
        _ = 2*d/c := by ring
    · rw [abs_div,abs_of_pos (by positivity : 0<2*c^2)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) (by positivity)
    · rw [abs_mul,abs_div,abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (div_nonneg (abs_nonneg b) hc.le)).trans (by simp)
  have hC : 0≤C := (abs_nonneg _).trans hβ
  have hcoef : |ε-Real.cos θ|≤1 := by
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one θ]
  have hnoise : |angleNoise c θ ε|≤4/c := by
    unfold angleNoise
    change |(-Real.sin θ/c)/z|≤4/c
    rw [abs_div,abs_div,abs_neg,abs_of_pos hc,abs_of_pos hz]
    have h₁ : |Real.sin θ|≤4*z := hss.trans (by linarith)
    calc |Real.sin θ|/c/z≤(4*z)/c/z := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₁ hc.le) hz.le
      _ = 4/c := by field_simp [hz.ne'] <;> ring
  refine ⟨?_,hnoise⟩
  unfold angleGen
  change |β/z+(1/2)*(ε-Real.cos θ)/z^3*(-Real.sin θ/c)^2|≤_
  refine (abs_add_le _ _).trans ?_
  have hfirst : |β/z|≤2*C*r⁻¹ := by
    rw [abs_div,abs_of_pos hz,div_eq_mul_inv]
    exact (mul_le_mul hβ hinv (inv_nonneg.2 hz.le) hC).trans (by ring_nf;exact le_rfl)
  have hsecond : |(1/2)*(ε-Real.cos θ)/z^3*(-Real.sin θ/c)^2|≤8/c^2*r⁻¹ := by
    rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),abs_of_pos (pow_pos hz 3),abs_of_nonneg (sq_nonneg (-Real.sin θ/c)),div_pow,neg_sq]
    have hsin2 : Real.sin θ^2≤2*y := by nlinarith [Y_bracket θ,sq_nonneg y]
    have h₁ : Real.sin θ^2≤4*z^2 := hsin2.trans (by linarith)
    calc (1/2)*|ε-Real.cos θ|/z^3*(Real.sin θ^2/c^2) ≤ (1/2)*1/z^3*(4*z^2/c^2) := by gcongr
      _ = (2/c^2)*z⁻¹ := by field_simp [hc.ne',hz.ne'];ring
      _ ≤ (2/c^2)*(2*r⁻¹) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4/c^2*r⁻¹ := by ring
      _ ≤ 8/c^2*r⁻¹ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) (inv_nonneg.2 hr.le)
  have hh := add_le_add hfirst hsecond
  change _≤(2*C+8/c^2)*r⁻¹
  nlinarith only [hh]

end IGBlueprint.Lib.N21_3
