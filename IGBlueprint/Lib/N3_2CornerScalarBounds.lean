import IGBlueprint.Lib.N3_2CanonicalDensity
import IGBlueprint.Lib.N3_2ZhanExtendedCorner

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- Positive protected corner factors have compact deterministic
ranges, including a strict upper bound on the Euler cross-ratio
which is valid on either entrance axis. -/
theorem protected_corner_scalar_bounds {c : IntermediateCorner} {m M γ : ℝ}
    (hm : 0<m) (hM : 0<M) (hγ : 0<γ)
    (hAB : c.A≤c.B) (hBC : γ≤c.C-c.B) (hCO : c.C≤c.O)
    (hA : |c.A|≤M) (hB : |c.B|≤M) (hC : |c.C|≤M) (hO : |c.O|≤M)
    (hA1 : c.A1∈Icc m M) (hB1 : c.B1∈Icc m M)
    (hC1 : c.C1∈Icc m M) (hO1 : c.O1∈Icc m M) (hF : |c.logF|≤M) :
    c.det∈Icc (m^2/(2*M)^2) (M^2/γ^2) ∧
      c.noise∈Icc (m^2/(2*M)^2) (M^2/γ^2) ∧
      |(c.A-c.C)*(c.O-c.B)|∈Icc (γ^2) ((2*M)^2) ∧
      c.cross∈Icc 0 (1-γ^2/(2*M)^2) ∧
      Real.exp c.logF∈Icc (Real.exp (-M)) (Real.exp M) := by
  have hBC' : c.B<c.C := by linarith
  have hAC : γ≤c.C-c.A := by linarith
  have hOB : γ≤c.O-c.B := by linarith
  have hAO : γ≤c.O-c.A := by linarith
  have hACu : c.C-c.A≤2*M := by linarith [(abs_le.1 hC).2,(abs_le.1 hA).1]
  have hOBu : c.O-c.B≤2*M := by linarith [(abs_le.1 hO).2,(abs_le.1 hB).1]
  have hAOu : c.O-c.A≤2*M := by linarith [(abs_le.1 hO).2,(abs_le.1 hA).1]
  have hBCu : c.C-c.B≤2*M := by linarith [(abs_le.1 hC).2,(abs_le.1 hB).1]
  have hM2 : 0<(2*M)^2 := sq_pos_of_pos (by positivity)
  have hγ2 : 0<γ^2 := sq_pos_of_pos hγ
  have hquot (a b x : ℝ) (ha : a∈Icc m M) (hb : b∈Icc m M)
      (hx : γ≤x) (hxu : x≤2*M) : a*b/x^2∈Icc (m^2/(2*M)^2) (M^2/γ^2) := by
    have hx0 := hγ.trans_le hx
    have hnum₁ : m^2≤a*b := by nlinarith only [mul_le_mul ha.1 hb.1 hm.le (hm.trans_le ha.1).le]
    have hnum₂ : a*b≤M^2 := by nlinarith only [mul_le_mul ha.2 hb.2 (hm.trans_le hb.1).le hM.le]
    exact ⟨div_le_div₀ (sq_nonneg _) hnum₁ (sq_pos_of_pos hx0)
      (pow_le_pow_left₀ hx0.le hxu _),div_le_div₀ (by positivity : 0≤a*b) hnum₂ hγ2
      (pow_le_pow_left₀ hγ.le hx _)⟩
  have he : |(c.A-c.C)*(c.O-c.B)|=(c.C-c.A)*(c.O-c.B) := by
    rw [show c.A-c.C= -(c.C-c.A) by ring,neg_mul,abs_neg,
      abs_of_nonneg (mul_nonneg (hγ.trans_le hAC).le (hγ.trans_le hOB).le)]
  have hE : (c.C-c.A)*(c.O-c.B)∈Icc (γ^2) ((2*M)^2) := by
    exact ⟨by nlinarith only [mul_le_mul hAC hOB hγ.le (hγ.trans_le hAC).le],
      by nlinarith only [mul_le_mul hACu hOBu (hγ.trans_le hOB).le (by positivity : 0≤2*M)]⟩
  have hcross : c.cross=((c.B-c.A)*(c.O-c.C))/((c.C-c.A)*(c.O-c.B)) := by
    unfold IntermediateCorner.cross intermediateCross
    rw [show c.A-c.B= -(c.B-c.A) by ring,show c.A-c.C= -(c.C-c.A) by ring]
    ring
  have hden : 0<(c.C-c.A)*(c.O-c.B) := hγ2.trans_le hE.1
  have hnum : γ^2≤(c.C-c.B)*(c.O-c.A) := by
    nlinarith only [mul_le_mul hBC hAO hγ.le (hγ.trans_le hBC).le]
  have hcrossgap : γ^2/(2*M)^2≤1-c.cross := by
    rw [hcross,←div_self hden.ne',←sub_div,
      show (c.C-c.A)*(c.O-c.B)-(c.B-c.A)*(c.O-c.C)=(c.C-c.B)*(c.O-c.A) by ring]
    exact div_le_div₀ (sq_nonneg _) hnum hden hE.2
  refine ⟨?_,?_,by rw [he];exact hE,⟨?_,by linarith⟩,
    Real.exp_le_exp.2 (abs_le.1 hF).1,Real.exp_le_exp.2 (abs_le.1 hF).2⟩
  · unfold IntermediateCorner.det
    rw [show c.B-c.C= -(c.C-c.B) by ring,neg_sq]
    exact hquot _ _ _ hB1 hC1 hBC hBCu
  · unfold IntermediateCorner.noise
    rw [show c.A-c.O= -(c.O-c.A) by ring,neg_sq]
    exact hquot _ _ _ hA1 hO1 hAO hAOu
  · rw [hcross]
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hAB) (sub_nonneg.2 hCO)) hden.le

end IGBlueprint.Lib.N3_2
