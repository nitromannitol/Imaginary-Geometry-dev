import IGBlueprint.Lib.N21_1PairCrossingInterval
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- A force coordinate cannot cross a fixed angular displacement in a
short clock interval when its gap is affine in that coordinate with a
nonzero coefficient and the remaining input has small oscillation. -/
theorem affine_crossing_lower_clock {V G E : ℝ≥0 → ℝ} {c ε : ℝ} (hc : c≠0) (hε : 0 < ε)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hVc : ContinuousOn V (Icc s t))
    (hG : ∀ r∈Icc s t,G r=c*V r+E r)
    (hGRange : ∀ r∈Icc s t,G r∈Icc 0 (2*π))
    (hE : ∀ r∈Icc s t, |E r-E s| ≤|c| *ε/8 ∧ |E r-E t| ≤|c| *ε/8)
    (hV : ∀ a b : ℝ≥0, s ≤ a → a ≤ b → b ≤ t →
      V b-V a=∫ r in (a:ℝ)..b, Real.cot (G r.toNNReal/2))
    (hmove : ε ≤ |V t-V s|) :
    ε*(|c| *ε/8)/8≤(t:ℝ)-s := by
  let m := |c| *ε/8
  have hm : 0 < m := by dsimp [m]; positivity
  let σ : ℝ := if V s≤V t then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by unfold σ; split_ifs <;> simp
  have hσsq : σ*σ=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  let U (r : ℝ≥0) := σ*V r
  let k := c*σ
  have hk : k≠0 := mul_ne_zero hc (fun h => by rw [h,zero_mul] at hσsq; norm_num at hσsq)
  have hkabs : |k|=|c| := by
    rcases hσ with h|h <;> simp [k,h]
  have hU : U s+ε≤U t := by
    by_cases h : V s≤V t
    · have hh := hmove
      rw [abs_of_nonneg (sub_nonneg.2 h)] at hh
      simpa only [U,σ,h,if_true,one_mul] using (show V s+ε≤V t by linarith)
    · have hh := hmove
      rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_ge h))] at hh
      simpa only [U,σ,h,if_false,neg_one_mul] using (show -V s+ε≤-V t by linarith)
  have hG' (r : ℝ≥0) (hr : r∈Icc s t) : G r=k*U r+E r := by
    rw [hG r hr]
    dsimp [k,U]
    rw [mul_assoc c,← mul_assoc σ, hσsq,one_mul]
  have hUc : ContinuousOn U (Icc s t) := continuousOn_const.mul hVc
  obtain ⟨a,b,ha,hab,hb,hUa,hUb,hUrange⟩ := exists_crossing_interval (f := U) hst
    hUc
    (l := U s+ε/4) (u := U s+3*ε/4) (by linarith) (by linarith) (by linarith)
  have hGbounds (r : ℝ≥0) (hr : r∈Icc a b) : G r∈Icc m (2*π-m) := by
    have hrs : r∈Icc s t := ⟨ha.trans hr.1,hr.2.trans hb⟩
    have hgs := hGRange s ⟨le_rfl,hst⟩
    have hgt := hGRange t ⟨hst,le_rfl⟩
    have hsG := hG' s ⟨le_rfl,hst⟩
    have htG := hG' t ⟨hst,le_rfl⟩
    have hrG := hG' r hrs
    have hU₁ := (hUrange r hr).1
    have hU₂ := (hUrange r hr).2
    have hEr := hE r hrs
    have hEs := abs_le.1 hEr.1
    have hEt := abs_le.1 hEr.2
    rcases lt_or_gt_of_ne hk with hkneg|hkpos
    · have hka : |c|= -k := hkabs.symm.trans (abs_of_neg hkneg)
      have hl := mul_le_mul_of_nonpos_left (show U r≤U t-ε/4 by linarith) hkneg.le
      have hu := mul_le_mul_of_nonpos_left hU₁ hkneg.le
      dsimp [m]
      rw [hka] at hEs hEt ⊢
      constructor <;> nlinarith [hgt.1,hgs.2]
    · have hka : |c|=k := hkabs.symm.trans (abs_of_pos hkpos)
      have hl := mul_le_mul_of_nonneg_left hU₁ hkpos.le
      have hu := mul_le_mul_of_nonneg_left (show U r≤U t-ε/4 by linarith) hkpos.le
      dsimp [m]
      rw [hka] at hEs hEt ⊢
      constructor <;> nlinarith [hgs.1,hgt.2]
  have hcost (r : ℝ) (hr : r∈uIcc (a:ℝ) b) : |Real.cot (G r.toNNReal/2)| ≤4/m := by
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hab)] at hr
    have hr' : r.toNNReal∈Icc a b :=
      ⟨(Real.le_toNNReal_iff_coe_le (a.2.trans hr.1)).2 hr.1,Real.toNNReal_le_iff_le_coe.2 hr.2⟩
    obtain ⟨hl,hu⟩ := hGbounds _ hr'
    have hupper : m≤2*π-G r.toNNReal := by linarith
    have hc := GapContraction.abs_cot_half_le (hm.trans_le hl) (by linarith)
    have h₁ := (inv_le_inv₀ (hm.trans_le hl) hm).2 hl
    have h₂ := (inv_le_inv₀ (hm.trans_le hupper) hm).2 hupper
    calc
      _ ≤ 2*(G r.toNNReal)⁻¹+2*(2*π-G r.toNNReal)⁻¹ := hc
      _ ≤ 2*m⁻¹+2*m⁻¹ := by linarith
      _ = 4/m := by ring
  have hcost' : |∫ r in (a:ℝ)..b,Real.cot (G r.toNNReal/2)| ≤(4/m)*((b:ℝ)-a) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (a:ℝ)) (b := (b:ℝ))
      (f := fun r => Real.cot (G r.toNNReal/2)) (C := 4/m)
      (fun r hr => by simpa only [Real.norm_eq_abs] using hcost r (uIoc_subset_uIcc hr))
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))] using hh
  rw [← hV a b ha hab hb] at hcost'
  have hσabs : |σ|=1 := by rcases hσ with h|h <;> simp [h]
  have hUdiff : U b-U a=ε/2 := by linarith [hUa,hUb]
  have hdiff : |V b-V a|=ε/2 := by
    have hh : |U b-U a|=|σ| *|V b-V a| := by dsimp [U]; rw [← mul_sub,abs_mul]
    rw [hσabs,one_mul,hUdiff,abs_of_pos (half_pos hε)] at hh
    exact hh.symm
  rw [hdiff] at hcost'
  have hcost'' : ε*m/8≤(b:ℝ)-a := by
    have he := mul_le_mul_of_nonneg_right hcost' hm.le
    rw [show (4/m)*((b:ℝ)-a)*m=4*((b:ℝ)-a) by field_simp] at he
    linarith
  have hx : (b:ℝ)-a≤(t:ℝ)-s := sub_le_sub (NNReal.coe_le_coe.2 hb) (NNReal.coe_le_coe.2 ha)
  exact hcost''.trans hx

end IGBlueprint.Lib.N21_1Pair
